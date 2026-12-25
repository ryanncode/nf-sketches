import Lean
import NfValidate
import ParseStrat.Parser

open Lean

/-!
# ParseStrat.SmtIngest: Strict S-Expression SMT-LIB v2 Ingestion & Certified Verification

Replaces brittle line-slicing with a total S-expression tokenizer and parser
handling standard SMT-LIB v2 negative numerals `(- k)`, escaped quoted strings,
multi-line expressions, and `;` comments.

Fixes edge direction (`(assert (<= (- v_dst v_src) w))` => edge `v_src -> v_dst`
of weight `w`), independently runs `NfValidate`, certifies exported Rust
witnesses/cycles via Lean's kernel-verified `verifyWitness` / `verifyNegativeCycle`,
and signals mismatch/error via non-zero exit codes.
-/

namespace ParseStrat.SmtIngest

inductive SExpr where
  | atom : String → SExpr
  | str : String → SExpr
  | list : List SExpr → SExpr
  deriving Repr, BEq, Inhabited

private inductive STok where
  | lparen : STok
  | rparen : STok
  | atom : String → STok
  | str : String → STok
  deriving Repr, BEq

private def skipComment : List Char → List Char
  | [] => []
  | '\n' :: rest => rest
  | _ :: rest => skipComment rest

private def readQuotedString (fuel : Nat) (cs : List Char) (acc : List Char) :
    Except String (String × List Char) :=
  match fuel with
  | 0 => Except.error "SMT parse error: unterminated string literal"
  | fuel' + 1 =>
    match cs with
    | [] => Except.error "SMT parse error: unterminated string literal"
    | '"' :: '"' :: rest => readQuotedString fuel' rest ('"' :: acc)
    | '"' :: rest => Except.ok (String.ofList acc.reverse, rest)
    | c :: rest => readQuotedString fuel' rest (c :: acc)

private def isDelim (c : Char) : Bool :=
  c.isWhitespace || c == '(' || c == ')' || c == ';' || c == '"'

private def tokenizeSmt (content : String) : Except String (List STok) :=
  let rec go (fuel : Nat) (cs : List Char) (acc : List STok) : Except String (List STok) :=
    match fuel with
    | 0 => Except.error "SMT parse error: lexer fuel exhausted"
    | fuel' + 1 =>
      match cs with
      | [] => Except.ok acc.reverse
      | c :: rest =>
        if c.isWhitespace then
          go fuel' rest acc
        else if c == ';' then
          go fuel' (skipComment rest) acc
        else if c == '(' then
          go fuel' rest (STok.lparen :: acc)
        else if c == ')' then
          go fuel' rest (STok.rparen :: acc)
        else if c == '"' then
          match readQuotedString (rest.length + 1) rest [] with
          | Except.ok (s, rest') => go fuel' rest' (STok.str s :: acc)
          | Except.error e => Except.error e
        else
          let (tokTail, rest') := rest.span (fun ch => !isDelim ch)
          let sym := String.ofList (c :: tokTail)
          go fuel' rest' (STok.atom sym :: acc)
  let chars := content.toList
  go (chars.length + 1) chars []

mutual
private def parseOne (fuel : Nat) (ts : List STok) : Except String (SExpr × List STok) :=
  match fuel with
  | 0 => Except.error "SMT parse error: parser fuel exhausted"
  | fuel' + 1 =>
    match ts with
    | [] => Except.error "SMT parse error: unexpected EOF"
    | STok.atom s :: rest => Except.ok (SExpr.atom s, rest)
    | STok.str s :: rest => Except.ok (SExpr.str s, rest)
    | STok.rparen :: _ => Except.error "SMT parse error: unexpected ')'"
    | STok.lparen :: rest => parseList fuel' rest []

private def parseList (fuel : Nat) (ts : List STok) (acc : List SExpr) : Except String (SExpr × List STok) :=
  match fuel with
  | 0 => Except.error "SMT parse error: list parser fuel exhausted"
  | fuel' + 1 =>
    match ts with
    | [] => Except.error "SMT parse error: unclosed '('"
    | STok.rparen :: rest => Except.ok (SExpr.list acc.reverse, rest)
    | _ =>
        match parseOne fuel' ts with
        | Except.ok (expr, rest') => parseList fuel' rest' (expr :: acc)
        | Except.error e => Except.error e
end

private def parseSExprs (toks : List STok) : Except String (List SExpr) :=
  let rec parseAll (fuel : Nat) (ts : List STok) (acc : List SExpr) : Except String (List SExpr) :=
    match fuel with
    | 0 => Except.error "SMT parse error: top-level fuel exhausted"
    | fuel' + 1 =>
      match ts with
      | [] => Except.ok acc.reverse
      | _ =>
          match parseOne fuel' ts with
          | Except.ok (expr, rest') => parseAll fuel' rest' (expr :: acc)
          | Except.error e => Except.error e
  parseAll (toks.length + 1) toks []

private def parseSmtInt : SExpr → Except String Int
  | SExpr.atom s =>
      match s.toInt? with
      | some n => Except.ok n
      | none => Except.error s!"SMT parse error: invalid integer '{s}'"
  | SExpr.list [SExpr.atom "-", SExpr.atom s] =>
      match s.toInt? with
      | some n => Except.ok (-n)
      | none => Except.error s!"SMT parse error: invalid negative integer '(- {s})'"
  | other => Except.error s!"SMT parse error: expected integer expression, found {reprStr other}"

structure SmtInfo where
  formulaName : String := ""
  formulaSource : Option String := none
  evalMode : Option String := none
  varMap : Option (List (String × ScopedVar)) := none
  status : Option String := none
  collisionTrace : Option String := none
  successDepths : Option String := none
  desugarActions : Option String := none
  rustWitness : Option (List (String × Int)) := none
  rustCycle : Option (List (String × String × Int)) := none
  deriving Repr

structure ParsedSmt where
  info : SmtInfo := {}
  vars : List String := []
  /-- Directed difference edges `(src, dst, weight)` encoding `d[dst] - d[src] ≤ weight`. -/
  edges : List (String × String × Int) := []
  deriving Repr

def parseSmtVar (name : String) : ScopedVar :=
  (Var.free name, 0)

private def parseWitnessPairs : List SExpr → Except String (List (String × Int))
  | [] => Except.ok []
  | SExpr.list [SExpr.atom v, valExpr] :: rest => do
      let n ← parseSmtInt valExpr
      let tl ← parseWitnessPairs rest
      return (v, n) :: tl
  | other :: _ => Except.error s!"SMT parse error: malformed witness pair {reprStr other}"

private def parseCycleEdges : List SExpr → Except String (List (String × String × Int))
  | [] => Except.ok []
  | SExpr.list [SExpr.atom u, SExpr.atom v, wExpr] :: rest => do
      let w ← parseSmtInt wExpr
      let tl ← parseCycleEdges rest
      return (u, v, w) :: tl
  | other :: _ => Except.error s!"SMT parse error: malformed cycle edge {reprStr other}"

private def parseNatAtom : SExpr → Except String Nat
  | SExpr.atom s =>
      match s.toNat? with
      | some n => Except.ok n
      | none => Except.error s!"SMT parse error: expected non-negative integer, found '{s}'"
  | other => Except.error s!"SMT parse error: expected non-negative integer, found {reprStr other}"

private def parseVarMapEntries : List SExpr → Except String (List (String × ScopedVar))
  | [] => Except.ok []
  | SExpr.list [SExpr.atom sym, SExpr.atom "free", SExpr.str name, scopeExpr] :: rest => do
      let sc ← parseNatAtom scopeExpr
      let tl ← parseVarMapEntries rest
      return (sym, (Var.free name, sc)) :: tl
  | SExpr.list [SExpr.atom sym, SExpr.atom "bound", idxExpr, scopeExpr] :: rest => do
      let idx ← parseNatAtom idxExpr
      let sc ← parseNatAtom scopeExpr
      let tl ← parseVarMapEntries rest
      return (sym, (Var.bound idx, sc)) :: tl
  | SExpr.list [SExpr.atom sym, SExpr.atom "const-occ", SExpr.str name, occExpr, scopeExpr] :: rest => do
      let occ ← parseNatAtom occExpr
      let sc ← parseNatAtom scopeExpr
      let tl ← parseVarMapEntries rest
      return (sym, (Var.constOcc name occ, sc)) :: tl
  | SExpr.list [SExpr.atom sym, SExpr.atom "stcan-free", SExpr.str name, occExpr, scopeExpr] :: rest => do
      let occ ← parseNatAtom occExpr
      let sc ← parseNatAtom scopeExpr
      let tl ← parseVarMapEntries rest
      return (sym, (Var.stCanFree name occ, sc)) :: tl
  | SExpr.list [SExpr.atom sym, SExpr.atom "stcan-bound", idxExpr, occExpr, scopeExpr] :: rest => do
      let idx ← parseNatAtom idxExpr
      let occ ← parseNatAtom occExpr
      let sc ← parseNatAtom scopeExpr
      let tl ← parseVarMapEntries rest
      return (sym, (Var.stCanBound idx occ, sc)) :: tl
  | other :: _ => Except.error s!"SMT parse error: malformed var-map entry {reprStr other}"

private def processCommand (cmd : SExpr) (st : ParsedSmt) : Except String ParsedSmt :=
  match cmd with
  | SExpr.list [SExpr.atom "set-info", SExpr.atom ":formula-name", SExpr.str s] =>
      Except.ok { st with info := { st.info with formulaName := s } }
  | SExpr.list [SExpr.atom "set-info", SExpr.atom ":formula-source", SExpr.str s] =>
      Except.ok { st with info := { st.info with formulaSource := some s } }
  | SExpr.list [SExpr.atom "set-info", SExpr.atom ":eval-mode", SExpr.str s] =>
      Except.ok { st with info := { st.info with evalMode := some s } }
  | SExpr.list [SExpr.atom "set-info", SExpr.atom ":var-map", SExpr.list entries] => do
      let vm ← parseVarMapEntries entries
      return { st with info := { st.info with varMap := some vm } }
  | SExpr.list [SExpr.atom "set-info", SExpr.atom ":status", SExpr.atom s] =>
      Except.ok { st with info := { st.info with status := some s } }
  | SExpr.list [SExpr.atom "set-info", SExpr.atom ":extensionality-collision-trace", SExpr.str s] =>
      Except.ok { st with info := { st.info with collisionTrace := some s } }
  | SExpr.list [SExpr.atom "set-info", SExpr.atom ":desugar-actions", SExpr.str s] =>
      Except.ok { st with info := { st.info with desugarActions := some s } }
  | SExpr.list [SExpr.atom "set-info", SExpr.atom ":stratification-success-depths", SExpr.str s] =>
      Except.ok { st with info := { st.info with successDepths := some s } }
  | SExpr.list [SExpr.atom "set-info", SExpr.atom ":stratification-witness", SExpr.list pairs] => do
      let w ← parseWitnessPairs pairs
      return { st with info := { st.info with rustWitness := some w } }
  | SExpr.list [SExpr.atom "set-info", SExpr.atom ":negative-cycle", SExpr.list cyc] => do
      let edges ← parseCycleEdges cyc
      return { st with info := { st.info with rustCycle := some edges } }
  | SExpr.list [SExpr.atom "declare-fun", SExpr.atom vName, SExpr.list [], SExpr.atom "Int"] =>
      Except.ok { st with vars := vName :: st.vars }
  | SExpr.list [SExpr.atom "assert",
      SExpr.list [SExpr.atom "<=",
        SExpr.list [SExpr.atom "-", SExpr.atom dstVar, SExpr.atom srcVar],
        wExpr]] => do
      -- `(<= (- dst src) w)` means `d[dst] - d[src] <= w`, i.e., edge `src -> dst` of weight `w`!
      let w ← parseSmtInt wExpr
      return { st with edges := (srcVar, dstVar, w) :: st.edges }
  | _ => Except.ok st

def parseSmtLibChecked (content : String) : Except String ParsedSmt := do
  let toks ← tokenizeSmt content
  let exprs ← parseSExprs toks
  let st ← exprs.foldlM (fun acc e => processCommand e acc) ({} : ParsedSmt)
  return { st with vars := st.vars.reverse, edges := st.edges.reverse }

def parseSmtLib (content : String) : ParsedSmt :=
  match parseSmtLibChecked content with
  | Except.ok smt => smt
  | Except.error _ => {}

private def lookupVarMap (vm : List (String × ScopedVar)) (sym : String) : Option ScopedVar :=
  (vm.find? (fun (k, _) => k == sym)).map Prod.snd

/--
Verifies exact QF_LIA edge-set parity between the asserted SMT constraints and the
originating NF formula when `:formula-source` metadata is provided, preventing
statement-mismatch tampering between the claimed formula and the asserted graph.
-/
private def verifyFormulaSpecParity (smt : ParsedSmt) : Except String (Option String) := do
  match smt.info.formulaSource with
  | none => return none
  | some src =>
      let cfg ← match smt.info.evalMode with
        | some "strict" => Except.ok EvalConfig.strict
        | some "pure-nf" | none => Except.ok EvalConfig.default
        | some "counting" => Except.ok EvalConfig.counting
        | some other => Except.error s!"Unknown :eval-mode '{other}' (expected 'pure-nf', 'strict', or 'counting')"
      let vm ← match smt.info.varMap with
        | some m => Except.ok m
        | none => Except.error ":formula-source requires :var-map metadata for spec-parity verification"
      let parsedFormula ← match ParseStrat.Parser.parseFormulaChecked src with
        | Except.ok f => Except.ok f
        | Except.error err => Except.error s!"Failed to re-parse :formula-source '{src}': {err}"
      let expectedEdges : List Edge :=
        buildEdges (extractConstraintsForConfig cfg parsedFormula)
      let mappedEdges ← smt.edges.mapM fun (srcSym, dstSym, w) => do
        let u ← match lookupVarMap vm srcSym with
          | some sv => Except.ok sv
          | none => Except.error s!"Asserted variable '{srcSym}' missing from :var-map"
        let v ← match lookupVarMap vm dstSym with
          | some sv => Except.ok sv
          | none => Except.error s!"Asserted variable '{dstSym}' missing from :var-map"
        return ({ src := u, dst := v, weight := w } : Edge)
      let missingExpected := expectedEdges.filter (fun e => !(mappedEdges.contains e))
      let unexpectedAsserted := mappedEdges.filter (fun e => !(expectedEdges.contains e))
      if !missingExpected.isEmpty || !unexpectedAsserted.isEmpty then
        Except.error s!"Spec-parity mismatch against :formula-source '{src}': {missingExpected.length} missing expected edge(s), {unexpectedAsserted.length} unexpected asserted edge(s)."
      let modeLabel := smt.info.evalMode.getD "pure-nf"
      return some s!"Formula Spec-Parity: PASS ({expectedEdges.length} canonical edges match ':formula-source' under {modeLabel})."

/--
Independently solves the imported SMT-LIB difference constraint graph in Lean
AND certifies Rust's exported witness or negative cycle via Lean's total
kernel-verified checkers (`verifyWitness` / `verifyNegativeCycle`).
When `:formula-source` metadata is present, also independently re-parses the
originating NF formula and enforces exact QF_LIA edge-set parity.
Returns `true` iff Lean and Rust agree AND all witnesses/cycles/spec checks pass.
-/
def performEquivalenceCheck (content : String) : IO Bool := do
  match parseSmtLibChecked content with
  | Except.error err =>
      IO.println s!"SMT-LIB Ingest Parse Error: {err}"
      return false
  | Except.ok smt =>
      match verifyFormulaSpecParity smt with
      | Except.error specErr =>
          IO.println s!"Equivalence Check FAILED (Spec-Parity): {specErr}"
          return false
      | Except.ok (some msg) => IO.println msg
      | Except.ok none => pure ()

      let scopedVars := smt.vars.map parseSmtVar
      let constraints : List Constraint := smt.edges.map fun (src, dst, w) =>
        { v1 := parseSmtVar src, v2 := parseSmtVar dst, diff := w, directed := true }
      let graphEdges := buildEdges constraints

      IO.println s!"Ingested SMT-LIB witness '{smt.info.formulaName}' ({scopedVars.length} vars, {graphEdges.length} edges)."
      IO.println "Running Lean native solver & certified witness checkers..."

      let rustClaimedSat :=
        smt.info.status == some "sat" ||
        (smt.info.status.isNone && (smt.info.rustWitness.isSome || smt.info.successDepths.isSome))
      let rustClaimedUnsat :=
        smt.info.status == some "unsat" ||
        (smt.info.status.isNone && (smt.info.rustCycle.isSome || smt.info.collisionTrace.isSome))

      match evaluateClause scopedVars constraints with
      | Except.ok leanDists =>
          let leanWitness : StratificationWitness :=
            [(0, leanDists.map (fun ((v, _), d) => (v, d)))]
          if !verifyWitness leanWitness graphEdges then
            IO.println "Equivalence Check FAILED: Lean witness failed verifyWitness."
            return false
          IO.println "Lean Native: Stratification SUCCESS (certified by verifyWitness)."

          if !rustClaimedSat then
            IO.println "Equivalence Check FAILED: Lean succeeded, but Rust did not claim SAT."
            return false

          -- If Rust provided an explicit witness map, certify it directly!
          match smt.info.rustWitness with
          | some rw =>
              let rustWitness : StratificationWitness :=
                [(0, rw.map (fun (name, d) => (Var.free name, d)))]
              if verifyWitness rustWitness graphEdges then
                IO.println "Rust Witness Certification: PASS (verifyWitness = true)."
              else
                IO.println "Equivalence Check FAILED: Rust's exported witness violates an asserted edge!"
                return false
          | none => pure ()

          IO.println "Equivalence Check: Both Lean and Rust agree on SUCCESS."
          return true

      | Except.error (_cycle, leanCycEdges) =>
          if !verifyNegativeCycle leanCycEdges graphEdges then
            IO.println "Equivalence Check FAILED: Lean negative cycle failed verifyNegativeCycle."
            return false
          IO.println "Lean Native: Stratification FAILED (certified negative cycle via verifyNegativeCycle)."

          if !rustClaimedUnsat then
            IO.println "Equivalence Check FAILED: Lean found negative cycle, but Rust did not claim UNSAT."
            return false

          -- If Rust provided an explicit negative cycle edge list, certify it directly!
          match smt.info.rustCycle with
          | some rc =>
              let rustCycEdges : List Edge :=
                rc.map (fun (u, v, w) => { src := parseSmtVar u, dst := parseSmtVar v, weight := w })
              if verifyNegativeCycle rustCycEdges graphEdges then
                IO.println "Rust Negative Cycle Certification: PASS (verifyNegativeCycle = true)."
              else
                IO.println "Equivalence Check FAILED: Rust's exported negative cycle failed verifyNegativeCycle!"
                return false
          | none => pure ()

          IO.println "Equivalence Check: Both Lean and Rust agree on FAILURE."
          return true

end ParseStrat.SmtIngest
