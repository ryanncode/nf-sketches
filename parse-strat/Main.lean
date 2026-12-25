import Init.Data.List.Basic
import Lean
import NfValidate
import ParseStrat
import ParseStrat.Parser
import ParseStrat.ITP
import ParseStrat.SmtIngest

open Lean
open ITP
open ParseStrat.Parser
open ParseStrat.SmtIngest

/-!
# ParseStrat: Unified Interactive Theorem Prover (ITP) REPL & CLI
1-to-1 operational parity with `monist-cli` and `monist-wasm`.
-/

structure GlobalEnv where
  theorems : List (String × Formula) := []
  macros : List (String × List String × Formula) := []
  evalConfig : EvalConfig := EvalConfig.default
  deriving Repr, ToJson, FromJson

structure ActiveProof where
  name : String
  originalTarget : Formula
  goals : ProofState
  deriving Repr, ToJson, FromJson

structure Session where
  env : GlobalEnv
  activeProof : Option ActiveProof
  deriving Repr, ToJson, FromJson

def formatVarUI : Var → String
  | Var.free s =>
    let parts := s.splitOn "@"
    if parts.length > 0 then parts.head! else s
  | Var.bound n => s!"v{n}"
  | Var.constOcc c i => s!"{c}#{i}"
  | Var.stCanFree x i => s!"{x}#{i}"
  | Var.stCanBound k i => s!"v{k}#{i}"

private def formatVerdictLabel (cfg : EvalConfig) (f : Formula) : String :=
  let actions := extractDesugarActions cfg f
  if actions.isEmpty then
    "STRATIFIED (Raw Quine NF)"
  else if actions.any (fun a => (a.splitOn "Nominal stCan").length > 1) then
    "STRATIFIED (NF + Axiom of Counting — stCan nominal shift)"
  else
    "STRATIFIED (Pure NF — Closed-Constant Desugaring)"

partial def formatFormulaUI : Formula → String
  | Formula.atom (Atomic.eq x y) => s!"{formatVarUI x} = {formatVarUI y}"
  | Formula.atom (Atomic.mem x y) => s!"{formatVarUI x} e {formatVarUI y}"
  | Formula.atom (Atomic.lt x y) => s!"{formatVarUI x} < {formatVarUI y}"
  | Formula.atom (Atomic.qpair p x y) => s!"QPair({formatVarUI p}, {formatVarUI x}, {formatVarUI y})"
  | Formula.atom (Atomic.qproj1 z p) => s!"QProj1({formatVarUI z}, {formatVarUI p})"
  | Formula.atom (Atomic.qproj2 z p) => s!"QProj2({formatVarUI z}, {formatVarUI p})"
  | Formula.atom a => reprStr a
  | Formula.neg f => s!"~{formatFormulaUI f}"
  | Formula.conj f1 f2 => s!"({formatFormulaUI f1} /\\ {formatFormulaUI f2})"
  | Formula.disj f1 f2 => s!"({formatFormulaUI f1} \\/ {formatFormulaUI f2})"
  | Formula.impl f1 f2 => s!"({formatFormulaUI f1} -> {formatFormulaUI f2})"
  | Formula.univ _ x f => s!"forall {x}. {formatFormulaUI f}"
  | Formula.exist _ x f => s!"exists {x}. {formatFormulaUI f}"
  | Formula.comp _ x f => "{ " ++ x ++ " | " ++ formatFormulaUI f ++ " }"

def printState (ps : ProofState) : String :=
  match ps with
  | [] => "No more goals. Proof complete! Type 'qed' to finish."
  | g :: _ =>
    let ctxStr := String.intercalate "\n" (g.ctx.map (fun (n, f) => s!"{n} : {formatFormulaUI f}"))
    s!"\n{ctxStr}\n----------------------\n{formatFormulaUI g.target}\n"

private def printHelp (stdout : IO.FS.Stream) : IO Unit := do
  stdout.putStrLn "================================================================================"
  stdout.putStrLn "                              NF SKETCHES ITP HELP                              "
  stdout.putStrLn "================================================================================"
  stdout.putStrLn "Syntax & Operators:"
  stdout.putStrLn "  Connectives:   /\\ | & | ∧ (AND), \\/ | ∨ (OR), ~ | ¬ (NOT), -> | → (IMPL), <-> | ↔ (IFF)"
  stdout.putStrLn "  Set Theory:    in | e | ∈ (MEMBERSHIP), subset | ⊆ (SUBSET), = (EQ), < (STRATUM)"
  stdout.putStrLn "  Quantifiers:   forall x. P / forall x, P / ∀ x. P   exists x. P / ∃ x. P"
  stdout.putStrLn "  Sets:          { x | P } (comprehension), { a, b } (finite set literal)"
  stdout.putStrLn "  Quine Pairs:   QPair(p, x, y), QProj1(z, p), QProj2(z, p)"
  stdout.putStrLn ""
  stdout.putStrLn "Environment & Session:"
  stdout.putStrLn "  deff <name>(<args>) := <formula>  - Define a verified stratifiable macro"
  stdout.putStrLn "  assume <name> <formula>           - Register a named axiom into context"
  stdout.putStrLn "  theorem <name> <formula>          - Start a new theorem proof goal"
  stdout.putStrLn "  show_goal                         - Display active goal context and target"
  stdout.putStrLn "  save_session <file.json>          - Persist session and theorems to JSON"
  stdout.putStrLn "  load_session <file.json>          - Load session and theorems from JSON"
  stdout.putStrLn "  eval <formula>                    - Evaluate under pure NF closed-constant desugaring (V, Empty)"
  stdout.putStrLn "  eval_strict <formula>             - Evaluate under raw un-desugared Quine NF syntax"
  stdout.putStrLn "  eval_counting <formula>           - Evaluate under NF + Axiom of Counting (N stCan)"
  stdout.putStrLn "  check_strat <formula>             - Certify weak stratification"
  stdout.putStrLn "  step [formula]                    - Execute geometric check on active target or formula"
  stdout.putStrLn "  qed                               - Complete and register verified proof"
  stdout.putStrLn "  abort                             - Abort current proof"
  stdout.putStrLn "  exit | quit                       - Exit REPL"
  stdout.putStrLn ""
  stdout.putStrLn "Proof Tactics (20):"
  stdout.putStrLn "  intro [name]                      - Introduce implication premise or universal var"
  stdout.putStrLn "  exact <name>                      - Close goal matching hypothesis (alpha-eq)"
  stdout.putStrLn "  apply <name>                      - Backward chaining on implication"
  stdout.putStrLn "  split                             - Split conjunction goal into subgoals"
  stdout.putStrLn "  left / right                      - Select left/right branch of disjunction"
  stdout.putStrLn "  destruct <name> [n1] [n2]         - Deconstruct conjunction/disjunction hypothesis"
  stdout.putStrLn "  rw | rewrite <name>               - Equality substitution on target"
  stdout.putStrLn "  refl                              - Sound congruence closure on positive ctx equalities"
  stdout.putStrLn "  simp                              - Push negations inward (De Morgan / quantifiers)"
  stdout.putStrLn "  have <name> <formula>             - Assert intermediate lemma"
  stdout.putStrLn "  cut <formula>                     - Topologically-gated cut (intercepts collisions)"
  stdout.putStrLn "  focus_hyp <name>                  - Move hypothesis to front of context"
  stdout.putStrLn "  defer                             - Rotate current goal to end of queue"
  stdout.putStrLn "  stratify                          - Verify weak stratification (closes admissibility goals)"
  stdout.putStrLn "  elevate [var]                     - Apply T-functor shift (x ↦ x_iota)"
  stdout.putStrLn "  collapse_loop                     - Soundly contract positive ctx equality SCCs"
  stdout.putStrLn "  sc_cut <name>                     - Register Strongly Cantorian domain/atom (rejects V per Specker)"
  stdout.putStrLn "  schonfinkel                       - Compile target to SKI combinator term"
  stdout.putStrLn "  step                              - Run geometric check on active target"
  stdout.putStrLn "================================================================================"

partial def repl (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) (env : GlobalEnv) (ap : Option ActiveProof) : IO Unit := do
  stdout.putStr (if ap.isSome then "ITP> " else "> ")
  stdout.flush
  let line ← stdin.getLine
  if line.isEmpty then
    return ()
  let input := line.trimAscii.toString
  if input.isEmpty then
    repl stdin stdout env ap
    return ()
  if input == "exit" || input == "quit" then
    return ()

  let parts := input.splitOn " " |>.filter (fun s => !s.isEmpty)
  let cmd := parts.headD ""
  let args := parts.drop 1

  if cmd == "help" then
    printHelp stdout
    repl stdin stdout env ap
  else if cmd == "save_session" then
    match args.head? with
    | none =>
        stdout.putStrLn "Usage: save_session <file.json>"
        repl stdin stdout env ap
    | some filename =>
        let session : Session := { env := env, activeProof := ap }
        let json := toJson session
        IO.FS.writeFile filename json.pretty
        stdout.putStrLn s!"Session saved to {filename}."
        repl stdin stdout env ap
  else if cmd == "load_session" then
    match args.head? with
    | none =>
        stdout.putStrLn "Usage: load_session <file.json>"
        repl stdin stdout env ap
    | some filename =>
        match ← IO.FS.readFile filename |>.toBaseIO with
        | Except.ok content =>
          match Json.parse content with
          | Except.ok json =>
            match fromJson? json with
            | Except.ok (session : Session) =>
              stdout.putStrLn s!"Session loaded from {filename}."
              if let some p := session.activeProof then
                stdout.putStrLn (printState p.goals)
              repl stdin stdout session.env session.activeProof
            | Except.error e =>
              stdout.putStrLn s!"Failed to deserialize session: {e}"
              repl stdin stdout env ap
          | Except.error e =>
            stdout.putStrLn s!"Failed to parse JSON: {e}"
            repl stdin stdout env ap
        | Except.error _ =>
          stdout.putStrLn s!"Failed to read file {filename}."
          repl stdin stdout env ap
  else if cmd == "eval" || cmd == "eval_strict" || cmd == "eval_counting" then
    if args.isEmpty then
      stdout.putStrLn s!"Usage: {cmd} <formula>"
      repl stdin stdout env ap
    else
      let formulaStr := String.intercalate " " args
      let cfg :=
        if cmd == "eval_strict" then EvalConfig.strict
        else if cmd == "eval_counting" then EvalConfig.counting
        else env.evalConfig
      match parseFormulaChecked formulaStr env.macros with
      | Except.ok f =>
        match evaluateFormulaWithConfig cfg f with
        | StratificationResult.success w =>
            stdout.putStrLn s!"Stratification successful. [{formatVerdictLabel cfg f}] Witness: {formatWitness w}"
        | StratificationResult.failure c e => stdout.putStrLn s!"Error: {formatDetailedCycleSandbox c e}"
        repl stdin stdout env ap
      | Except.error e =>
        stdout.putStrLn s!"Parse error: {e}"
        repl stdin stdout env ap
  else if cmd == "check_strat" then
    if args.isEmpty then
      stdout.putStrLn "Usage: check_strat <formula>"
      repl stdin stdout env ap
    else
      let formulaStr := String.intercalate " " args
      match parseFormulaChecked formulaStr env.macros with
      | Except.ok f =>
        match evaluateFormulaWithConfig env.evalConfig f with
        | StratificationResult.success _ => stdout.putStrLn "Stratification successful. Topologically sound."
        | StratificationResult.failure _ _ => stdout.putStrLn "Error: Negative-weight cycle detected"
        repl stdin stdout env ap
      | Except.error e =>
        stdout.putStrLn s!"Parse error: {e}"
        repl stdin stdout env ap
  else if cmd == "step" && !args.isEmpty then
    let formulaStr := String.intercalate " " args
    match parseFormulaChecked formulaStr env.macros with
    | Except.ok f =>
      let desugared := desugarFormula env.evalConfig f
      let constraints := extractConstraints desugared
      stdout.putStrLn "--- Extracting Constraints ---"
      for c in constraints do
        stdout.putStrLn (reprStr c)
      let edges := buildEdges constraints
      let vars := getFormulaVars desugared
      stdout.putStrLn "--- Graph Nodes ---"
      for v in vars do
        stdout.putStrLn (reprStr v)
      stdout.putStrLn "--- Graph Edges ---"
      for e in edges do
        stdout.putStrLn (reprStr e)
      stdout.putStrLn "--- Running Certified Solver ---"
      match evaluateFormulaWithConfig env.evalConfig f with
      | StratificationResult.success _ => stdout.putStrLn "Stratification successful."
      | StratificationResult.failure _ _ => stdout.putStrLn "Error: Negative-weight cycle detected"
      repl stdin stdout env ap
    | Except.error e =>
      stdout.putStrLn s!"Parse error: {e}"
      repl stdin stdout env ap
  else if cmd == "show_goal" then
    match ap with
    | some p => stdout.putStrLn (printState p.goals)
    | none => stdout.putStrLn "No active goals."
    repl stdin stdout env ap
  else if cmd == "deff" then
    let eqIdx := args.findIdx? (fun x => x == ":=")
    match eqIdx with
    | some i =>
      let sigStr := String.intercalate " " (args.take i)
      let formulaStr := String.intercalate " " (args.drop (i + 1))
      let (macroName, macroParams) :=
        if sigStr.contains '(' && sigStr.contains ')' then
          let p1 := sigStr.splitOn "("
          let name := (p1.headD "").trimAscii.toString
          let rest := (((p1.drop 1).headD "").splitOn ")").headD "" |>.trimAscii.toString
          let params := (rest.splitOn ",").map (fun s => s.trimAscii.toString) |>.filter (fun s => s.length > 0)
          (name, params)
        else
          let tokens := (args.take i).filter (fun s => s.length > 0)
          (tokens.headD "", tokens.drop 1)
      if macroName.isEmpty then
        stdout.putStrLn "Usage: deff <name>(<args>) := <formula>"
        repl stdin stdout env ap
      else
        match parseFormulaChecked formulaStr env.macros with
        | Except.ok f =>
          match evaluateFormulaWithConfig env.evalConfig f with
          | StratificationResult.success _ =>
            stdout.putStrLn s!"Macro {macroName} defined (stratification verified)."
            repl stdin stdout { env with macros := (macroName, macroParams, f) :: env.macros } ap
          | StratificationResult.failure _ _ =>
            stdout.putStrLn "Failed to stratify macro. Negative cycle detected."
            repl stdin stdout env ap
        | Except.error e =>
          stdout.putStrLn s!"Parse error: {e}"
          repl stdin stdout env ap
    | none =>
      stdout.putStrLn "Usage: deff <name>(<args>) := <formula>"
      repl stdin stdout env ap
  else if cmd == "assume" then
    if args.length < 2 then
      stdout.putStrLn "Usage: assume <name> <formula>"
      repl stdin stdout env ap
    else
      let name := args[0]!
      let formulaStr := String.intercalate " " (args.drop 1)
      match parseFormulaChecked formulaStr env.macros with
      | Except.ok f =>
        stdout.putStrLn s!"Axiom {name} added."
        repl stdin stdout { env with theorems := (name, f) :: env.theorems } ap
      | Except.error e =>
        stdout.putStrLn s!"Parse error: {e}"
        repl stdin stdout env ap
  else if cmd == "theorem" then
    if args.length < 2 then
      stdout.putStrLn "Usage: theorem <name> <formula>"
      repl stdin stdout env ap
    else
      let name := args[0]!
      let formulaStr := String.intercalate " " (args.drop 1)
      match parseFormulaChecked formulaStr env.macros with
      | Except.ok f =>
        stdout.putStrLn s!"Starting proof of {name}"
        let initialGoal : Goal := { ctx := env.theorems, target := f }
        let newProof : ActiveProof := { name := name, originalTarget := f, goals := [initialGoal] }
        stdout.putStrLn (printState newProof.goals)
        repl stdin stdout env (some newProof)
      | Except.error e =>
        stdout.putStrLn s!"Parse error: {e}"
        repl stdin stdout env ap
  else match ap with
  | none =>
      stdout.putStrLn s!"Unknown command '{cmd}'. Type 'help' for available commands."
      repl stdin stdout env none
  | some proof =>
    let state := proof.goals
    let updateProof (res : Except String ProofState) (newEnv : GlobalEnv := env) : IO Unit := do
      match res with
      | Except.ok s =>
          stdout.putStrLn (printState s)
          repl stdin stdout newEnv (some { proof with goals := s })
      | Except.error e =>
          stdout.putStrLn e
          repl stdin stdout newEnv (some proof)

    if cmd == "intro" then
      let name := args.headD "H"
      updateProof (introTactic name state)
    else if cmd == "exact" then
      match args.head? with
      | some name => updateProof (exactTactic name state)
      | none => stdout.putStrLn "Usage: exact <name>"; repl stdin stdout env (some proof)
    else if cmd == "apply" then
      match args.head? with
      | some name => updateProof (applyTactic name state)
      | none => stdout.putStrLn "Usage: apply <name>"; repl stdin stdout env (some proof)
    else if cmd == "split" then
      updateProof (splitTactic state)
    else if cmd == "left" then
      updateProof (leftTactic state)
    else if cmd == "right" then
      updateProof (rightTactic state)
    else if cmd == "focus_hyp" then
      match args.head? with
      | some name => updateProof (focusHypTactic name state)
      | none => stdout.putStrLn "Usage: focus_hyp <name>"; repl stdin stdout env (some proof)
    else if cmd == "defer" then
      updateProof (deferTactic state)
    else if cmd == "cut" then
      if args.isEmpty then
        stdout.putStrLn "Usage: cut <formula>"
        repl stdin stdout env (some proof)
      else
        let formulaStr := String.intercalate " " args
        match parseFormulaChecked formulaStr env.macros with
        | Except.ok f => updateProof (cutTacticWithConfig env.evalConfig f state)
        | Except.error e => stdout.putStrLn s!"Parse error: {e}"; repl stdin stdout env (some proof)
    else if cmd == "destruct" then
      match args.head? with
      | some name =>
          let n1 := args.getD 1 ""
          let n2 := args.getD 2 ""
          updateProof (destructTactic name n1 n2 state)
      | none => stdout.putStrLn "Usage: destruct <name> [n1] [n2]"; repl stdin stdout env (some proof)
    else if cmd == "rewrite" || cmd == "rw" then
      match args.head? with
      | some name => updateProof (rewriteTactic name state)
      | none => stdout.putStrLn "Usage: rw <name>"; repl stdin stdout env (some proof)
    else if cmd == "refl" then
      updateProof (reflTactic state)
    else if cmd == "simp" then
      updateProof (simpTactic state)
    else if cmd == "stratify" then
      updateProof (stratifyTacticWithConfig env.evalConfig state)
    else if cmd == "elevate" then
      updateProof (elevateTactic args.head? state)
    else if cmd == "collapse_loop" then
      updateProof (collapseLoopTactic state)
    else if cmd == "sc_cut" then
      let vname := args.headD "x"
      match scCutTactic env.evalConfig vname state with
      | Except.ok (s, newCfg) =>
          stdout.putStrLn s!"Strongly Cantorian domain/atom '{vname}' registered."
          stdout.putStrLn (printState s)
          repl stdin stdout { env with evalConfig := newCfg } (some { proof with goals := s })
      | Except.error e =>
          stdout.putStrLn e
          repl stdin stdout env (some proof)
    else if cmd == "schonfinkel" then
      match schonfinkelTacticWithConfig env.evalConfig state with
      | Except.ok (s, comb) =>
          stdout.putStrLn s!"SKI Combinator: {reprStr comb}"
          stdout.putStrLn (printState s)
          repl stdin stdout env (some { proof with goals := s })
      | Except.error e =>
          stdout.putStrLn e
          repl stdin stdout env (some proof)
    else if cmd == "step" then
      updateProof (stepTacticWithConfig env.evalConfig state)
    else if cmd == "have" then
      if args.length < 2 then
        stdout.putStrLn "Usage: have <name> <formula>"
        repl stdin stdout env (some proof)
      else
        let name := args[0]!
        let formulaStr := String.intercalate " " (args.drop 1)
        match parseFormulaChecked formulaStr env.macros with
        | Except.ok f => updateProof (haveTactic name f state)
        | Except.error e => stdout.putStrLn s!"Parse error: {e}"; repl stdin stdout env (some proof)
    else if cmd == "qed" then
      if state.isEmpty then
        stdout.putStrLn s!"Proof accepted. Theorem '{proof.name}' registered."
        let newEnv := { env with theorems := (proof.name, proof.originalTarget) :: env.theorems }
        repl stdin stdout newEnv none
      else
        stdout.putStrLn s!"Proof is not complete ({state.length} goal(s) remaining)."
        repl stdin stdout env (some proof)
    else if cmd == "abort" then
      stdout.putStrLn "Proof aborted."
      repl stdin stdout env none
    else
      stdout.putStrLn s!"Unknown tactic '{cmd}'."
      repl stdin stdout env (some proof)

def main (args : List String) : IO Unit := do
  if args.contains "--ingest-smt" then
    let stdin ← IO.getStdin
    let content ← stdin.readToEnd
    let ok ← performEquivalenceCheck content
    if !ok then
      IO.Process.exit 1
    return ()

  if args.length >= 2 && (args[0]! == "--eval" || args[0]! == "--eval-strict" || args[0]! == "--eval-counting") then
    let cfg :=
      if args[0]! == "--eval-strict" then EvalConfig.strict
      else if args[0]! == "--eval-counting" then EvalConfig.counting
      else EvalConfig.default
    let formulaStr := String.intercalate " " args.tail
    match parseFormulaChecked formulaStr [] with
    | Except.error e =>
        IO.eprintln s!"Parse Error: {e}"
        IO.Process.exit 2
    | Except.ok f =>
        match checkStratCertified cfg f with
        | StratCert.valid w =>
            IO.println s!"Stratification successful. [{formatVerdictLabel cfg f}] Witness: {formatWitness w}"
            return ()
        | StratCert.invalid cyc =>
            let verts := match cyc with | [] => [] | e0 :: _ => cyc.map (·.src) ++ [e0.src]
            IO.eprintln s!"Extensionality Collision: {formatDetailedCycleSandbox verts cyc}"
            IO.Process.exit 1

  let stdin ← IO.getStdin
  let stdout ← IO.getStdout

  stdout.putStrLn "=== NF Sketches ITP ==="
  stdout.putStrLn "Type 'help' for a list of commands, or 'exit' to quit."
  repl stdin stdout {} none
