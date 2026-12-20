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
# ParseStrat: Interactive REPL Sandbox for ITP
-/

--------------------------------------------------------------------------------
-- COMMAND LOOP
--------------------------------------------------------------------------------

structure GlobalEnv where
  theorems : List (String × Formula)
  macros : List (String × List String × Formula) := []
  deriving Repr, ToJson, FromJson

structure Session where
  env : GlobalEnv
  activeGoals : Option ProofState
  deriving Repr, ToJson, FromJson

def formatVarUI : Var → String
  | Var.free s =>
    let parts := s.splitOn "@"
    if parts.length > 0 then parts.head! else s
  | Var.bound n => s!"v{n}"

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
  | [] => "No more goals. Proof complete!"
  | g :: _ =>
    let ctxStr := String.intercalate "\n" (g.ctx.map (fun (n, f) => s!"{n} : {formatFormulaUI f}"))
    s!"\n{ctxStr}\n----------------------\n{formatFormulaUI g.target}\n"

partial def repl (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) (env : GlobalEnv) (ps : Option ProofState) : IO Unit := do
  stdout.putStr (if ps.isSome then "ITP> " else "> ")
  stdout.flush
  let line ← stdin.getLine
  let input := line.trimAscii.toString
  if input == "exit" then
    return ()

  let parts := input.splitOn " "
  let cmd := parts.head!
  let args := parts.tail

  if cmd == "help" then
    stdout.putStrLn "================================================================================"
    stdout.putStrLn "                              NF SKETCHES ITP HELP                              "
    stdout.putStrLn "================================================================================"
    stdout.putStrLn "Syntax & Operators:"
    stdout.putStrLn "  Connectives:   /\\ (AND), \\/ (OR), ~ (NOT), -> or → (IMPL), <-> (IFF)"
    stdout.putStrLn "  Set Theory:    in, e, ∈ (MEMBERSHIP), = (EQUALITY), < (STRATUM OFFSET)"
    stdout.putStrLn "  Quantifiers:   forall x, P / ∀ x, P    exists x, P / ∃ x, P"
    stdout.putStrLn "  Comprehension: { x | P }"
    stdout.putStrLn ""
    stdout.putStrLn "Environment & Macros:"
    stdout.putStrLn "  deff <name>(<args>) := <formula>  - Pre-compile and SCC-flatten an AST macro"
    stdout.putStrLn "  assume <name> <formula>           - Register a named axiom into context"
    stdout.putStrLn "  theorem <name> <formula>          - Initialize a new theorem proof goal"
    stdout.putStrLn "  show_goal                         - Display active goal context and target"
    stdout.putStrLn "  save_session <file.json>          - Persist session and theorems to JSON"
    stdout.putStrLn "  load_session <file.json>          - Load session and theorems from JSON"
    stdout.putStrLn "  eval <formula>                    - Evaluate formula topology and limits"
    stdout.putStrLn "  step <formula>                    - Step-by-step diagnostic constraint trace"
    stdout.putStrLn "  check_strat <formula>             - Run raw Bellman-Ford cycle check"
    stdout.putStrLn "  qed                               - Complete and register verified proof"
    stdout.putStrLn "  abort                             - Discard current proof attempt"
    stdout.putStrLn "  exit / quit                       - Exit REPL"
    stdout.putStrLn ""
    stdout.putStrLn "Proof Tactics:"
    stdout.putStrLn "  intro [name]                      - Introduce hypothesis or universal variable"
    stdout.putStrLn "  exact <name>                      - Close goal if hypothesis matches target"
    stdout.putStrLn "  apply <name>                      - Backward chaining on implication"
    stdout.putStrLn "  split                             - Split conjunction goal into sub-goals"
    stdout.putStrLn "  left / right                      - Prove left/right branch of disjunction"
    stdout.putStrLn "  destruct <name> [n1] [n2]         - Deconstruct hypothesis in context"
    stdout.putStrLn "  rewrite <name>                    - Equality substitution on target"
    stdout.putStrLn "  refl                              - Prove equality via DAG Isomorphism (SCC)"
    stdout.putStrLn "  simp                              - Unfold definitions into Normal Form"
    stdout.putStrLn "  have <name> <formula>             - Assert intermediate topological lemma"
    stdout.putStrLn "  cut <formula>                     - Diagnostic cut: branch on intermediate"
    stdout.putStrLn "  focus_hyp <name>                  - Move hypothesis to front of context"
    stdout.putStrLn "  defer                             - Rotate current goal to end of queue"
    stdout.putStrLn "  stratify                          - Oracle call: solve via Bellman-Ford"
    stdout.putStrLn "  elevate                           - Apply T-functor shift to variables"
    stdout.putStrLn "  collapse_loop                     - Contract 0-weight cycles mid-proof"
    stdout.putStrLn "  schonfinkel                       - Compile target to SKI combinator tree"
    stdout.putStrLn "================================================================================"
    repl stdin stdout env ps
  else if cmd == "save_session" then
    let filename := args.head!
    let session : Session := { env := env, activeGoals := ps }
    let json := toJson session
    IO.FS.writeFile filename json.pretty
    stdout.putStrLn s!"Session saved to {filename}."
    repl stdin stdout env ps
  else if cmd == "load_session" then
    let filename := args.head!
    match ← IO.FS.readFile filename |>.toBaseIO with
    | Except.ok content =>
      match Json.parse content with
      | Except.ok json =>
        match fromJson? json with
        | Except.ok (session : Session) =>
          stdout.putStrLn s!"Session loaded from {filename}."
          if session.activeGoals.isSome then
            stdout.putStrLn (printState session.activeGoals.get!)
          repl stdin stdout session.env session.activeGoals
        | Except.error e =>
          stdout.putStrLn s!"Failed to deserialize session: {e}"
          repl stdin stdout env ps
      | Except.error e =>
        stdout.putStrLn s!"Failed to parse JSON: {e}"
        repl stdin stdout env ps
    | Except.error _ =>
      stdout.putStrLn s!"Failed to read file {filename}."
      repl stdin stdout env ps
  else if cmd == "eval" then
    let formulaStr := String.intercalate " " args
    match parseFormula formulaStr env.macros with
    | some f =>
      match evaluateFullFormula f with
      | StratificationResult.success w => stdout.putStrLn s!"Stratification successful. Witness: {formatWitness w}"
      | StratificationResult.failure c e => stdout.putStrLn s!"Error: {formatDetailedCycleSandbox c e}"
      repl stdin stdout env ps
    | none =>
      stdout.putStrLn "Failed to parse formula."
      repl stdin stdout env ps
  else if cmd == "check_strat" then
    let formulaStr := String.intercalate " " args
    match parseFormula formulaStr env.macros with
    | some f =>
      match evaluateFullFormula f with
      | StratificationResult.success _ => stdout.putStrLn "Stratification successful. Topologically sound."
      | StratificationResult.failure _ _ => stdout.putStrLn "Error: Negative-weight cycle detected"
      repl stdin stdout env ps
    | none =>
      stdout.putStrLn "Failed to parse formula."
      repl stdin stdout env ps
  else if cmd == "step" then
    let formulaStr := String.intercalate " " args
    match parseFormula formulaStr env.macros with
    | some f =>
      let constraints := extractConstraints f
      stdout.putStrLn "--- Extracting Constraints ---"
      for c in constraints do
        stdout.putStrLn (reprStr c)

      let edges := buildEdges constraints
      let vars := getVars constraints

      stdout.putStrLn "--- Graph Nodes ---"
      for v in vars do
        stdout.putStrLn (reprStr v)

      stdout.putStrLn "--- Graph Edges ---"
      for e in edges do
        stdout.putStrLn (reprStr e)

      stdout.putStrLn "--- Running Bellman-Ford ---"
      match evaluateFullFormula f with
      | StratificationResult.success _ => stdout.putStrLn "Stratification successful."
      | StratificationResult.failure _ _ => stdout.putStrLn "Error: Negative-weight cycle detected"
      repl stdin stdout env ps
    | none =>
      stdout.putStrLn "Failed to parse formula."
      repl stdin stdout env ps
  else if cmd == "show_goal" then
    if ps.isSome then stdout.putStrLn (printState ps.get!) else stdout.putStrLn "No active goals."
    repl stdin stdout env ps
  else match ps with
  | none =>
    if cmd == "theorem" then
      let name := args.head!
      let formulaStr := String.intercalate " " args.tail
      match parseFormula formulaStr env.macros with
      | some f =>
        stdout.putStrLn s!"Starting proof of {name}"
        let initialGoal : Goal := { ctx := env.theorems, target := f }
        repl stdin stdout env (some [initialGoal])
      | none =>
        stdout.putStrLn "Failed to parse formula."
        repl stdin stdout env ps
    else if cmd == "deff" then
      -- Syntax: deff name(arg1, arg2) := formula (primary)
      -- Fallback: deff name arg1 arg2 := formula
      let eqIdx := args.findIdx? (fun x => x == ":=")
      match eqIdx with
      | some i =>
        let sigStr := String.intercalate " " (args.take i)
        let formulaStr := String.intercalate " " (args.drop (i + 1))
        let (macroName, macroParams) :=
          if sigStr.contains '(' && sigStr.contains ')' then
            let parts := sigStr.splitOn "("
            let name := parts.head!.trimAscii.toString
            let rest := (parts.tail!.head!.splitOn ")").head!.trimAscii.toString
            let rawParams := rest.splitOn ","
            let params := rawParams.map (fun s => s.trimAscii.toString) |>.filter (fun s => s.length > 0)
            (name, params)
          else
            let tokens := (args.take i).filter (fun s => s.length > 0)
            (tokens.headD "", tokens.drop 1)
        if macroName.isEmpty then
          stdout.putStrLn "Usage: deff <name>(<args>) := <formula>"
          repl stdin stdout env ps
        else
          match parseFormula formulaStr env.macros with
          | some f =>
            match evaluateFullFormula f with
            | StratificationResult.success _ =>
              stdout.putStrLn s!"Macro {macroName} defined and SCC flattened."
              repl stdin stdout { env with macros := (macroName, macroParams, f) :: env.macros } ps
            | StratificationResult.failure _ _ =>
              stdout.putStrLn "Failed to stratify macro. Negative cycle detected."
              repl stdin stdout env ps
          | none =>
            stdout.putStrLn "Failed to parse formula."
            repl stdin stdout env ps
      | none =>
        stdout.putStrLn "Usage: deff <name>(<args>) := <formula>"
        repl stdin stdout env ps
    else if cmd == "assume" then
      let name := args.head!
      let formulaStr := String.intercalate " " args.tail
      match parseFormula formulaStr env.macros with
      | some f =>
        stdout.putStrLn s!"Axiom {name} added."
        repl stdin stdout { env with theorems := (name, f) :: env.theorems } ps
      | none =>
        stdout.putStrLn "Failed to parse formula."
        repl stdin stdout env ps
    else
      stdout.putStrLn "Unknown command. Type 'help' for available commands."
      repl stdin stdout env ps
  | some state =>
    if cmd == "intro" then
      let name := if args.isEmpty then "H" else args.head!
      match introTactic name state with
      | Except.ok s => stdout.putStrLn (printState s); repl stdin stdout env (some s)
      | Except.error e => stdout.putStrLn e; repl stdin stdout env (some state)
    else if cmd == "exact" then
      let name := args.head!
      match exactTactic name state with
      | Except.ok s => stdout.putStrLn (printState s); repl stdin stdout env (some s)
      | Except.error e => stdout.putStrLn e; repl stdin stdout env (some state)
    else if cmd == "apply" then
      let name := args.head!
      match applyTactic name state with
      | Except.ok s => stdout.putStrLn (printState s); repl stdin stdout env (some s)
      | Except.error e => stdout.putStrLn e; repl stdin stdout env (some state)
    else if cmd == "split" then
      match splitTactic state with
      | Except.ok s => stdout.putStrLn (printState s); repl stdin stdout env (some s)
      | Except.error e => stdout.putStrLn e; repl stdin stdout env (some state)
    else if cmd == "left" then
      match leftTactic state with
      | Except.ok s => stdout.putStrLn (printState s); repl stdin stdout env (some s)
      | Except.error e => stdout.putStrLn e; repl stdin stdout env (some state)
    else if cmd == "right" then
      match rightTactic state with
      | Except.ok s => stdout.putStrLn (printState s); repl stdin stdout env (some s)
      | Except.error e => stdout.putStrLn e; repl stdin stdout env (some state)
    else if cmd == "focus_hyp" then
      let name := args.head!
      match focusHypTactic name state with
      | Except.ok s => stdout.putStrLn (printState s); repl stdin stdout env (some s)
      | Except.error e => stdout.putStrLn e; repl stdin stdout env (some state)
    else if cmd == "defer" then
      match deferTactic state with
      | Except.ok s => stdout.putStrLn (printState s); repl stdin stdout env (some s)
      | Except.error e => stdout.putStrLn e; repl stdin stdout env (some state)
    else if cmd == "cut" then
      let formulaStr := String.intercalate " " args
      match parseFormula formulaStr env.macros with
      | some f =>
        match evaluateFullFormula f with
        | StratificationResult.failure c e =>
          stdout.putStrLn "Extensionality Collision!"
          stdout.putStrLn (formatDetailedCycleSandbox c e)
          repl stdin stdout env (some state)
        | StratificationResult.success _ =>
          match cutTactic f state with
          | Except.ok s => stdout.putStrLn (printState s); repl stdin stdout env (some s)
          | Except.error e => stdout.putStrLn e; repl stdin stdout env (some state)
      | none =>
        stdout.putStrLn "Failed to parse formula for cut."
        repl stdin stdout env (some state)
    else if cmd == "destruct" then
      let name := args.head!
      let n1 := args.getD 1 ""
      let n2 := args.getD 2 ""
      match destructTactic name n1 n2 state with
      | Except.ok s => stdout.putStrLn (printState s); repl stdin stdout env (some s)
      | Except.error e => stdout.putStrLn e; repl stdin stdout env (some state)
    else if cmd == "rewrite" then
      let name := args.head!
      match rewriteTactic name state with
      | Except.ok s => stdout.putStrLn (printState s); repl stdin stdout env (some s)
      | Except.error e => stdout.putStrLn e; repl stdin stdout env (some state)
    else if cmd == "refl" then
      match reflTactic state with
      | Except.ok s => stdout.putStrLn (printState s); repl stdin stdout env (some s)
      | Except.error e => stdout.putStrLn e; repl stdin stdout env (some state)
    else if cmd == "simp" then
      match simpTactic state with
      | Except.ok s => stdout.putStrLn (printState s); repl stdin stdout env (some s)
      | Except.error e => stdout.putStrLn e; repl stdin stdout env (some state)
    else if cmd == "stratify" then
      match stratifyTactic state with
      | Except.ok s => stdout.putStrLn (printState s); repl stdin stdout env (some s)
      | Except.error e => stdout.putStrLn e; repl stdin stdout env (some state)
    else if cmd == "elevate" then
      match elevateTactic state with
      | Except.ok s => stdout.putStrLn (printState s); repl stdin stdout env (some s)
      | Except.error e => stdout.putStrLn e; repl stdin stdout env (some state)
    else if cmd == "collapse_loop" then
      match collapseLoopTactic state with
      | Except.ok s => stdout.putStrLn (printState s); repl stdin stdout env (some s)
      | Except.error e => stdout.putStrLn e; repl stdin stdout env (some state)
    else if cmd == "schonfinkel" then
      match schonfinkelTactic state with
      | Except.ok s => stdout.putStrLn (printState s); repl stdin stdout env (some s)
      | Except.error e => stdout.putStrLn e; repl stdin stdout env (some state)
    else if cmd == "have" then
      if args.isEmpty then
        stdout.putStrLn "Usage: have <name> <formula>"
        repl stdin stdout env (some state)
      else
        let name := args.head!
        let formulaStr := String.intercalate " " args.tail
        match parseFormula formulaStr env.macros with
        | some f =>
          match haveTactic name f state with
          | Except.ok s => stdout.putStrLn (printState s); repl stdin stdout env (some s)
          | Except.error e => stdout.putStrLn e; repl stdin stdout env (some state)
        | none =>
          stdout.putStrLn "Failed to parse formula for have."
          repl stdin stdout env (some state)
    else if cmd == "qed" then
      if state.isEmpty then
        stdout.putStrLn "Proof accepted."
        repl stdin stdout env none
      else
        stdout.putStrLn "Proof is not complete."
        repl stdin stdout env (some state)
    else if cmd == "abort" then
      stdout.putStrLn "Proof aborted."
      repl stdin stdout env none
    else
      stdout.putStrLn "Unknown tactic."
      repl stdin stdout env (some state)

def main (args : List String) : IO Unit := do
  if args.contains "--ingest-smt" then
    let stdin ← IO.getStdin
    let content ← stdin.readToEnd
    let ok ← performEquivalenceCheck content
    if !ok then
      IO.Process.exit 1
    return ()

  if args.length >= 2 && (args[0]! == "--eval" || args[0]! == "--eval-strict") then
    let strict := args[0]! == "--eval-strict"
    let formulaStr := String.intercalate " " args.tail
    let cfg := if strict then EvalConfig.strict else EvalConfig.default
    match parseFormulaChecked formulaStr [] with
    | Except.error e =>
        IO.eprintln s!"Parse Error: {e}"
        IO.Process.exit 2
    | Except.ok f =>
        match checkStratCertified cfg f with
        | StratCert.valid w =>
            IO.println s!"Stratification successful. Witness: {formatWitness w}"
            return ()
        | StratCert.invalid cyc =>
            let verts := match cyc with | [] => [] | e0 :: _ => cyc.map (·.src) ++ [e0.src]
            IO.eprintln s!"Extensionality Collision: {formatDetailedCycleSandbox verts cyc}"
            IO.Process.exit 1
        | StratCert.uncertified msg =>
            IO.eprintln s!"Uncertified: {msg}"
            IO.Process.exit 3

  let stdin ← IO.getStdin
  let stdout ← IO.getStdout

  stdout.putStrLn "=== NF Sketches ITP ==="
  stdout.putStrLn "Type 'help' for a list of commands, or 'exit' to quit."
  repl stdin stdout { theorems := [] } none
