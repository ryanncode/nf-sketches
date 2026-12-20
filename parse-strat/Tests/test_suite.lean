import NfValidate
import ParseStrat

/-!
# ParseStrat: Automated Test Suite

This module provides an automated test suite for the `nf-validate` strict
stratification engine. It verifies the detection of topological cycles,
demonstrating the algorithmic boundaries where strict global leveling
mathematically halts.
-/

open Formula

-- Helper functions to assert the result type during compilation
def isSuccess (res : StratificationResult) : Bool :=
  match res with
  | StratificationResult.success _ => true
  | StratificationResult.failure _ _ => false

def isFailure (res : StratificationResult) : Bool :=
  not (isSuccess res)

def assertTest (name : String) (f : Formula) (expectSuccess : Bool) : IO Bool := do
  match evaluateFullFormula f with
  | StratificationResult.success witness =>
      if expectSuccess then
        IO.println s!"[PASS] {name}\n  Result: Stratifiable\n  Witness: {formatWitness witness}"
        return true
      else
        IO.println s!"[FAIL] {name}\n  Expected Unstratifiable, but found valid assignment:\n  Witness: {formatWitness witness}"
        return false

  | StratificationResult.failure cycle edges =>
      if not expectSuccess then
        let cycleDetail := formatDetailedCycleSandbox cycle edges
        IO.println s!"[PASS] {name}\n  Result: Unstratifiable\n  {cycleDetail}"
        return true
      else
        let cycleDetail := formatDetailedCycleSandbox cycle edges
        IO.println s!"[FAIL] {name}\n  Expected Stratifiable, but found contradiction:\n  {cycleDetail}"
        return false

-- Override mem and eq to use Var.free
def mem (x y : String) : Formula := Formula.atom (Atomic.mem (Var.free x) (Var.free y))
def eq (x y : String) : Formula := Formula.atom (Atomic.eq (Var.free x) (Var.free y))
def univ_str (x : String) (f : Formula) : Formula := Formula.univ 0 x f

--------------------------------------------------------------------------------
-- 1. Base Atomic Stratification
--------------------------------------------------------------------------------
def test_base_mem : Formula := mem "x" "y"
def test_base_eq : Formula := eq "x" "y"

--------------------------------------------------------------------------------
-- 2. Transitive Type Shifts and Equality Merging
--------------------------------------------------------------------------------
-- x ∈ y ∧ y ∈ z ∧ z ∈ w (Valid sequential typing)
def test_transitive : Formula :=
  conj (mem "x" "y") (conj (mem "y" "z") (mem "z" "w"))

--------------------------------------------------------------------------------
-- 3. Strict Conjunctive Disjunction (1A: No DNF Partial-Success Loophole)
--------------------------------------------------------------------------------
-- (x ∈ y ∧ y ∈ z) ∨ (x ∈ x)
-- Unstratifiable because all atomic constraints in a scope must stratify together.
def test_disj_unstrat : Formula :=
  disj (conj (mem "x" "y") (mem "y" "z")) (mem "x" "x")

-- V ∈ V passes under default SC config (V pre-registered outside comprehensions),
-- fails under strict mode, while undeclared x ∈ x fails under both.
def test_v_in_v : Formula := mem "V" "V"
def test_comp_v_in_v : Formula := Formula.comp 1 "V" (mem "V" "V")

--------------------------------------------------------------------------------
-- 4. Implication and Negation Semantics
--------------------------------------------------------------------------------
-- ¬(x ∈ y ∧ y ∈ z)
-- Tests pushNeg and De Morgan's laws: ¬(x ∈ y) ∨ ¬(y ∈ z). Both branches stratifiable.
def test_neg_conj : Formula :=
  neg (conj (mem "x" "y") (mem "y" "z"))

-- x ∈ y → y ∈ z
-- Tests implication expansion: ¬(x ∈ y) ∨ (y ∈ z). Both branches stratifiable.
def test_impl : Formula :=
  impl (mem "x" "y") (mem "y" "z")

--------------------------------------------------------------------------------
-- 5. Universal Quantification
--------------------------------------------------------------------------------
-- ∀x, x ∈ y
-- The validator should extract constraints bypassing the quantifier.
def test_univ : Formula :=
  univ_str "x" (mem "x" "y")

--------------------------------------------------------------------------------
-- 6. Total Failure (All DNF Branches Unstratifiable)
--------------------------------------------------------------------------------
-- (x ∈ x) ∨ (y ∈ z ∧ z ∈ y)
-- Both the left branch and right branch contain cycles. Must return failure.
def paradox_all_fail : Formula :=
  disj (mem "x" "x") (conj (mem "y" "z") (mem "z" "y"))

--------------------------------------------------------------------------------
-- 7. Known Paradoxes (Cyclical Constraints)
--------------------------------------------------------------------------------
-- x ∈ x (Russell's paradox base case)
def paradox_russell : Formula :=
  mem "x" "x"

-- x ∈ y ∧ y ∈ x (2-cycle)
def paradox_2cycle : Formula :=
  conj (mem "x" "y") (mem "y" "x")

-- x ∈ y ∧ y ∈ z ∧ z ∈ x (3-cycle)
def paradox_3cycle : Formula :=
  conj (mem "x" "y") (conj (mem "y" "z") (mem "z" "x"))

-- x = y ∧ y ∈ x (Equality constraint cycle)
def paradox_eq_cycle : Formula :=
  conj (eq "x" "y") (mem "y" "x")

--------------------------------------------------------------------------------
-- 8. Soundness Test (Dynamic Re-leveling)
--------------------------------------------------------------------------------
-- Tests deep AST scope partitioning as verified in the soundness proof.
-- Formula: (x ∈ y) ∧ ∀w(y ∈ w) ∧ ∀v(v ∈ x)
-- Demonstrates successful isolation of distinct scopes (0, 1, 2) without
-- unintended variable collision or canonical contradiction.
def test_dynamic_soundness : Formula :=
  conj (mem "x" "y")
    (conj (Formula.univ 1 "w" (Formula.atom (Atomic.mem (Var.free "y") (Var.bound 0))))
          (Formula.univ 2 "v" (Formula.atom (Atomic.mem (Var.bound 0) (Var.free "x")))))

--------------------------------------------------------------------------------
-- Execution and Verification Assertions
--------------------------------------------------------------------------------

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

def runReplTest (name : String) (file : String) (expected : List String)
    (forbidden : List String := ["Parse error", "Unknown tactic", "Unknown command", "not found", "does not match", "Proof is not complete", "Error:"]) : IO Bool := do
  let out ← IO.Process.output { cmd := "sh", args := #["-c", s!"lake exe parse-strat < {file}"] }
  if out.exitCode != 0 then
    IO.println s!"[FAIL] REPL Test: {name} (exit {out.exitCode})\n{out.stderr}\n{out.stdout}"
    return false
  let missing := expected.filter (fun s => !containsSubstr out.stdout s)
  let bad := forbidden.filter (fun s => containsSubstr out.stdout s)
  if !missing.isEmpty || !bad.isEmpty then
    IO.println s!"[FAIL] REPL Test: {name}"
    if !missing.isEmpty then IO.println s!"  Missing expected substrings: {reprStr missing}"
    if !bad.isEmpty then IO.println s!"  Found forbidden substrings: {reprStr bad}"
    IO.println s!"  Stdout:\n{out.stdout}"
    return false
  IO.println s!"[PASS] REPL Test: {name}"
  return true

def main : IO Unit := do
  let mut allOk := true
  let formulaChecks : List (String × Formula × Bool) := [
    ("Base Mem", test_base_mem, true),
    ("Base Eq", test_base_eq, true),
    ("Transitive Shift", test_transitive, true),
    ("Strict Conjunctive Disjunction Rejects x in x", test_disj_unstrat, false),
    ("Universal Set V in V (Default SC)", test_v_in_v, true),
    ("Comprehension {V | V in V} Rejected", test_comp_v_in_v, false),
    ("Negation Push", test_neg_conj, true),
    ("Implication", test_impl, true),
    ("Universal", test_univ, true),
    ("DNF Total Failure", paradox_all_fail, false),
    ("Russell Paradox", paradox_russell, false),
    ("2-Cycle", paradox_2cycle, false),
    ("3-Cycle", paradox_3cycle, false),
    ("Equality Cycle", paradox_eq_cycle, false),
    ("Dynamic Soundness Partitioning", test_dynamic_soundness, true)
  ]
  for (name, f, expect) in formulaChecks do
    let ok ← assertTest name f expect
    if !ok then allOk := false

  let replChecks : List (String × String × List String × List String) := [
    ("SC Stability", "Tests/test_sc_stability.txt", ["Stratification successful."], ["Parse error", "Unknown tactic", "not found", "Error:"]),
    ("Cut/Focus/Defer", "Tests/test_cut_focus_defer.txt", ["Macro SUBSET defined", "Stratification successful.", "Proof aborted.", "Contradiction Path:"], ["Parse error", "Unknown tactic", "not found", "does not match"]),
    ("Collision on Cut", "Tests/test_cut_collision.txt", ["Extensionality Collision!", "Proof aborted."], ["Parse error", "Unknown tactic"]),
    ("Strategic Cut", "Tests/test_strategic_cut.txt", ["Proof accepted. Theorem 'Union_Addition' registered."], ["Parse error", "Unknown tactic", "not found", "does not match", "Proof is not complete", "Error:"]),
    ("Kuratowski Bounds", "Tests/test_kuratowski_bounds.txt", ["Stratification successful."], ["Parse error", "Unknown tactic", "Error:"]),
    ("Quine Pair Injectivity", "Tests/test_q_injective.txt", ["Stratification successful.", "Proof aborted."], ["Parse error", "Unknown tactic", "Error:"]),
    ("Strict Subset Asymmetry", "Tests/test_strict_subset_asym.txt", ["Proof accepted. Theorem 'Strict_Sub_Asym' registered."], ["Parse error", "Unknown tactic", "not found", "does not match", "Proof is not complete", "Error:"]),
    ("Distributivity (L/R)", "Tests/test_distributivity_lr.txt", ["Proof accepted. Theorem 'Distributivity_LR' registered."], ["Parse error", "Unknown tactic", "not found", "does not match", "Proof is not complete", "Error:"]),
    ("Subset Transitivity", "Tests/test_subset_transitivity.txt", ["Proof accepted. Theorem 'Subset_Trans' registered."], ["Parse error", "Unknown tactic", "not found", "does not match", "Proof is not complete", "Error:"]),
    ("Burali-Forti (<)", "Tests/test_burali_forti.txt", ["Proof accepted. Theorem 'Burali_Forti_Paradox_Lt' registered."], ["Parse error", "Unknown tactic", "not found", "does not match", "Proof is not complete", "Error:"]),
    ("All Sound Tactics", "Tests/test_tactic_mockups.txt",
      ["Proof accepted. Theorem 'Test_Simp_Refl' registered.",
       "Proof accepted. Theorem 'Test_Stratify_Comp' registered.",
       "Proof accepted. Theorem 'Test_Universal_Bedrock' registered.",
       "Proof accepted. Theorem 'Test_Quine_SC' registered.",
       "SKI Combinator:",
       "Proof accepted. Theorem 'Test_Loop' registered.",
       "Proof accepted. Theorem 'Test_Have' registered."],
      ["Parse error", "Unknown tactic", "not found", "does not match", "Proof is not complete", "Error:"]),
    ("Shadowing & Schonfinkel Parity", "Tests/test_shadowing_parity.txt",
      ["Proof accepted. Theorem 'Shadow_Parity' registered.", "SKI Combinator:", "Proof aborted."],
      ["Parse error", "Unknown tactic", "not found", "does not match", "Proof is not complete", "Error:"])
  ]
  for (name, file, exp, forb) in replChecks do
    let ok ← runReplTest name file exp forb
    if !ok then allOk := false

  -- Adversarial NegativeControl: schonfinkel bound-variable abstraction & capture avoidance
  let fBoundEq := Formula.univ 1 "x" (Formula.atom (Atomic.eq (Var.bound 0) (Var.bound 0)))
  let combBoundEq := reprStr (ITP.schonfinkelFormula fBoundEq)
  if containsSubstr combBoundEq "__b_" || containsSubstr combBoundEq "\"b0\"" || !containsSubstr combBoundEq "Comb.I" then
    IO.println s!"[FAIL] schonfinkel failed to abstract bound variable in ∀x. x = x: {combBoundEq}"
    allOk := false
  else
    IO.println "[PASS] NegativeControl: schonfinkel abstracts bound variables in ∀x. x = x"

  let fCapture := Formula.univ 1 "x"
    (Formula.conj
      (Formula.atom (Atomic.eq (Var.bound 0) (Var.free "y")))
      (Formula.atom (Atomic.mem (Var.free "y") (Var.free "x"))))
  let combCapture := reprStr (ITP.schonfinkelFormula fCapture)
  if containsSubstr combCapture "__b_" || !containsSubstr combCapture "Comb.var \"x\"" then
    IO.println s!"[FAIL] schonfinkel captured outer free x or leaked binder key: {combCapture}"
    allOk := false
  else
    IO.println "[PASS] NegativeControl: schonfinkel preserves outer free x without capture"

  -- Adversarial NegativeControl: parser AST node budget parity (low-depth wide conjunction)
  let wideFormula := String.intercalate " /\\ " (List.replicate 15 "x = y")
  match ParseStrat.Parser.parseFormulaChecked wideFormula [] 20 with
  | Except.error msg =>
      if containsSubstr msg "AST Node Limit Exceeded" then
        IO.println "[PASS] NegativeControl: Parser enforces AST node budget on wide formulas"
      else
        IO.println s!"[FAIL] Parser rejected wide formula with unexpected error: {msg}"
        allOk := false
  | Except.ok _ =>
      IO.println "[FAIL] Parser failed to enforce maxNodes budget on wide formula"
      allOk := false

  if !allOk then
    throw (IO.userError "TEST SUITE FAILED!")
  else
    IO.println "ALL FORMULA & REPL TESTS PASSED!"

#eval! main
