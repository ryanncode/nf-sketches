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

-- V ∈ V passes under default pure NF closed-constant desugaring (V#0: 0, V#1: 1),
-- fails under strict raw syntax; {x | x ∈ V ∧ V ∈ V} passes in pure NF, while
-- bound shadowing {V | V ∈ V} (b0 ∈ b0), Russell {x | x ∈ V ∧ ~(x ∈ x)}, and
-- singleton-map on V all fail.
def test_v_in_v : Formula := mem "V" "V"
def test_comp_v_shadowed : Formula := Formula.comp 1 "V" (Formula.atom (Atomic.mem (Var.bound 0) (Var.bound 0)))
def test_comp_free_v_in_v : Formula :=
  Formula.comp 1 "x" (conj (Formula.atom (Atomic.mem (Var.bound 0) (Var.free "V"))) (mem "V" "V"))
def test_comp_russell_in_v : Formula :=
  Formula.comp 1 "x" (conj (Formula.atom (Atomic.mem (Var.bound 0) (Var.free "V")))
    (neg (Formula.atom (Atomic.mem (Var.bound 0) (Var.bound 0)))))
def test_singleton_map_on_v : Formula :=
  conj (Formula.atom (Atomic.qpair (Var.free "p") (Var.free "x") (Var.free "s")))
    (conj (mem "x" "s") (mem "x" "V"))
-- Unstratified induction over N: {n | n ∈ N ∧ n ∈ A ∧ {n} ∈ B ∧ A = B}
def test_unstrat_induction_n : Formula :=
  Formula.comp 1 "n"
    (conj (Formula.atom (Atomic.mem (Var.bound 0) (Var.free "N")))
      (conj (Formula.atom (Atomic.mem (Var.bound 0) (Var.free "A")))
        (conj (conj (Formula.atom (Atomic.mem (Var.bound 0) (Var.free "__set_0")))
                    (mem "__set_0" "B"))
              (eq "A" "B"))))
def test_unguarded_disj_n : Formula :=
  disj (mem "n" "N") (mem "n" "n")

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
    ("Universal Set V in V (Pure NF Closed-Constant Desugaring)", test_v_in_v, true),
    ("Comprehension {x | x in V /\\ V in V} Valid in Pure NF", test_comp_free_v_in_v, true),
    ("Shadowed Comprehension {V | V in V} Rejected", test_comp_v_shadowed, false),
    ("Russell Inside V {x | x in V /\\ ~(x in x)} Rejected", test_comp_russell_in_v, false),
    ("Singleton Map on V Rejected (Specker)", test_singleton_map_on_v, false),
    ("Unstratified Induction Over N Rejected Without Axiom of Counting", test_unstrat_induction_n, false),
    ("Unguarded Disjunction n in N \\/ n in n Rejected", test_unguarded_disj_n, false),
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

  -- Strict raw syntax rejects V in V; Counting mode allows unstratified induction over N while still rejecting unguarded disjunctions & Specker violations
  if isSuccess (evaluateFormulaWithConfig EvalConfig.strict test_v_in_v) then
    IO.println "[FAIL] Raw strict mode should reject un-desugared V in V"
    allOk := false
  else
    IO.println "[PASS] Raw Strict Mode rejects un-desugared V in V"

  if !isSuccess (evaluateFormulaWithConfig EvalConfig.counting test_unstrat_induction_n) then
    IO.println "[FAIL] Axiom of Counting mode should accept unstratified induction over n in N"
    allOk := false
  else
    IO.println "[PASS] Axiom of Counting accepts unstratified induction over n in N"

  if isSuccess (evaluateFormulaWithConfig EvalConfig.counting test_unguarded_disj_n) then
    IO.println "[FAIL] Axiom of Counting must NOT propagate stCan guards across disjunction"
    allOk := false
  else
    IO.println "[PASS] Axiom of Counting rejects unguarded disjunction n in N \\/ n in n"

  if isSuccess (evaluateFormulaWithConfig EvalConfig.counting test_singleton_map_on_v) then
    IO.println "[FAIL] Axiom of Counting must still reject singleton map on V (Specker)"
    allOk := false
  else
    IO.println "[PASS] Axiom of Counting still rejects singleton map on V (Specker)"

  match EvalConfig.mkChecked ["V"] ["V"] [] with
  | Except.error _ => IO.println "[PASS] EvalConfig.mkChecked rejects V in stCanDomains (Specker)"
  | Except.ok _ =>
      IO.println "[FAIL] EvalConfig.mkChecked allowed V in stCanDomains!"
      allOk := false

  match EvalConfig.mkChecked ["x"] [] [] with
  | Except.error _ => IO.println "[PASS] EvalConfig.mkChecked rejects unverified closed constant 'x'"
  | Except.ok _ =>
      IO.println "[FAIL] EvalConfig.mkChecked allowed unverified closed constant 'x'!"
      allOk := false

  match ITP.scCutTactic EvalConfig.default "V" [{ ctx := [], target := test_v_in_v }] with
  | Except.error _ => IO.println "[PASS] sc_cut V rejected per Specker's theorem"
  | Except.ok _ =>
      IO.println "[FAIL] sc_cut V was accepted!"
      allOk := false

  -- Defining-binder scoping & comprehension term link regression suite
  let parsedChecks : List (String × EvalConfig × String × Bool) := [
    ("Comprehension Quine Atom {x | x = y} = y Rejected", EvalConfig.default, "{x | x = y} = y", false),
    ("Disguised Self-Membership y in {x | y in x} Rejected", EvalConfig.default, "y in {x | y in x}", false),
    ("Free Vars Across Quantifier x in y /\\ (forall z . y in x) Rejected", EvalConfig.default, "x in y /\\ (forall z . y in x)", false),
    ("Outer Bound Var Across Nested Binder Rejected", EvalConfig.default, "forall x . (x in y /\\ exists z . y in x)", false),
    ("Nested Quine-Atom Comprehension {x | x = {y | y = x}} Rejected", EvalConfig.default, "{x | x = {y | y = x}}", false),
    ("Nested Singleton Membership {x | x in {y | y = x}} Accepted", EvalConfig.default, "{x | x in {y | y = x}}", true),
    ("Sibling Binders Independent (forall x . x in y) /\\ (forall x . y in x) Accepted", EvalConfig.default, "(forall x . x in y) /\\ (forall x . y in x)", true),
    ("Comprehension Identity {x | x in V} = V Raw-Stratified (Strict)", EvalConfig.strict, "{x | x in V} = V", true),
    ("Comprehension Membership {x | x in V} in V Accepted (Pure NF)", EvalConfig.default, "{x | x in V} in V", true),
    ("Comprehension Membership {x | x in V} in V Rejected (Strict)", EvalConfig.strict, "{x | x in V} in V", false)
  ]
  for (name, cfg, src, expect) in parsedChecks do
    match ParseStrat.Parser.parseFormulaChecked src [] with
    | Except.error err =>
        IO.println s!"[FAIL] {name}: parse error {err}"
        allOk := false
    | Except.ok f =>
        let ok := isSuccess (evaluateFormulaWithConfig cfg f) == expect
        if ok then
          IO.println s!"[PASS] {name}"
        else
          IO.println s!"[FAIL] {name}: expected {expect}"
          allOk := false

  if !allOk then
    throw (IO.userError "TEST SUITE FAILED!")
  else
    IO.println "ALL FORMULA & REPL TESTS PASSED!"

#eval! main
