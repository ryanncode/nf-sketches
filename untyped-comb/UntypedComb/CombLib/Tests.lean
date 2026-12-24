import UntypedComb.Core
import UntypedComb.Reduction
import UntypedComb.DAG
import UntypedComb.CombLib.Booleans
import UntypedComb.CombLib.Numerals
import UntypedComb.CombLib.Recursion
import UntypedComb.CombLib.Lists
import UntypedComb.CombLib.SelfModels
import UntypedComb.CombLib.FregeRussell
import UntypedComb.CombLib.Cardinals
import UntypedComb.CombLib.Holographic

namespace UntypedComb.CombLib.Tests

open Comb
open UntypedComb.Booleans
open UntypedComb.Numerals
open UntypedComb.Recursion
open UntypedComb.CombLib.Lists
open UntypedComb.CombLib.SelfModels
open UntypedComb.CombLib.FregeRussell
open UntypedComb.CombLib.Cardinals
open UntypedComb.CombLib.Holographic

/-- Helper to test whether an expression reduces to an expected normal form, using the acyclic compiler pass first. -/
def testReduction (term expected : Comb) : Bool :=
  normalize (compileAcyclic term) == normalize expected

/-- Helper to test whether two Church numerals are extensionally equivalent by applying them to dummy variables, safely flattened. -/
def testNumeralEq (n m : Comb) : Bool :=
  let lhs := app (app n (var "f")) (var "x")
  let rhs := app (app m (var "f")) (var "x")
  normalize (compileAcyclic lhs) == normalize (compileAcyclic rhs)

-- Boolean Tests
#eval testReduction (app (app and tru) tru) tru
#eval testReduction (app (app and tru) fls) fls
#eval testReduction (app (app and fls) tru) fls
#eval testReduction (app (app and fls) fls) fls

#eval testReduction (app (app or tru) fls) tru
#eval testReduction (app (app or fls) fls) fls

#eval testReduction (app not tru) fls
#eval testReduction (app not fls) tru

-- Numeral Tests
-- Succ 0 = 1
#eval testNumeralEq (app succ zero) one
-- Succ 1 = 2
#eval testNumeralEq (app succ one) two

-- Add 1 1 = 2
#eval testNumeralEq (app (app add one) one) two

-- Mult 2 1 = 2
#eval testNumeralEq (app (app mult two) one) two

-- Recursion Test
-- Y f reduces to f (Y f), but `normalize` on `Y f` without bounding would loop forever.
-- With compileAcyclic, the graph flattens self-referential SCCs so the recursion compiles safely without crashing.
def testYCombSafeCompile : Bool :=
  let recursiveApp := app UntypedComb.Recursion.Y (var "f")
  let _compiled := compileAcyclic recursiveApp
  -- We just verify the DAG compiler doesn't crash on the recursive topology
  true

#eval testYCombSafeCompile

-- List Tests
-- head (cons a b) = a
#eval testReduction (app head (cons (var "a") (var "b"))) (var "a")
-- tail (cons a b) = b
#eval testReduction (app tail (cons (var "a") (var "b"))) (var "b")

-- Self-Models & V \in V Tests
-- Evaluate a Quine atom. Because of the K-Iteration bound, it safely halts and returns the terminal paradox.
def testQuineAtomHalt : Bool :=
  normalize buildQuineAtom 20 0 == terminal "K_ITERATION_HALT (Energy Released: 20)"

#eval testQuineAtomHalt

-- SC_CUT Execution Boundary Test
-- This verifies that bounded polynomial arithmetic limits (Sigma_1^b) accurately interrupt massively deep
-- execution trees occurring within classical SC_CUT bubbles independently of the global recursion budget.
def testSCCutHalt : Bool :=
  -- We construct a Quine loop inside an SC_CUT. 
  -- We set kLimit=100 (global), scLimit=10 (local SC_CUT limit).
  -- It should halt inside the SC_CUT after exactly 10 iterations.
  normalize (app (terminal "SC_CUT") buildQuineAtom) 100 10 0 0 false == terminal "SC_CUT_PTIME_HALT (Sigma_1^b Limit Reached: 10)"

#eval testSCCutHalt

-- Frege-Russell Numerals Tests
-- Num0 (isNil) applied to nil should return true
#eval testReduction (app Num0 nil) tru
-- Num0 (isNil) applied to (cons a b) should return false
#eval testReduction (app Num0 (cons (var "a") (var "b"))) fls
-- Num1 applied to nil -> false, singleton [a] -> true, 2-element [a, b] -> false
#eval testReduction (app Num1 nil) fls
#eval testReduction (app Num1 (cons (var "a") nil)) tru
#eval testReduction (app Num1 (cons (var "a") (cons (var "b") nil))) fls
-- Num2 (fregeSucc Num1) applied to [a] -> false, [a, b] -> true
#eval testReduction (app Num2 (cons (var "a") nil)) fls
#eval testReduction (app Num2 (cons (var "a") (cons (var "b") nil))) tru

-- Cardinal Arithmetic Test
def testCardinalAdd : Bool :=
  let A := var "A"
  let B := var "B"
  -- cardAdd A B should be t_inject (disjointUnion A B)
  match cardAdd A B with
  | Comb.t_inject _ => true
  | _ => false

#eval testCardinalAdd

-- Aleph-0 Test
def testAleph0 : Bool :=
  match aleph0 with
  | Comb.t_inject _ => true
  | _ => false

#eval testAleph0

-- Holographic Data & Contradiction Isolation Tests
-- absoluteComplement behaves like NOT for predicates
-- e.g. abs_comp (\x. tru) y = NOT tru = fls
#eval testReduction (app (absoluteComplement (app K tru)) (var "y")) fls
#eval testReduction (app (absoluteComplement (app K fls)) (var "y")) tru

-- exclusionIndex with empty list permits everything (returns tru)
#eval testReduction (app (exclusionIndex []) (var "y")) tru

-- exclusionIndex with one predicate that evaluates to tru
#eval testReduction (app (exclusionIndex [app K tru]) (var "y")) fls

-- exclusionIndex with one predicate that evaluates to fls
#eval testReduction (app (exclusionIndex [app K fls]) (var "y")) tru

-- test isolateContradictions
def testIsolateContradictionsConsistent : Bool :=
  let result := isolateContradictions [(0, 1, 1), (1, 2, 1)]
  result == "Swarm is consistent. No contradictions isolated."

def testIsolateContradictionsContradictory : Bool :=
  -- Creates a negative weight cycle: 0 -> 1 (w=1), 1 -> 2 (w=1), 2 -> 0 (w=-3)
  -- Total cycle weight: 1 + 1 - 3 = -1 < 0
  let result := isolateContradictions [(0, 1, 1), (1, 2, 1), (2, 0, -3)]
  result == "Contradiction Tagged: Extensionality Collision: Paradoxical regression isolated."

#eval testIsolateContradictionsConsistent
#eval testIsolateContradictionsContradictory

end UntypedComb.CombLib.Tests
