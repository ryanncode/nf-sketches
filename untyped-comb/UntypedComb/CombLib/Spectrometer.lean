import UntypedComb.Core
import UntypedComb.DAG
import UntypedComb.Realizability
import UntypedComb.CombLib.Observables
import UntypedComb.CombLib.CausalGraph
import UntypedComb.CombLib.Accelerator

namespace CombLib.Spectrometer

open CombLib.Observables
open CombLib.Causal
open CombLib.Accelerator
open UntypedComb

/-- Ratio of DAG node count to total structural wire count (`nodes / max(edges, 1)`). -/
def compute_mq_ratio (knot : Comb) : Float :=
  let g := toGraph knot
  let m_0 := measure_rest_mass knot
  let edgeCount := max g.edges.size 1
  m_0 / edgeCount.toFloat

/--
Total bounded-pole decay timer: executes real β-reduction steps via `evalInPole`
up to `maxSteps` and returns the resolved combinator alongside exact measured ticks.
-/
def timed_syntactic_decay (unstable_mass : Comb) (maxSteps : Nat := 128) : (Comb × Nat) :=
  let (outcome, reduced) := evalInPole { maxSteps := maxSteps, scDepth := 0 } unstable_mass
  let steps := match outcome with
    | PoleOutcome.convergedNormalForm s => s
    | PoleOutcome.stepBudgetExceeded s _ => s
    | PoleOutcome.scCutExceeded s _ => s
    | PoleOutcome.negativeCycleRegress => 0
    | PoleOutcome.resourceExhausted => maxSteps
  (reduced, steps)

/-- Structural sharing density (`nodes / max(astDepth, 1)`) measuring DAG compression. -/
def measure_algorithmic_randomness (knot : Comb) : Float :=
  let g := toGraph knot
  let depth := max (compute_ast_depth knot) 1
  g.nodes.size.toFloat / depth.toFloat

end CombLib.Spectrometer
