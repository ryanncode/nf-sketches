import UntypedComb.Core
import UntypedComb.DAG
import UntypedComb.MCM
import UntypedComb.Realizability
import UntypedComb.Topological

namespace CombLib.Observables

open UntypedComb

/-- Computes the AST depth of a combinator term. -/
def compute_ast_depth : Comb → Nat
  | Comb.K => 1
  | Comb.S => 1
  | Comb.I => 1
  | Comb.U => 1
  | Comb.var _ => 1
  | Comb.app f x => 1 + max (compute_ast_depth f) (compute_ast_depth x)
  | Comb.t_inject x => 1 + compute_ast_depth x
  | Comb.lazy_thunk _ x => 1 + compute_ast_depth x
  | Comb.terminal _ => 1

/--
Structural Weight (Rest Mass proxy): derived from live DAG node count plus
exact non-negative Minimum Cycle Mean (if cyclic) rather than hardcoded scaling constants.
-/
def measure_rest_mass (knot : Comb) : Float :=
  let g := toGraph knot
  let baseNodes := g.nodes.size.toFloat
  match calculateMinimumCycleMeanExact g with
  | some mu => baseNodes + (Float.ofInt mu.num / Float.ofNat mu.den)
  | none => baseNodes

/--
Irreducible Interaction Density (Coupling proxy): ratio of executed reduction steps
over `(steps + nodeCount)`, bounded in `[0, 1)`.
-/
def compute_coupling_constant (steps : Nat) (nodeCount : Nat := 1) : Float :=
  let denom := steps + max nodeCount 1
  steps.toFloat / denom.toFloat

/--
Bounded Step Ratio (Resonance Magnitude): exact ratio of measured irreducible reduction
steps `t_c` to the configured bounded-pole step limit `t_0`.
-/
def measure_resonance_magnitude (collision_steps : Nat) (t_0 : Float := 256.0) : Float :=
  if t_0 <= 0.0 then 0.0 else collision_steps.toFloat / t_0

/-- Maps the engine's type-shifting `t_inject` to the Transition (T) operator. -/
def transition_operator (initial_state : Comb) : Comb :=
  Comb.t_inject initial_state

end CombLib.Observables
