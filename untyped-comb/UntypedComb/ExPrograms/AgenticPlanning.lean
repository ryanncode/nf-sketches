import UntypedComb.CombLib.Agent
import UntypedComb.CombLib.CausalGraph
import UntypedComb.DAG
import UntypedComb.MCM
import UntypedComb.Realizability

open CombLib.Agent
open CombLib.Causal (saturated_boundary)
open UntypedComb

/-- Extracts live measured structural cost from a `PoleOutcome` (irreducible step count or budget penalty). -/
def poleStructuralCost (limit : Nat) : PoleOutcome → Nat
  | PoleOutcome.convergedNormalForm steps => steps
  | PoleOutcome.stepBudgetExceeded steps rem => steps + rem * limit
  | PoleOutcome.scCutExceeded steps rem => steps + rem * limit
  | PoleOutcome.negativeCycleRegress => limit + 1
  | PoleOutcome.resourceExhausted => limit + 1

/--
Topological Decision Routing: evaluates two candidate futures under live
bounded-pole realizability (`evalInPole`) and selects the path with fewer
irreducible interaction steps.
-/
def execute_planning_loop : IO Unit := do
  IO.println "Initializing Agentic Decision Matrix..."

  let agent_core := Comb.I
  let action_A := Comb.I
  let action_B := saturated_boundary

  let path_A := simulate_hypothetical agent_core action_A
  let path_B := simulate_hypothetical agent_core action_B

  let cfg : PoleConfig := { maxSteps := 64, scDepth := 0 }
  let (out_A, red_A) := evalInPole cfg path_A
  let (out_B, red_B) := evalInPole cfg path_B

  let cost_A := poleStructuralCost cfg.maxSteps out_A
  let cost_B := poleStructuralCost cfg.maxSteps out_B

  IO.println s!"Path A Outcome: {reprStr out_A} (structural steps={cost_A})"
  IO.println s!"Path B Outcome: {reprStr out_B} (structural steps={cost_B})"

  if cost_A <= cost_B then
    let mem := commit_to_memory red_A
    let (memOut, _) := evalInPole cfg mem
    IO.println s!"Selected Path A (lower structural cost); SC memory outcome={reprStr memOut}"
  else
    let mem := commit_to_memory red_B
    let (memOut, _) := evalInPole cfg mem
    IO.println s!"Selected Path B (lower structural cost); SC memory outcome={reprStr memOut}"

#eval! execute_planning_loop
