import UntypedComb
import UntypedComb.Diagnostic
import UntypedComb.Translation
import UntypedComb.MCM
import UntypedComb.DAG
import NfValidate

def main : IO Unit := do
  IO.println "Topologically-Guided Combinatory Logic Initialized."
  IO.println "Running NFI vs NFP Diagnostics inside the Untyped Engine..."
  match checkStrat phi_N with
  | some w =>
      IO.println "Stratification Successful. Witness Extracted."
      let baseWeight := UntypedComb.getWeightFromWitness w 1 (Var.bound 1)
      IO.println s!"Base Element (n) Weight: {baseWeight}"

      let compiledComb := UntypedComb.compileAndTWeaken phi_N w 1
      IO.println s!"Compiled and T-Weaked Comb: {reprStr compiledComb}"

      let liveDag := UntypedComb.toGraph compiledComb
      IO.println s!"Live Compiled Graph: {liveDag.nodes.size} nodes, {liveDag.edges.size} edges"
      match UntypedComb.calculateMinimumCycleMeanExact liveDag with
      | some lambda_star => IO.println s!"Compiled Graph exact λ* = {lambda_star.num}/{lambda_star.den}"
      | none => IO.println "Compiled Graph is acyclic (no negative-weight cycles)."

      let (cyclicDag, _) := UntypedComb.buildCyclicGraph compiledComb (-1)
      match UntypedComb.calculateMinimumCycleMeanExact cyclicDag with
      | some lambda_star =>
          IO.println s!"Cyclic Feedback Probe exact λ* = {lambda_star.num}/{lambda_star.den} (K-limit = {UntypedComb.computeKIterationLimit cyclicDag})"
      | none =>
          IO.println "Cyclic Feedback Probe unexpectedly acyclic."
  | none =>
      IO.println "Stratification Failed entirely."
