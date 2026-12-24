import Std.Data.HashMap
import UntypedComb.Core
import UntypedComb.DAG
import UntypedComb.Diagnostic

namespace UntypedComb

/-- Exact rational fraction `num / den` (`den > 0`) for kernel-clean Karp MCM comparisons. -/
structure RatFrac where
  num : Int
  den : Nat
  deriving Repr, BEq, DecidableEq

/-- Exact cross-multiplied strict less-than (`a.num / a.den < b.num / b.den`, assuming `den > 0`). -/
def ratLt (a b : RatFrac) : Bool :=
  a.num * Int.ofNat b.den < b.num * Int.ofNat a.den

/-- Exact cross-multiplied strict greater-than (`a.num / a.den > b.num / b.den`, assuming `den > 0`). -/
def ratGt (a b : RatFrac) : Bool :=
  a.num * Int.ofNat b.den > b.num * Int.ofNat a.den

/-- Exact cross-multiplied less-than-or-equal (`a.num / a.den ≤ b.num / b.den`, assuming `den > 0`). -/
def ratLe (a b : RatFrac) : Bool :=
  a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

private def optIntMin (a b : Option Int) : Option Int :=
  match a, b with
  | none, x => x
  | x, none => x
  | some x, some y => some (if x < y then x else y)

private def optRatMax (a b : Option RatFrac) : Option RatFrac :=
  match a, b with
  | none, x => x
  | x, none => x
  | some x, some y => some (if ratGt y x then y else x)

private def optRatMin (a b : Option RatFrac) : Option RatFrac :=
  match a, b with
  | none, x => x
  | x, none => x
  | some x, some y => some (if ratLt y x then y else x)

/-- Default per-SCC vertex budget guarding against O(V^2) Karp DP blowup (matches Rust `ResourceBudget::max_mcm_vertices`). -/
def defaultMaxMcmVertices : Nat := 512

private def karpMcmOnSubgraph (n : Nat) (edges : List (Nat × Nat × Int)) : Option RatFrac :=
  if n == 0 || edges.isEmpty then none else
  let incomingEdges := (List.range n).map (fun v =>
    edges.filter (fun (_, dst, _) => dst == v)
  )

  let stepF (f_prev : List (Option Int)) : List (Option Int) :=
    (List.range n).map (fun v =>
      let edges_v := incomingEdges.getD v []
      edges_v.foldl (fun acc (src, _, w) =>
        match f_prev.getD src none with
        | some u_val => optIntMin acc (some (u_val + w))
        | none => acc
      ) none
    )

  let f0 : List (Option Int) := List.replicate n (some 0)
  let rec buildF (k : Nat) (f_prev : List (Option Int)) (acc : List (List (Option Int))) :
      List (List (Option Int)) :=
    match k with
    | 0 => acc.reverse
    | k' + 1 =>
      let f_next := stepF f_prev
      buildF k' f_next (f_next :: acc)

  let fk_matrix := buildF n f0 [f0]
  let fn_row := fk_matrix.getD n []

  (List.range n).foldl (fun best v =>
    match fn_row.getD v none with
    | none => best
    | some fnv =>
      let maxV : Option RatFrac := (List.range n).foldl (fun maxAcc k =>
        let fk_row := fk_matrix.getD k []
        match fk_row.getD v none with
        | none => maxAcc
        | some fkv =>
          let cand : RatFrac := { num := fnv - fkv, den := n - k }
          optRatMax maxAcc (some cand)
      ) none
      optRatMin best maxV
  ) none

/--
SCC-scoped exact integer/rational Karp Minimum Cycle Mean (MCM) algorithm with
a per-SCC vertex budget (`maxSccVerts`).
Skips acyclic singleton SCCs with zero DP allocation, guards against O(V^2) blowup
on oversized SCCs (returning `none`), and takes the exact `RatFrac` minimum across
all cyclic SCCs (1-to-1 parity with Rust `ExecutionLimits::compute_for_graph_with_budget`).
-/
def calculateMinimumCycleMeanExactWithCap (d : DAG) (maxSccVerts : Nat := defaultMaxMcmVertices) :
    Option RatFrac := Id.run do
  let n := d.nodes.size
  if n == 0 then return none
  let sccs := findSCCs d
  let mut best : Option RatFrac := none
  for scc in sccs do
    if isCyclicSCC scc d then
      if scc.length > maxSccVerts then
        return none
      let mut localMap : Std.HashMap Nat Nat := {}
      let mut idx := 0
      for node in scc do
        localMap := localMap.insert node.id idx
        idx := idx + 1
      let mut localEdges : List (Nat × Nat × Int) := []
      for e in d.edges do
        match localMap[e.src.id]?, localMap[e.dst.id]? with
        | some lu, some lv => localEdges := (lu, lv, e.weight) :: localEdges
        | _, _ => pure ()
      match karpMcmOnSubgraph scc.length localEdges with
      | some cand => best := optRatMin best (some cand)
      | none => pure ()
  return best

/--
Exact integer/rational implementation of Karp's Minimum Cycle Mean (MCM) algorithm.
Uses SCC decomposition with the default `defaultMaxMcmVertices` cap, `Option Int` DP
states, and exact integer cross-multiplication for all fraction comparisons.
-/
def calculateMinimumCycleMeanExact (d : DAG) : Option RatFrac :=
  calculateMinimumCycleMeanExactWithCap d defaultMaxMcmVertices

/-- Backwards-compatible `Float` projection of `calculateMinimumCycleMeanExact`. -/
def calculateMinimumCycleMean (d : DAG) : Option Float :=
  match calculateMinimumCycleMeanExact d with
  | some r => some (Float.ofInt r.num / Float.ofNat r.den)
  | none => none

/-- Decidable exact check for whether a DAG's minimum cycle mean is bounded below by `bound`. -/
def verifyMcmLowerBound (d : DAG) (bound : RatFrac) : Bool :=
  match calculateMinimumCycleMeanExact d with
  | none => true
  | some mu => ratLe bound mu

def detectStratificationCollision (d : DAG) : Option String :=
  match calculateMinimumCycleMeanExact d with
  | some mu =>
    if mu.num < 0 then
      some "Extensionality Collision: Paradoxical regression isolated."
    else none
  | none => none

/--
Computes the exact K-Iteration depth limit (1-to-1 parity with Rust `ExecutionLimits`):
- Negative minimum cycle mean (`mu < 0`) => `0` (immediate halt on Extensionality Collision).
- Non-negative or acyclic => `d.nodes.size * 2`.
-/
def computeKIterationLimit (d : DAG) : Nat :=
  match calculateMinimumCycleMeanExact d with
  | some mu =>
    if mu.num < 0 then
      0
    else
      d.nodes.size * 2
  | none => d.nodes.size * 2

/--
Evaluates a combinator term using Karp's MCM-derived K-Iteration bound directly
from its compiled DAG topology.
-/
def normalizeWithMCM (t : Comb) (scLimit : Nat := 50000) : Comb :=
  let kLimit := computeKIterationLimit (toGraph t)
  normalize t kLimit scLimit

end UntypedComb
