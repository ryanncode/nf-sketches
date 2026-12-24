import UntypedComb.Core
import UntypedComb.DAG
import UntypedComb.MCM
import UntypedComb.Reduction
import UntypedComb.Realizability

namespace UntypedComb

-- Test: AST to DAG Translation Length
def testTranslationSize : Bool :=
  let c := Comb.app Comb.K Comb.I
  let d := toGraph c
  d.nodes.size == 3 && d.edges.size == 2

#eval testTranslationSize

-- Test: Identify trivial SCC in flat graph (should just be single nodes)
def testSCCFlat : Bool :=
  let c := Comb.app Comb.K Comb.I
  let d := toGraph c
  let sccs := findSCCs d
  sccs.length == 3 -- 3 separate nodes, no cycles

#eval testSCCFlat

-- Test: Cyclic DAG projection (conceptually represented here as self-referential compile)
def testAcyclicCompile : Bool :=
  let omega := Comb.app (Comb.var "x") (Comb.var "x")
  let compiled := compileAcyclic omega
  match compiled with
  | Comb.app (Comb.var "x") (Comb.var "x") => true
  | _ => false

#eval testAcyclicCompile

-- Test: Hash-consing shares duplicate leaves in a true DAG
def testHashConsingDAG : Bool :=
  let shared := Comb.app (Comb.var "x") (Comb.var "x")
  let d := toGraph shared
  d.nodes.size == 2 && d.edges.size == 2

#eval testHashConsingDAG

-- Test: Cyclic fixpoint graph triggers real SCC collapse via U-projection
def testCyclicSCCProjection : Bool :=
  let (d, rootId) := buildCyclicGraph (Comb.var "omega") 0
  let sccs := findSCCs d
  let collapsed := collapseSCCs d sccs rootId
  match collapsed with
  | Comb.app Comb.U (Comb.var "omega") => true
  | _ => false

#eval testCyclicSCCProjection

-- Test: Exact rational Karp MCM handles weights exceeding old 1e6 Float sentinel
def testExactMcmLargeWeights : Bool :=
  let (d, _) := buildCyclicGraph (Comb.var "big") 2000000
  calculateMinimumCycleMeanExact d == some { num := 2000000, den := 1 } &&
  computeKIterationLimit d == d.nodes.size * 2 &&
  verifyMcmLowerBound d { num := 1000000, den := 1 }

#eval testExactMcmLargeWeights

-- Test: Negative cycle halts with K-iteration limit 0 (1-to-1 parity with Rust ExecutionLimits)
def testExactMcmNegativeCycleHaltsZero : Bool :=
  let (d, _) := buildCyclicGraph (Comb.var "paradox") (-1)
  calculateMinimumCycleMeanExact d == some { num := -1, den := 1 } &&
  (detectStratificationCollision d).isSome &&
  computeKIterationLimit d == 0 &&
  !verifyMcmLowerBound d { num := 0, den := 1 }

#eval testExactMcmNegativeCycleHaltsZero

-- Test: Bounded-pole realizability converges on valid combinators and fails on negative-MCM / tight budget
def testRealizabilityPoleConvergence : Bool :=
  let cfg : PoleConfig := { maxSteps := 16, scDepth := 0 }
  let idSuite : List CounterEnv := [
    CounterEnv.applyArg (Comb.var "x"),
    CounterEnv.discardConst (Comb.var "ok")
  ]
  realizesOrthogonality cfg Comb.I idSuite &&
  (evalInPole cfg (Comb.app (Comb.app Comb.K (Comb.var "a")) (Comb.var "b"))).1 == PoleOutcome.convergedNormalForm 1

#eval testRealizabilityPoleConvergence

def testRealizabilityNegativeMcmAndTightBudget : Bool :=
  let (dNeg, _) := buildCyclicGraph (Comb.var "paradox") (-1)
  let negPole := PoleConfig.fromDAG dNeg
  let omega := Comb.app (Comb.app (Comb.app Comb.S Comb.I) Comb.I) (Comb.app (Comb.app Comb.S Comb.I) Comb.I)
  let tightPole : PoleConfig := { maxSteps := 3, scDepth := 0 }
  let scPole : PoleConfig := { maxSteps := 4, scDepth := 1 }
  (evalInPole negPole Comb.I).1 == PoleOutcome.negativeCycleRegress &&
  !satisfiesCounterEnv negPole Comb.I .idEnv &&
  (evalInPole tightPole omega).1 == PoleOutcome.stepBudgetExceeded 3 1 &&
  (evalInPole scPole omega).1 == PoleOutcome.scCutExceeded 2 1 &&
  satisfiesCounterEnv tightPole omega (.discardConst (Comb.var "safe"))

#eval testRealizabilityNegativeMcmAndTightBudget

-- Test: SCC-scoped Karp MCM computes exact minimum across disjoint SCCs and respects per-SCC vertex cap
def testSccScopedMcmAndCap : Bool :=
  -- Component 1: 2-node positive cycle (mean +2/2 = +1)
  -- Component 2: 3-node negative cycle (mean -1/3)
  let nodes : Array (NodeId × Comb) := #[
    (⟨0⟩, Comb.var "a0"), (⟨1⟩, Comb.var "a1"),
    (⟨2⟩, Comb.var "b0"), (⟨3⟩, Comb.var "b1"), (⟨4⟩, Comb.var "b2")
  ]
  let edges : Array Edge := #[
    { src := ⟨0⟩, dst := ⟨1⟩, weight := 1 },
    { src := ⟨1⟩, dst := ⟨0⟩, weight := 1 },
    { src := ⟨2⟩, dst := ⟨3⟩, weight := 0 },
    { src := ⟨3⟩, dst := ⟨4⟩, weight := 0 },
    { src := ⟨4⟩, dst := ⟨2⟩, weight := -1 }
  ]
  let d : DAG := { nodes := nodes, edges := edges }
  let exactOk := calculateMinimumCycleMeanExactWithCap d 4 == some { num := -1, den := 3 }
  let capOk := calculateMinimumCycleMeanExactWithCap d 2 == none
  exactOk && capOk

#eval testSccScopedMcmAndCap

-- Test: Multi-node disconnected cycle GC reclaims 1-, 2-, and 3-node floating cycles while preserving rooted graphs
def testReclaimDisconnectedCycles : Bool :=
  let nodes : Array (NodeId × Comb) := #[
    (⟨0⟩, Comb.var "root"),
    (⟨1⟩, Comb.var "liveA"), (⟨2⟩, Comb.var "liveB"),
    (⟨3⟩, Comb.var "loop1"),
    (⟨4⟩, Comb.var "cyc2A"), (⟨5⟩, Comb.var "cyc2B"),
    (⟨6⟩, Comb.var "cyc3X"), (⟨7⟩, Comb.var "cyc3Y"), (⟨8⟩, Comb.var "cyc3Z")
  ]
  let edges : Array Edge := #[
    { src := ⟨0⟩, dst := ⟨1⟩, weight := 0 },
    { src := ⟨1⟩, dst := ⟨2⟩, weight := 0 },
    { src := ⟨2⟩, dst := ⟨1⟩, weight := 0 },
    { src := ⟨3⟩, dst := ⟨3⟩, weight := 0 },
    { src := ⟨4⟩, dst := ⟨5⟩, weight := 0 },
    { src := ⟨5⟩, dst := ⟨4⟩, weight := 0 },
    { src := ⟨6⟩, dst := ⟨7⟩, weight := 0 },
    { src := ⟨7⟩, dst := ⟨8⟩, weight := 0 },
    { src := ⟨8⟩, dst := ⟨6⟩, weight := 0 }
  ]
  let d : DAG := { nodes := nodes, edges := edges }
  let gc := reclaimDisconnectedCycles d [⟨0⟩]
  gc.nodes.size == 3 && gc.edges.size == 3

#eval testReclaimDisconnectedCycles

end UntypedComb
