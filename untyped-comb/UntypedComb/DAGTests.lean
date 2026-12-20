import UntypedComb.Core
import UntypedComb.DAG
import UntypedComb.Reduction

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

end UntypedComb
