import NfValidate

/-!
# [EXPERIMENTAL / QUARANTINED] Bowler's Acyclic Translation Algorithm

> **QUARANTINE NOTICE:** Moved out of the verified `NfValidate` kernel namespace.
> This prototype currently contains **zero formal proofs** and has known structural
> bugs tracked in `prd-nf-sketches.md` §6.1:
> 1. `injectProjection` binds `Formula.univ (scope + 1) s!"fused_{seed}"` but
>    references `Var.free s!"fused_{seed}"` instead of `Var.bound 0`.
> 2. `acyclicEq` only constrains `isProj1` (missing `isProj2`).
> 3. `flattenGraphAux` can drop variables / project non-pair variables.
>
> Do not treat outputs of this module as formally verified until semantic
> preservation and acyclicity theorems are proved.

This module sketches the core translation mechanism for evaluating the theorem
that "stratified = acyclic" under weak stratification. By mapping arbitrary
stratified comprehension formulas into finite axiomatizations, it establishes
the structural prerequisites necessary to replace $O(V \cdot E)$ cycle detection
with an $O(V+E)$ Directed Acyclic Graph (DAG) topological sort.

## Topological Constraints
1. No path > 1 between $u$ and $v$.
2. All occurrences of $x$ are free, or bound by the same exact quantifier.
3. No atomic formula occurs more than once.
4. Propositional connectives are restricted to negation and disjunction (with
   conjunction and implication mapped via definitional expansion).
-/

namespace Bowler

-- Generates a unique fresh variable for diversification
def freshVar (prefixName : String) (seed : Nat) : Var :=
  Var.free s!"{prefixName}_{seed}"

-- 1. Defitional Expansion
-- Ensure all formulas are reduced to strictly use `neg` and `disj` logic.
-- Conjunction and implication are mapped via De Morgan's and material implication.
def expandConnectives : Formula → Formula
  | Formula.conj p q => Formula.neg (Formula.disj (Formula.neg (expandConnectives p)) (Formula.neg (expandConnectives q)))
  | Formula.impl p q => Formula.disj (Formula.neg (expandConnectives p)) (expandConnectives q)
  | Formula.neg p => Formula.neg (expandConnectives p)
  | Formula.disj p q => Formula.disj (expandConnectives p) (expandConnectives q)
  | Formula.univ n x p => Formula.univ n x (expandConnectives p)
  | Formula.exist n x p => Formula.exist n x (expandConnectives p)
  | Formula.comp n x p => Formula.comp n x (expandConnectives p)
  | p => p

-- 2. Quine Ordered Pairs Implementation
-- Replaces Kuratowski pairs with Quine ordered pairs to maintain homogeneous typing.
-- A Quine ordered pair `\langle x, y \rangle` exists at the exact same type level as `x` and `y`.
-- Here we synthesize the structure for `Pair(p)` and `Proj(z, p)`.
-- Under NF, a Quine ordered pair is typically defined using a specific set-theoretic construction.
-- For the acyclic translation, we need to express "p is a Quine ordered pair of x and y".
-- As a foundational logic engine, we need `isPair(p)` and `isProj(z, p)` to map to valid acyclic AST components.
def isPair (_scope : Nat) (p x y : Var) : Formula :=
  Formula.atom (Atomic.qpair p x y)

def isProj1 (_scope : Nat) (z p : Var) : Formula :=
  Formula.atom (Atomic.qproj1 z p)

def isProj2 (_scope : Nat) (z p : Var) : Formula :=
  Formula.atom (Atomic.qproj2 z p)

-- 3. The Equality Relation [=] Synthesis
-- Synthesized acyclically as {p | Pair(p) \wedge (\exists x.(\forall z.Proj(z,p) \rightarrow x=z))}
def acyclicEq (scope : Nat) (p x y z : Var) : Formula :=
  -- Pair(p) \wedge \exists x. \forall z. (Proj1(z, p) \rightarrow x = z)
  -- Note: A complete acyclic representation requires mapping both projections to avoid cycles
  let proj_impl := Formula.impl (isProj1 scope z p) (Formula.atom (Atomic.eq x z))
  let forall_z := Formula.univ scope "z" proj_impl
  let exists_x := Formula.neg (Formula.univ (scope + 1) "x" (Formula.neg forall_z))
  Formula.conj (isPair scope p x y) exists_x

-- 4. Universal Set (V) Map
-- V = {x | (\exists y. x = y)}
def acyclicV (scope : Nat) (x y : Var) : Formula :=
  let x_eq_y := Formula.atom (Atomic.eq x y)
  let exists_y := Formula.neg (Formula.univ scope "y" (Formula.neg x_eq_y))
  Formula.comp (scope + 1) "x" exists_y

-- 5. Boolean Union Map (a \cup b)
-- {x | x \in a \vee x \in b}
def acyclicUnion (scope : Nat) (x a b : Var) : Formula :=
  let x_in_a := Formula.atom (Atomic.mem x a)
  let x_in_b := Formula.atom (Atomic.mem x b)
  Formula.comp scope "x" (Formula.disj x_in_a x_in_b)

-- 6. Acyclic Graph Flattening
-- Identifies Harmless Cycles via O(V+E) Kosaraju's SCC on 0-weight edges.

/--
  Retrieves the forward neighbors of a vertex `u` by filtering edges where `u` is the source
  and the edge weight is exactly 0. This restricts traversal to "same-level" structural equivalences.
-/
def getNeighbors (edges : List Edge) (u : ScopedVar) : List ScopedVar :=
  edges.filter (fun e => e.src == u && e.weight == 0) |>.map (fun e => e.dst)

structure TarjanState where
  index : Nat := 1
  indices : List (ScopedVar × Nat) := []
  lowlinks : List (ScopedVar × Nat) := []
  onStack : List ScopedVar := []
  stack : List ScopedVar := []
  sccs : List (List ScopedVar) := []

def lookupIdx (k : ScopedVar) (l : List (ScopedVar × Nat)) : Nat :=
  match l.find? (fun (id, _) => id == k) with
  | some (_, v) => v
  | none => 0

def insertIdx (k : ScopedVar) (v : Nat) (l : List (ScopedVar × Nat)) : List (ScopedVar × Nat) :=
  (k, v) :: l.filter (fun (id, _) => id != k)

partial def tarjanSCC (edges : List Edge) (v : ScopedVar) (state : TarjanState) : TarjanState :=
  let idx := state.index
  let s1 := { state with 
    indices := insertIdx v idx state.indices,
    lowlinks := insertIdx v idx state.lowlinks,
    index := idx + 1,
    onStack := v :: state.onStack,
    stack := v :: state.stack
  }
  
  let neighbors := getNeighbors edges v
  let s2 := neighbors.foldl (fun s w =>
    if lookupIdx w s.indices == 0 then
      let s_after := tarjanSCC edges w s
      let low_v := lookupIdx v s_after.lowlinks
      let low_w := lookupIdx w s_after.lowlinks
      { s_after with lowlinks := insertIdx v (min low_v low_w) s_after.lowlinks }
    else if s.onStack.contains w then
      let low_v := lookupIdx v s.lowlinks
      let index_w := lookupIdx w s.indices
      { s with lowlinks := insertIdx v (min low_v index_w) s.lowlinks }
    else
      s
  ) s1

  if lookupIdx v s2.lowlinks == lookupIdx v s2.indices then
    let rec popSCC (stack : List ScopedVar) (onStack : List ScopedVar) (scc : List ScopedVar) : List ScopedVar × List ScopedVar × List ScopedVar :=
      match stack with
      | [] => ([], onStack, scc)
      | w :: rest =>
        let newOnStack := onStack.filter (fun id => id != w)
        let newScc := w :: scc
        if w == v then
          (rest, newOnStack, newScc)
        else
          popSCC rest newOnStack newScc
    
    let (newStack, newOnStack, scc) := popSCC s2.stack s2.onStack []
    { s2 with stack := newStack, onStack := newOnStack, sccs := scc :: s2.sccs }
  else
    s2

/--
  Finds all Strongly Connected Components (SCCs) connected by 0-weight edges using Tarjan's single-pass algorithm.
  Filters out trivial components (length 1) to return only the "Harmless Cycles" where variables
  must be collapsed/fused to restore an acyclic DAG.
-/
def findSCCs (vars : List ScopedVar) (edges : List Edge) : List (List ScopedVar) :=
  let finalState := vars.foldl (fun state v =>
    if lookupIdx v state.indices != 0 then state else tarjanSCC edges v state
  ) {}
  finalState.sccs.filter (fun c => c.length > 1)

/--
  Given a variable `v` in a specific `scope`, checks if it belongs to a harmless cycle (SCC).
  If it does, it returns the canonical representative of that SCC (the first element).
  If `v` is already the canonical element or isn't in an SCC, it returns `none`.
-/
def expandVar (sccs : List (List ScopedVar)) (v : Var) (scope : Nat) : Option Var :=
  let sv := (v, scope)
  let matchingSCC := sccs.find? (fun c => c.contains sv)
  match matchingSCC with
  | some (canonical :: _) => if canonical.1 != v then some canonical.1 else none
  | _ => none

/--
  Syntactically injects an existential projection to fuse cyclical variables.
  It generates a fresh variable, binds it via an existential (represented cleanly here as negated universal),
  and constrains it using `isProj1` so the logic engine treats it as functionally collapsed.
-/
def injectProjection (scope : Nat) (p : Var) (seed : Nat) (inner : Var → Formula) : Formula :=
  let v_fresh := freshVar "fused" seed
  let proj := isProj1 scope v_fresh p
  let inner_f := inner v_fresh
  -- \exists v_fresh. (proj \land inner)
  -- \equiv \neg \forall v_fresh (\neg proj \lor \neg inner)
  let or_expr := Formula.disj (Formula.neg proj) (Formula.neg inner_f)
  Formula.neg (Formula.univ (scope + 1) s!"fused_{seed}" or_expr)

/--
  A combinator that determines whether a variable needs to be wrapped in a fusion projection.
  If the variable is in an SCC (`ev = some pv`), it generates the nested projection closure.
  Returns the bound variable to use, the updated seed for name generation, and the closure wrapper.
-/
def wrapProj (scope : Nat) (seed : Nat) (v : Var) (ev : Option Var) : (Var × Nat × (Formula → Formula)) :=
  match ev with
  | none => (v, seed, id)
  | some pv =>
      let fv := freshVar "fused" seed
      (fv, seed + 1, fun inner => injectProjection scope pv seed (fun _ => inner))

/--
  Recursively traverses the Abstract Syntax Tree (AST) of the formula.
  At each atomic proposition, it checks if the associated variables belong to an SCC
  (a zero-weight semantic cycle). If they do, it structurally rewrites the formula
  by dynamically fusing those variables via `wrapProj` constraints.
-/
def flattenGraphAux (sccs : List (List ScopedVar)) : Nat → Nat → Formula → Formula × Nat

  | scope, seed, Formula.atom (Atomic.lt x y) =>
      let (rx, s1, wx) := wrapProj scope seed x (expandVar sccs x scope)
      let (ry, s2, wy) := wrapProj scope s1 y (expandVar sccs y scope)
      (wx (wy (Formula.atom (Atomic.lt rx ry))), s2)
  | scope, seed, Formula.atom (Atomic.eq x y) =>
      let (rx, s1, wx) := wrapProj scope seed x (expandVar sccs x scope)
      let (ry, s2, wy) := wrapProj scope s1 y (expandVar sccs y scope)
      (wx (wy (Formula.atom (Atomic.eq rx ry))), s2)
  | scope, seed, Formula.atom (Atomic.mem x y) =>
      let (rx, s1, wx) := wrapProj scope seed x (expandVar sccs x scope)
      let (ry, s2, wy) := wrapProj scope s1 y (expandVar sccs y scope)
      (wx (wy (Formula.atom (Atomic.mem rx ry))), s2)
  | scope, seed, Formula.atom (Atomic.qpair p x y) =>
      let (rp, s1, wp) := wrapProj scope seed p (expandVar sccs p scope)
      let (rx, s2, wx) := wrapProj scope s1 x (expandVar sccs x scope)
      let (ry, s3, wy) := wrapProj scope s2 y (expandVar sccs y scope)
      (wp (wx (wy (Formula.atom (Atomic.qpair rp rx ry)))), s3)
  | scope, seed, Formula.atom (Atomic.qproj1 z p) =>
      let (rz, s1, wz) := wrapProj scope seed z (expandVar sccs z scope)
      let (rp, s2, wp) := wrapProj scope s1 p (expandVar sccs p scope)
      (wz (wp (Formula.atom (Atomic.qproj1 rz rp))), s2)
  | scope, seed, Formula.atom (Atomic.qproj2 z p) =>
      let (rz, s1, wz) := wrapProj scope seed z (expandVar sccs z scope)
      let (rp, s2, wp) := wrapProj scope s1 p (expandVar sccs p scope)
      (wz (wp (Formula.atom (Atomic.qproj2 rz rp))), s2)
  | scope, seed, Formula.atom (Atomic.app z u v) =>
      let (rz, s1, wz) := wrapProj scope seed z (expandVar sccs z scope)
      let (ru, s2, wu) := wrapProj scope s1 u (expandVar sccs u scope)
      let (rv, s3, wv) := wrapProj scope s2 v (expandVar sccs v scope)
      (wz (wu (wv (Formula.atom (Atomic.app rz ru rv)))), s3)
  | scope, seed, Formula.atom (Atomic.lam z x t) =>
      let (rz, s1, wz) := wrapProj scope seed z (expandVar sccs z scope)
      let (rx, s2, wx) := wrapProj scope s1 x (expandVar sccs x scope)
      let (rt, s3, wt) := wrapProj scope s2 t (expandVar sccs t scope)
      (wz (wx (wt (Formula.atom (Atomic.lam rz rx rt)))), s3)
  | scope, seed, Formula.neg p =>
      let (p', s') := flattenGraphAux sccs scope seed p
      (Formula.neg p', s')
  | scope, seed, Formula.conj p q =>
      let (p', s1) := flattenGraphAux sccs scope seed p
      let (q', s2) := flattenGraphAux sccs scope s1 q
      (Formula.conj p' q', s2)
  | scope, seed, Formula.disj p q =>
      let (p', s1) := flattenGraphAux sccs scope seed p
      let (q', s2) := flattenGraphAux sccs scope s1 q
      (Formula.disj p' q', s2)
  | scope, seed, Formula.impl p q =>
      let (p', s1) := flattenGraphAux sccs scope seed p
      let (q', s2) := flattenGraphAux sccs scope s1 q
      (Formula.impl p' q', s2)
  | _scope, seed, Formula.univ n x p =>
      let (p', s') := flattenGraphAux sccs n seed p
      (Formula.univ n x p', s')
  | _scope, seed, Formula.exist n x p =>
      let (p', s') := flattenGraphAux sccs n seed p
      (Formula.exist n x p', s')
  | _scope, seed, Formula.comp n x p =>
      let (p', s') := flattenGraphAux sccs n seed p
      (Formula.comp n x p', s')

def flattenGraph (f : Formula) : Formula :=
  let constraints := extractConstraints f
  let edges := buildEdges constraints
  let vars := getFormulaVars f
  let sccs := findSCCs vars edges
  (flattenGraphAux sccs 0 0 f).1

end Bowler
