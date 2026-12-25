import Lean
import NfValidate.Statements
import NfValidate.KIterationBound
import NfValidate.NegativeCycleExtraction

/-!
# NfValidate.PrintAxioms — Automated Canonicity & Flat-Universe Audit Gate

Enforces three strict elaboration-time invariants across the certified
weak-stratification kernel and graph-theoretic foundations:
1. **Zero-Axiom Executable Checkers:** Core witness/cycle checkers, desugarer,
   constraint extractors, and total Bellman-Ford fallback depend on literally zero axioms.
2. **Constructive Proof Core (`Classical.choice`-Free):** Soundness proofs of
   the witness/cycle checkers, graph-to-syntax equivalence, telescoping sums,
   finite-list pigeonhole, total certification, and closed-constant conservativity
   depend on zero `Classical.choice`, `sorryAx`, `Lean.ofReduceBool`, or
   `Lean.trustCompiler` (at most `propext`/`Quot.sound`).
3. **Standard-Axiom Solver Contracts & Flat `Type 0`/`Prop`:** Top-level solver
   contracts (`NfValidate.Statements`) allow only standard Lean axioms
   (`propext`, `Classical.choice`, `Quot.sound`) — banning `sorryAx`,
   `Lean.ofReduceBool`, and `Lean.trustCompiler` — and **every** audited
   declaration must have empty universe parameters (`levelParams.isEmpty`).
-/

namespace NfValidate.PrintAxioms

open Lean

private def constructiveAxioms : List Name :=
  [``propext, ``Quot.sound]

private def standardAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

/-- Executable kernel checkers, desugarer & extractors that MUST depend on zero axioms. -/
private def zeroAxiomKernelDefs : List Name :=
  [ ``verifyWitness
  , ``verifyNegativeCycle
  , ``desugarFormula
  , ``extractConstraintsAux
  , ``extractConstraintsForConfig
  , ``buildEdges
  , ``relaxEdges
  , ``solveBellmanFordFallback
  ]

/-- Core certification, graph-theory & conservativity theorems that MUST be `Classical.choice`-free. -/
private def constructiveTheorems : List Name :=
  [ ``verifyWitness_sound
  , ``verifyNegativeCycle_sound
  , ``desugarFormula_strict
  , ``stratified_of_satisfies
  , ``satisfies_of_stratified
  , ``relaxEdges_converged
  , ``path_inequality
  , ``no_valid_context_for_negative_cycle
  , ``list_has_duplicate_of_subset
  , ``path_has_duplicate
  , ``negative_cycle_of_update
  , ``cycleWeightSum_negative_of_strict_ineq
  , ``NfValidate.TotalCertification.solveBellmanFordFallback_valid
  , ``NfValidate.TotalCertification.solveBellmanFordFallback_invalid
  , ``NfValidate.ClosedConstantConservativity.raw_V_in_V_unstratified
  , ``NfValidate.ClosedConstantConservativity.isStratifiedAux_shift
  , ``NfValidate.ClosedConstantConservativity.defUniversalAt_stratified
  , ``NfValidate.ClosedConstantConservativity.defEmptyAt_stratified
  , ``NfValidate.ClosedConstantConservativity.closedConstants_conservative
  , ``NfValidate.ClosedConstantConservativity.specker_forbids_V_stcan_domain
  , ``NfValidate.ClosedConstantConservativity.specker_forbids_V_stcan_var
  ]

/-- End-to-end solver contract theorems audited under standard Lean axioms only. -/
private def standardAxiomContracts : List Name :=
  [ ``NfValidate.Statements.certified_stratification_sound_contract
  , ``NfValidate.Statements.certified_strict_sound_contract
  , ``NfValidate.Statements.certified_stratification_complete_contract
  , ``NfValidate.Statements.certified_strict_complete_contract
  , ``NfValidate.Statements.certified_stratification_total_contract
  , ``NfValidate.Statements.closedConstants_conservative_contract
  , ``NfValidate.Statements.stratification_sound_contract
  , ``NfValidate.Statements.checkStrat_sound_contract
  , ``certified_stratification_sound
  , ``certified_strict_sound
  , ``certified_stratification_complete
  , ``certified_strict_complete
  , ``certified_stratification_total
  , ``stratification_decidable_under_config
  , ``stratification_sound
  , ``checkStrat_sound
  , ``k_iteration_bound
  , ``relaxEdges_monotone
  ]

private def assertFlatUniverse (decl : Name) : MetaM Unit := do
  let info ← getConstInfo decl
  if !info.levelParams.isEmpty then
    throwError s!"Universe polymorphism {info.levelParams} detected in flat audited declaration '{decl}'"

#eval show MetaM Unit from do
  for decl in zeroAxiomKernelDefs do
    assertFlatUniverse decl
    let axioms ← Lean.collectAxioms decl
    if !axioms.isEmpty then
      throwError s!"Expected 0 axioms in executable kernel '{decl}', found {axioms.toList}"

  for decl in constructiveTheorems do
    assertFlatUniverse decl
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      if !constructiveAxioms.contains ax then
        throwError s!"Forbidden non-constructive axiom '{ax}' detected in constructive theorem '{decl}'"

  for decl in standardAxiomContracts do
    assertFlatUniverse decl
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      if !standardAxioms.contains ax then
        throwError s!"Forbidden axiom '{ax}' detected in audited contract '{decl}'"

  IO.println s!"[NfValidate.PrintAxioms] PASSED ({zeroAxiomKernelDefs.length} zero-axiom checkers; {constructiveTheorems.length} Classical.choice-free proofs; {standardAxiomContracts.length} standard-axiom contracts; all flat Type 0/Prop)."

end NfValidate.PrintAxioms
