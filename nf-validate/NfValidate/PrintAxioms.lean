import Lean
import NfValidate.Statements

/-!
# NfValidate.PrintAxioms — Automated Axiom Audit Gate

Verifies at elaboration time that every master theorem in `NfValidate` and
`NfValidate.Statements` depends solely on standard Lean foundational axioms
(`propext`, `Classical.choice`, `Quot.sound`), explicitly banning `sorryAx`,
`Lean.ofReduceBool`, and `Lean.trustCompiler`.
-/

namespace NfValidate.PrintAxioms

open Lean

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

private def auditedTheorems : List Name :=
  [ ``NfValidate.Statements.certified_stratification_sound_contract
  , ``NfValidate.Statements.certified_strict_sound_contract
  , ``NfValidate.Statements.certified_stratification_complete_contract
  , ``NfValidate.Statements.certified_strict_complete_contract
  , ``NfValidate.Statements.stratification_sound_contract
  , ``NfValidate.Statements.checkStrat_sound_contract
  , ``certified_stratification_sound
  , ``certified_strict_sound
  , ``certified_stratification_complete
  , ``certified_strict_complete
  , ``stratification_sound
  , ``checkStrat_sound
  , ``verifyWitness_sound
  , ``verifyNegativeCycle_sound
  , ``stratifiedWithSC_of_satisfies
  , ``satisfies_of_stratifiedWithSC
  ]

#eval show MetaM Unit from do
  for decl in auditedTheorems do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      if !allowedAxioms.contains ax then
        throwError s!"Forbidden axiom '{ax}' detected in audited theorem '{decl}'"
  IO.println s!"[NfValidate.PrintAxioms] PASSED ({auditedTheorems.length} theorems; zero sorryAx/ofReduceBool/trustCompiler)."

end NfValidate.PrintAxioms
