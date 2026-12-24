import NfValidate
import NfValidate.StratificationSoundness

/-!
# NfValidate.Statements — Frozen Verification Contract

Pins the exact public theorem signatures of the certified NF weak-stratification
kernel. Any breaking change to these specifications or introduction of forbidden
axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`) is rejected by
`NfValidate.PrintAxioms` during `lake build`.
-/

namespace NfValidate.Statements

/-- Frozen contract: SC-parameterized certified witness soundness. -/
theorem certified_stratification_sound_contract
    (cfg : EvalConfig) (f : Formula) (w : StratificationWitness)
    (h : checkStratCertified cfg f = StratCert.valid w) :
    IsStratifiedWithSC cfg false 0 f (lookupWitness w) :=
  certified_stratification_sound cfg f w h

/-- Frozen contract: Pure Quine NF strict witness soundness. -/
theorem certified_strict_sound_contract
    (f : Formula) (w : StratificationWitness)
    (h : checkStratCertified EvalConfig.strict f = StratCert.valid w) :
    IsStratified f (lookupWitness w) :=
  certified_strict_sound f w h

/-- Frozen contract: SC-parameterized certified refutation completeness. -/
theorem certified_stratification_complete_contract
    (cfg : EvalConfig) (f : Formula) (cyc : List Edge)
    (h : checkStratCertified cfg f = StratCert.invalid cyc) :
    ¬ ∃ ctx, IsStratifiedWithSC cfg false 0 f ctx :=
  certified_stratification_complete cfg f cyc h

/-- Frozen contract: Pure Quine NF strict refutation completeness. -/
theorem certified_strict_complete_contract
    (f : Formula) (cyc : List Edge)
    (h : checkStratCertified EvalConfig.strict f = StratCert.invalid cyc) :
    ¬ ∃ ctx, IsStratified f ctx :=
  certified_strict_complete f cyc h

/-- Frozen contract: Total certification (valid witness or negative-cycle refutation, no uncertified fallback). -/
theorem certified_stratification_total_contract (cfg : EvalConfig) (f : Formula) :
    (∃ w, checkStratCertified cfg f = StratCert.valid w ∧ IsStratifiedWithSC cfg false 0 f (lookupWitness w)) ∨
    (∃ cyc, checkStratCertified cfg f = StratCert.invalid cyc ∧ ¬ ∃ ctx, IsStratifiedWithSC cfg false 0 f ctx) :=
  certified_stratification_total cfg f

/-- Frozen contract: Legacy `evaluateStratification` soundness wrapper. -/
theorem stratification_sound_contract
    (f : Formula) (w : StratificationWitness)
    (h : evaluateStratification f = StratificationResult.success w) :
    IsStratified f (lookupWitness w) :=
  stratification_sound f w h

/-- Frozen contract: Legacy `checkStrat` soundness bridge (used by `seq-embed`). -/
theorem checkStrat_sound_contract
    (f : Formula) (w : StratificationWitness)
    (h : checkStrat f = some w) :
    IsStratified f (lookupWitness w) :=
  checkStrat_sound f w h

end NfValidate.Statements
