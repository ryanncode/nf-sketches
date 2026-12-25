import NfValidate
import NfValidate.StratificationSoundness
import NfValidate.ClosedConstantConservativity

/-!
# NfValidate.Statements — Frozen Verification Contract

Pins the exact public theorem signatures of the certified NF weak-stratification
kernel. Any breaking change to these specifications or introduction of forbidden
axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`) is rejected by
`NfValidate.PrintAxioms` during `lake build`.
-/

namespace NfValidate.Statements

/-- Frozen contract: Config-parameterized certified witness soundness. -/
theorem certified_stratification_sound_contract
    (cfg : EvalConfig) (f : Formula) (w : StratificationWitness)
    (h : checkStratCertified cfg f = StratCert.valid w) :
    IsStratifiedUnderConfig cfg f (lookupWitness w) :=
  certified_stratification_sound cfg f w h

/-- Frozen contract: Raw pure 1937 Quine NF strict witness soundness. -/
theorem certified_strict_sound_contract
    (f : Formula) (w : StratificationWitness)
    (h : checkStratCertified EvalConfig.strict f = StratCert.valid w) :
    IsStratified f (lookupWitness w) :=
  certified_strict_sound f w h

/-- Frozen contract: Config-parameterized certified refutation completeness. -/
theorem certified_stratification_complete_contract
    (cfg : EvalConfig) (f : Formula) (cyc : List Edge)
    (h : checkStratCertified cfg f = StratCert.invalid cyc) :
    ¬ ∃ ctx, IsStratifiedUnderConfig cfg f ctx :=
  certified_stratification_complete cfg f cyc h

/-- Frozen contract: Raw pure 1937 Quine NF strict refutation completeness. -/
theorem certified_strict_complete_contract
    (f : Formula) (cyc : List Edge)
    (h : checkStratCertified EvalConfig.strict f = StratCert.invalid cyc) :
    ¬ ∃ ctx, IsStratified f ctx :=
  certified_strict_complete f cyc h

/-- Frozen contract: Total certification (valid witness or negative-cycle refutation, no uncertified fallback). -/
theorem certified_stratification_total_contract (cfg : EvalConfig) (f : Formula) :
    (∃ w, checkStratCertified cfg f = StratCert.valid w ∧ IsStratifiedUnderConfig cfg f (lookupWitness w)) ∨
    (∃ cyc, checkStratCertified cfg f = StratCert.invalid cyc ∧ ¬ ∃ ctx, IsStratifiedUnderConfig cfg f ctx) :=
  certified_stratification_total cfg f

/-- Frozen contract: Closed-constant occurrence desugaring (`V`, `Empty`) is conservative over pure 1937 Quine NF. -/
theorem closedConstants_conservative_contract
    (f : Formula) (hf : NfValidate.ClosedConstantConservativity.IsRawFormula f) :
    (∃ σ, IsStratifiedUnderConfig EvalConfig.default f σ) ↔
    (∃ σ', IsStratified (NfValidate.ClosedConstantConservativity.expandClosedConstsExplicit f) σ') :=
  NfValidate.ClosedConstantConservativity.closedConstants_conservative f hf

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
