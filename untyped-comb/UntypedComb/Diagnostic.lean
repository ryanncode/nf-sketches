import UntypedComb.Core
import UntypedComb.Topological
import UntypedComb.Translation
import NfValidate

namespace UntypedComb

/--
Static fallback level tracker for raw combinator terms without a formula witness.
For verified formula-level diagnostics, use `diagnoseFormulaWithWitness` backed by
`NfValidate.checkStratCertified`.
-/
def distanceMap : Comb → Option Int
  | Comb.I => some 0
  | Comb.K => some 1
  | Comb.S => some 2
  | Comb.U => some 0
  | Comb.var _ => some 0
  | Comb.t_inject x =>
      match distanceMap x with
      | some w => some (w + 1)
      | none => none
  | Comb.lazy_thunk _ x => distanceMap x
  | Comb.terminal _ => some 0
  | Comb.app f x =>
      match distanceMap f, distanceMap x with
      | some wf, some wx => if wf == wx then some wf else none
      | _, _ => none

/-- Raw combinator level alignment check. -/
def reduceCutCombinator (term : Comb) : EvaluationResult :=
  match distanceMap term with
  | none => EvaluationResult.ExtensionalityCollision [("Misaligned_Levels", -1)]
  | some _ => EvaluationResult.Normalized term

/--
Live `NfValidate`-backed combinator diagnostic: certifies weak stratification of `f`
under `cfg`, returning either the witness-guided T-weaked combinator (`Normalized`) or
the exact certified negative-cycle vertices (`ExtensionalityCollision`).
-/
def diagnoseFormulaWithWitness (cfg : EvalConfig) (f : Formula) (scope : Nat := 0) :
    EvaluationResult :=
  match checkStratCertified cfg f with
  | StratCert.valid w =>
      EvaluationResult.Normalized (compileAndTWeaken f w scope)
  | StratCert.invalid cyc =>
      let trace := cyc.map (fun e => (scopedVarToString e.src, e.weight))
      EvaluationResult.ExtensionalityCollision trace

end UntypedComb
