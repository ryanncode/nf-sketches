import UntypedComb.Core

namespace UntypedComb

/--
Checks if a given term belongs to a Strongly Cantorian (SC) boundary.
Restricted to Σ_1^b (PTIME computable) sub-graphs, these SC retractions
are invariant under the T-functor and represent islands of classicality.
-/
def isStronglyCantorian (term : Comb) : Bool :=
  match term with
  | Comb.terminal "SC_CUT" => true
  | Comb.app (Comb.terminal "SC_CUT") _ => true
  | _ => false

private def applyTShiftN : Nat → Comb → Comb
  | 0, term => term
  | n + 1, term => applyTShiftN n (Comb.t_inject term)

/--
Total compile-time T-functor injection with explicit downward type-shift checking.
- SC-bounded terms are returned unchanged (`T`-invariant rigid cuts).
- When `actualDepth ≤ expectedDepth`, injects exactly `(expectedDepth - actualDepth)`
  applications of `Comb.t_inject`.
- When `actualDepth > expectedDepth`, explicitly returns `Except.error` signaling a
  downward type-shift stratification violation instead of silently dropping the shift.
-/
def injectTWeakingChecked (term : Comb) (expectedDepth actualDepth : Int) : Except String Comb :=
  if isStronglyCantorian term then
    Except.ok term
  else if actualDepth ≤ expectedDepth then
    let delta : Nat := (expectedDepth - actualDepth).toNat
    Except.ok (applyTShiftN delta term)
  else
    Except.error s!"Downward type-shift violation: actualDepth ({actualDepth}) > expectedDepth ({expectedDepth})"

/--
Total wrapper returning the T-shifted combinator on valid upward shifts, or an explicit
collision terminal on downward shifts (preserving compatibility with non-Except callers).
-/
def injectTWeaking (term : Comb) (expectedDepth actualDepth : Int) : Comb :=
  match injectTWeakingChecked term expectedDepth actualDepth with
  | Except.ok c => c
  | Except.error msg => Comb.terminal s!"TYPE_SHIFT_COLLISION: {msg}"

/--
Total structural traversal inserting T-operators wherever application levels diverge,
reporting downward shifts or unresolvable misalignments via `Except String Comb`.
-/
def algorithmicTWeakingChecked (term : Comb) (distanceMap : Comb → Option Int) : Except String Comb :=
  if isStronglyCantorian term then
    Except.ok term
  else
    match term with
    | Comb.app f x => do
        let f' ← algorithmicTWeakingChecked f distanceMap
        let x' ← algorithmicTWeakingChecked x distanceMap
        match distanceMap f', distanceMap x' with
        | some wf, some wx =>
            if wf > wx then
              let xShifted ← injectTWeakingChecked x' wf wx
              Except.ok (Comb.app f' xShifted)
            else if wx > wf then
              let fShifted ← injectTWeakingChecked f' wx wf
              Except.ok (Comb.app fShifted x')
            else
              Except.ok (Comb.app f' x')
        | _, _ => Except.ok (Comb.app f' x')
    | Comb.t_inject x => do
        let x' ← algorithmicTWeakingChecked x distanceMap
        Except.ok (Comb.t_inject x')
    | Comb.lazy_thunk k x => do
        let x' ← algorithmicTWeakingChecked x distanceMap
        Except.ok (Comb.lazy_thunk k x')
    | _ => Except.ok term

/-- Total structural T-weaking pass matching `algorithmicTWeakingChecked`. -/
def algorithmicTWeaking (term : Comb) (distanceMap : Comb → Option Int) : Comb :=
  match algorithmicTWeakingChecked term distanceMap with
  | Except.ok c => c
  | Except.error msg => Comb.terminal s!"TYPE_SHIFT_COLLISION: {msg}"

/-- Strongly Cantorian boundaries are formally invariant under `algorithmicTWeakingChecked`. -/
theorem algorithmicTWeakingChecked_sc_invariant (term : Comb) (distanceMap : Comb → Option Int)
    (hsc : isStronglyCantorian term = true) :
    algorithmicTWeakingChecked term distanceMap = Except.ok term := by
  unfold algorithmicTWeakingChecked
  simp [hsc]

/--
A structure representing the diagnostic state of an evaluation, tracking
how integer type levels drift during reductions.
-/
structure TopologicalState where
  boundVars : List (String × Int)
  currentWeight : Int

/-- Maps extensionality collisions (negative weight cycles). -/
inductive EvaluationResult
  | Normalized : Comb → EvaluationResult
  | ExtensionalityCollision : List (String × Int) → EvaluationResult
  deriving Repr

end UntypedComb
