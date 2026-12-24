import UntypedComb.Core

namespace UntypedComb

/-!
# Verified Lattice Fixpoint Verification for Strongly Cantorian (SC) Domains

Implements total, structurally terminating Knaster-Tarski least fixpoint
calculations (`lfp_calc`) over finite lattices with decidable partial-order,
bottom, closure, and monotonicity checkers, plus zero-Mathlib,
`Classical.choice`-free soundness theorems (`lfp_calc_is_fixpoint`,
`lfp_calc_le_prefixpoint`, `verifySCStability_sound`).
-/

/-- Finite lattice representation for combinatorial bounds within an SC domain. -/
structure SCLattice where
  domain : List Int
  le : Int → Int → Bool
  bottom : Int

/-- Checks reflexivity of `L.le` on `L.domain`. -/
def isReflexive (L : SCLattice) : Bool :=
  L.domain.all (fun x => L.le x x)

/-- Checks antisymmetry of `L.le` on `L.domain`. -/
def isAntisymmetric (L : SCLattice) : Bool :=
  L.domain.all (fun x =>
    L.domain.all (fun y =>
      if L.le x y && L.le y x then x == y else true))

/-- Checks transitivity of `L.le` on `L.domain`. -/
def isTransitive (L : SCLattice) : Bool :=
  L.domain.all (fun x =>
    L.domain.all (fun y =>
      L.domain.all (fun z =>
        if L.le x y && L.le y z then L.le x z else true)))

/-- Checks that `L.bottom` belongs to `L.domain` and lies below every domain element. -/
def isBottom (L : SCLattice) : Bool :=
  L.domain.contains L.bottom && L.domain.all (fun x => L.le L.bottom x)

/-- Checks all finite partial-order and bottom-element laws on `L`. -/
def isValidSCLattice (L : SCLattice) : Bool :=
  isReflexive L && isAntisymmetric L && isTransitive L && isBottom L

/-- Checks that `F` maps `L.domain` back into `L.domain`. -/
def isClosedOnDomain (L : SCLattice) (F : Int → Int) : Bool :=
  L.domain.all (fun x => L.domain.contains (F x))

/-- Verifies that `F` is monotone within the finite SC lattice. -/
def isMonotone (L : SCLattice) (F : Int → Int) : Bool :=
  L.domain.all (fun x =>
    L.domain.all (fun y =>
      if L.le x y then L.le (F x) (F y) else true))

/--
Total, structurally terminating least-fixpoint iteration in a finite SC domain.
Terminates on `kLimit : Nat` without `partial`.
-/
def lfp_calc (L : SCLattice) (F : Int → Int) (current : Int) : Nat → Option Int
  | 0 => none
  | k + 1 =>
    let next := F current
    if next == current then
      some current
    else if L.le current next then
      lfp_calc L F next k
    else
      none

/--
Verifies finite lattice laws, domain closure, and monotonicity before computing
the Knaster-Tarski least fixpoint of `F` starting from `L.bottom`.
-/
def verifySCStability (L : SCLattice) (F : Int → Int) : Option Int :=
  if !isValidSCLattice L || !isClosedOnDomain L F || !isMonotone L F then
    none
  else
    lfp_calc L F L.bottom (L.domain.length + 1)

--------------------------------------------------------------------------------
-- FORMAL SOUNDNESS & LEAST-FIXPOINT THEOREMS (ZERO MATHLIB, CONSTRUCTIVE)
--------------------------------------------------------------------------------

/-- Any value returned by `lfp_calc` is an exact fixpoint of `F`. -/
theorem lfp_calc_is_fixpoint (L : SCLattice) (F : Int → Int) (k : Nat) :
    ∀ (current fp : Int), lfp_calc L F current k = some fp → F fp = fp := by
  induction k with
  | zero =>
      intro current fp h
      simp [lfp_calc] at h
  | succ k' ih =>
      intro current fp h
      unfold lfp_calc at h
      dsimp only at h
      split at h
      · next heq =>
          injection h with hfp
          subst hfp
          exact eq_of_beq heq
      · next _ =>
          split at h
          · exact ih (F current) fp h
          · contradiction

/--
If `F` is monotone and closed on `L.domain`, `L.le` is transitive on `L.domain`,
`p ∈ L.domain` is any pre-fixpoint (`L.le (F p) p = true`), and `L.le current p = true`,
then any fixpoint returned by `lfp_calc` satisfies `L.le fp p = true`.
-/
theorem lfp_calc_le_prefixpoint (L : SCLattice) (F : Int → Int) (p : Int)
    (hp_dom : p ∈ L.domain)
    (hp_pre : L.le (F p) p = true)
    (h_trans : ∀ x ∈ L.domain, ∀ y ∈ L.domain, ∀ z ∈ L.domain,
      L.le x y = true → L.le y z = true → L.le x z = true)
    (h_closed : ∀ x ∈ L.domain, F x ∈ L.domain)
    (h_mono : ∀ x ∈ L.domain, ∀ y ∈ L.domain, L.le x y = true → L.le (F x) (F y) = true)
    (k : Nat) :
    ∀ (current fp : Int),
      current ∈ L.domain →
      L.le current p = true →
      lfp_calc L F current k = some fp →
      L.le fp p = true := by
  induction k with
  | zero =>
      intro current fp _ _ h
      simp [lfp_calc] at h
  | succ k' ih =>
      intro current fp hcur_dom hcur_le h
      unfold lfp_calc at h
      dsimp only at h
      split at h
      · next _ =>
          injection h with hfp
          subst hfp
          exact hcur_le
      · next _ =>
          split at h
          · have hnext_dom : F current ∈ L.domain := h_closed current hcur_dom
            have hFp_dom : F p ∈ L.domain := h_closed p hp_dom
            have h_le_Fp : L.le (F current) (F p) = true := h_mono current hcur_dom p hp_dom hcur_le
            have hnext_le : L.le (F current) p = true :=
              h_trans (F current) hnext_dom (F p) hFp_dom p hp_dom h_le_Fp hp_pre
            exact ih (F current) fp hnext_dom hnext_le h
          · contradiction

/--
Master Knaster-Tarski soundness theorem for `verifySCStability`:
Whenever `verifySCStability L F = some fp`, `fp` is a genuine **least** fixpoint
of `F` in `L.domain` (`F fp = fp` and `L.le fp p = true` for every pre-fixpoint `p ∈ L.domain`).
-/
theorem verifySCStability_sound (L : SCLattice) (F : Int → Int) (fp : Int)
    (h : verifySCStability L F = some fp) :
    F fp = fp ∧ ∀ p ∈ L.domain, L.le (F p) p = true → L.le fp p = true := by
  unfold verifySCStability at h
  cases hval : isValidSCLattice L with
  | false => simp [hval] at h
  | true =>
      cases hcl : isClosedOnDomain L F with
      | false => simp [hval, hcl] at h
      | true =>
          cases hmo : isMonotone L F with
          | false => simp [hval, hcl, hmo] at h
          | true =>
              simp [hval, hcl, hmo] at h
              refine ⟨lfp_calc_is_fixpoint L F (L.domain.length + 1) L.bottom fp h, ?_⟩
              intro p hp_dom hp_pre
              unfold isValidSCLattice at hval
              simp only [Bool.and_eq_true] at hval
              rcases hval with ⟨⟨⟨_, _⟩, htrans_b⟩, hbot_b⟩
              unfold isBottom at hbot_b
              simp only [Bool.and_eq_true] at hbot_b
              have hbot_dom : L.bottom ∈ L.domain := List.contains_iff_mem.mp hbot_b.1
              have hbot_le : L.le L.bottom p = true := List.all_eq_true.mp hbot_b.2 p hp_dom
              have h_trans : ∀ x ∈ L.domain, ∀ y ∈ L.domain, ∀ z ∈ L.domain,
                  L.le x y = true → L.le y z = true → L.le x z = true := by
                intro x hx y hy z hz hxy hyz
                have h1 := List.all_eq_true.mp htrans_b x hx
                have h2 := List.all_eq_true.mp h1 y hy
                have h3 := List.all_eq_true.mp h2 z hz
                simpa [hxy, hyz] using h3
              have h_closed : ∀ x ∈ L.domain, F x ∈ L.domain := by
                intro x hx
                exact List.contains_iff_mem.mp (List.all_eq_true.mp hcl x hx)
              have h_mono : ∀ x ∈ L.domain, ∀ y ∈ L.domain,
                  L.le x y = true → L.le (F x) (F y) = true := by
                intro x hx y hy hxy
                have h1 := List.all_eq_true.mp hmo x hx
                have h2 := List.all_eq_true.mp h1 y hy
                simpa [hxy] using h2
              exact lfp_calc_le_prefixpoint L F p hp_dom hp_pre h_trans h_closed h_mono
                (L.domain.length + 1) L.bottom fp hbot_dom hbot_le h

end UntypedComb
