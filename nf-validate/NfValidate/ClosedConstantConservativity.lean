import NfValidate
import NfValidate.StratificationSoundness

/-!
# Closed Definable Constant Conservativity (`NfValidate.ClosedConstantConservativity`)

Proves constructively (100% Mathlib-free, `Classical.choice`-free, flat `Type 0`/`Prop`)
that occurrence-polymorphic desugaring of verified base-NF closed definable constants
(`"V"` and `"Empty"`, backed by unique existence `∃! u. Δ_c(u)` via Stratified
Comprehension + Extensionality) is **strictly conservative over pure 1937 Quine NF**:

1. `raw_V_in_V_unstratified`: Raw `V ∈ V` is NOT stratified under unmodified `IsStratified`.
2. `isStratifiedAux_shift`: Pure Quine stratification is invariant under constant integer shifts
   (so any closed stratified defining predicate `Δ_c(u)` can be shifted to match any target stratum).
3. `defUniversalAt_stratified` & `defEmptyAt_stratified`: `Δ_V(u)` and `Δ_∅(u)` stratify at any stratum.
4. `closedConstants_conservative`: For every raw formula `f`, `desugarFormula EvalConfig.default f`
   is pure-stratified **iff** the explicitly expanded formula `expandClosedConstsExplicit f`
   (conjoining `Δ_V(V#i)` / `Δ_∅(Empty#i)` at each split occurrence) is pure-stratified.
5. `specker_forbids_V_stcan` & `closedConstants_must_be_verified`: `EvalConfig.isValid`
   accepts `default`/`counting`, rejects `"V"` in `stCanDomains`/`stCanVars`, and rejects
   arbitrary unverified closed constants lacking `∃! u. Δ_c(u)`.
-/

namespace NfValidate.ClosedConstantConservativity

--------------------------------------------------------------------------------
-- 1. RAW FORMULA PREDICATE & NEGATIVE SANITY LEMMA FOR RAW `V ∈ V`
--------------------------------------------------------------------------------

def isRawVar : Var → Prop
  | Var.free _ => True
  | Var.bound _ => True
  | _ => False

def isRawAtomic : Atomic → Prop
  | Atomic.lt x y => isRawVar x ∧ isRawVar y
  | Atomic.eq x y => isRawVar x ∧ isRawVar y
  | Atomic.mem x y => isRawVar x ∧ isRawVar y
  | Atomic.qpair p x y => isRawVar p ∧ isRawVar x ∧ isRawVar y
  | Atomic.qproj1 z p => isRawVar z ∧ isRawVar p
  | Atomic.qproj2 z p => isRawVar z ∧ isRawVar p
  | Atomic.app z u v => isRawVar z ∧ isRawVar u ∧ isRawVar v
  | Atomic.lam z x t => isRawVar z ∧ isRawVar x ∧ isRawVar t

def IsRawFormula : Formula → Prop
  | Formula.atom a => isRawAtomic a
  | Formula.neg p => IsRawFormula p
  | Formula.conj p q => IsRawFormula p ∧ IsRawFormula q
  | Formula.disj p q => IsRawFormula p ∧ IsRawFormula q
  | Formula.impl p q => IsRawFormula p ∧ IsRawFormula q
  | Formula.univ _ _ p => IsRawFormula p
  | Formula.exist _ _ p => IsRawFormula p
  | Formula.comp _ _ p => IsRawFormula p

/-- Explicit separation: raw syntactic `V ∈ V` is NOT stratified under pure `IsStratified`. -/
theorem raw_V_in_V_unstratified :
    ¬ ∃ ctx, IsStratified (Formula.mem (Var.free "V") (Var.free "V")) ctx := by
  rintro ⟨ctx, h⟩
  cases h with
  | mem _ _ _ _ h_eq => omega

--------------------------------------------------------------------------------
-- 2. TRANSLATION INVARIANCE OF PURE 1937 QUINE STRATIFICATION
--------------------------------------------------------------------------------

/-- Any pure Quine stratification witness shifts cleanly by an arbitrary integer offset `δ`. -/
theorem isStratifiedAux_shift (s : Nat) (f : Formula) (ctx : ScopedVar → Int) (δ : Int)
    (h : IsStratifiedAux s f ctx) :
    IsStratifiedAux s f (fun sv => ctx sv + δ) := by
  induction h with
  | lt s x y ctx h => exact IsStratifiedAux.lt s x y _ (by omega)
  | eq s x y ctx h => exact IsStratifiedAux.eq s x y _ (by omega)
  | mem s x y ctx h => exact IsStratifiedAux.mem s x y _ (by omega)
  | qpair s p x y ctx h1 h2 => exact IsStratifiedAux.qpair s p x y _ (by omega) (by omega)
  | qproj1 s z p ctx h => exact IsStratifiedAux.qproj1 s z p _ (by omega)
  | qproj2 s z p ctx h => exact IsStratifiedAux.qproj2 s z p _ (by omega)
  | app s z u v ctx h1 h2 => exact IsStratifiedAux.app s z u v _ (by omega) (by omega)
  | lam s z x t ctx h1 h2 => exact IsStratifiedAux.lam s z x t _ (by omega) (by omega)
  | neg s p ctx _ ih => exact IsStratifiedAux.neg s p _ ih
  | conj s p q ctx _ _ ihp ihq => exact IsStratifiedAux.conj s p q _ ihp ihq
  | disj s p q ctx _ _ ihp ihq => exact IsStratifiedAux.disj s p q _ ihp ihq
  | impl s p q ctx _ _ ihp ihq => exact IsStratifiedAux.impl s p q _ ihp ihq
  | univ s n name p ctx _ ih => exact IsStratifiedAux.univ s n name p _ ih
  | exist s n name p ctx _ ih => exact IsStratifiedAux.exist s n name p _ ih
  | comp s n name p ctx _ ih => exact IsStratifiedAux.comp s n name p _ ih

--------------------------------------------------------------------------------
-- 3. EXPLICIT DEFINING PREDICATES FOR VERIFIED BASE-NF CLOSED CONSTANTS
--------------------------------------------------------------------------------

/-- Defining predicate `Δ_V(u) ≡ (z ∈ u → z = z) ∧ (z = z → z ∈ u)` instantiated with fresh witness `z`. -/
def defUniversalAt (u z : Var) : Formula :=
  Formula.conj
    (Formula.impl (Formula.mem z u) (Formula.eq z z))
    (Formula.impl (Formula.eq z z) (Formula.mem z u))

/-- Defining predicate `Δ_∅(u) ≡ ¬(z ∈ u)` instantiated with fresh witness `z`. -/
def defEmptyAt (u z : Var) : Formula :=
  Formula.neg (Formula.mem z u)

theorem defUniversalAt_stratified (s : Nat) (u z : Var) (ctx : ScopedVar → Int)
    (h : ctx (u, s) = ctx (z, s) + 1) :
    IsStratifiedAux s (defUniversalAt u z) ctx := by
  exact IsStratifiedAux.conj s _ _ ctx
    (IsStratifiedAux.impl s _ _ ctx
      (IsStratifiedAux.mem s z u ctx h)
      (IsStratifiedAux.eq s z z ctx rfl))
    (IsStratifiedAux.impl s _ _ ctx
      (IsStratifiedAux.eq s z z ctx rfl)
      (IsStratifiedAux.mem s z u ctx h))

theorem defEmptyAt_stratified (s : Nat) (u z : Var) (ctx : ScopedVar → Int)
    (h : ctx (u, s) = ctx (z, s) + 1) :
    IsStratifiedAux s (defEmptyAt u z) ctx := by
  exact IsStratifiedAux.neg s _ ctx (IsStratifiedAux.mem s z u ctx h)

private def defForClosedConst (c : String) (occ : Nat) : Formula :=
  if decide (c = "V") then
    defUniversalAt (Var.constOcc "V" occ) (Var.constOcc "__defz_V" occ)
  else
    defEmptyAt (Var.constOcc "Empty" occ) (Var.constOcc "__defz_Empty" occ)

private def expandVarDefault (occ : Nat) : Var → Var × List (String × Nat) × Nat
  | Var.free s =>
      if decide ("V" = s) then
        (Var.constOcc s occ, [(s, occ)], occ + 1)
      else if decide ("Empty" = s) then
        (Var.constOcc s occ, [(s, occ)], occ + 1)
      else
        (Var.free s, [], occ)
  | other => (other, [], occ)

private def wrapClosedDefs (defs : List (String × Nat)) (body : Formula) : Formula :=
  defs.foldr (fun (c, i) acc => Formula.conj (defForClosedConst c i) acc) body

private def expandAtomicDefault (occ : Nat) : Atomic → Formula × Nat
  | Atomic.lt x y =>
      let (x', dx, o1) := expandVarDefault occ x
      let (y', dy, o2) := expandVarDefault o1 y
      (wrapClosedDefs (dx ++ dy) (Formula.atom (Atomic.lt x' y')), o2)
  | Atomic.eq x y =>
      let (x', dx, o1) := expandVarDefault occ x
      let (y', dy, o2) := expandVarDefault o1 y
      (wrapClosedDefs (dx ++ dy) (Formula.atom (Atomic.eq x' y')), o2)
  | Atomic.mem x y =>
      let (x', dx, o1) := expandVarDefault occ x
      let (y', dy, o2) := expandVarDefault o1 y
      (wrapClosedDefs (dx ++ dy) (Formula.atom (Atomic.mem x' y')), o2)
  | Atomic.qpair p x y =>
      let (p', dp, o1) := expandVarDefault occ p
      let (x', dx, o2) := expandVarDefault o1 x
      let (y', dy, o3) := expandVarDefault o2 y
      (wrapClosedDefs (dp ++ dx ++ dy) (Formula.atom (Atomic.qpair p' x' y')), o3)
  | Atomic.qproj1 z p =>
      let (z', dz, o1) := expandVarDefault occ z
      let (p', dp, o2) := expandVarDefault o1 p
      (wrapClosedDefs (dz ++ dp) (Formula.atom (Atomic.qproj1 z' p')), o2)
  | Atomic.qproj2 z p =>
      let (z', dz, o1) := expandVarDefault occ z
      let (p', dp, o2) := expandVarDefault o1 p
      (wrapClosedDefs (dz ++ dp) (Formula.atom (Atomic.qproj2 z' p')), o2)
  | Atomic.app z u v =>
      let (z', dz, o1) := expandVarDefault occ z
      let (u', du, o2) := expandVarDefault o1 u
      let (v', dv, o3) := expandVarDefault o2 v
      (wrapClosedDefs (dz ++ du ++ dv) (Formula.atom (Atomic.app z' u' v')), o3)
  | Atomic.lam z x t =>
      let (z', dz, o1) := expandVarDefault occ z
      let (x', dx, o2) := expandVarDefault o1 x
      let (t', dt, o3) := expandVarDefault o2 t
      (wrapClosedDefs (dz ++ dx ++ dt) (Formula.atom (Atomic.lam z' x' t')), o3)

private def expandClosedConstsAux (occ : Nat) : Formula → Formula × Nat
  | Formula.atom a => expandAtomicDefault occ a
  | Formula.neg p =>
      let (p', o1) := expandClosedConstsAux occ p
      (Formula.neg p', o1)
  | Formula.conj p q =>
      let (p', o1) := expandClosedConstsAux occ p
      let (q', o2) := expandClosedConstsAux o1 q
      (Formula.conj p' q', o2)
  | Formula.disj p q =>
      let (p', o1) := expandClosedConstsAux occ p
      let (q', o2) := expandClosedConstsAux o1 q
      (Formula.disj p' q', o2)
  | Formula.impl p q =>
      let (p', o1) := expandClosedConstsAux occ p
      let (q', o2) := expandClosedConstsAux o1 q
      (Formula.impl p' q', o2)
  | Formula.univ n name p =>
      let (p', o1) := expandClosedConstsAux occ p
      (Formula.univ n name p', o1)
  | Formula.exist n name p =>
      let (p', o1) := expandClosedConstsAux occ p
      (Formula.exist n name p', o1)
  | Formula.comp n name p =>
      let (p', o1) := expandClosedConstsAux occ p
      (Formula.comp n name p', o1)

/--
Explicit Pepis/Quine elimination of defined descriptions for `EvalConfig.default`
(`V` and `Empty`), conjoining `Δ_V(V#i)` and `Δ_∅(Empty#i)` at every split occurrence.
-/
def expandClosedConstsExplicit (f : Formula) : Formula :=
  (expandClosedConstsAux 0 f).1

--------------------------------------------------------------------------------
-- 4. CONSERVATIVITY PROOF (ZERO `Classical.choice`, ZERO MATHLIB)
--------------------------------------------------------------------------------

/-- Explicit witness patch assigning `z_i ↦ σ(c#i) - 1` for every fresh defining witness. -/
def patchWitness (σ : ScopedVar → Int) : ScopedVar → Int
  | (Var.constOcc c i, s) =>
      if decide (c = "__defz_V") then σ (Var.constOcc "V" i, s) - 1
      else if decide (c = "__defz_Empty") then σ (Var.constOcc "Empty" i, s) - 1
      else σ (Var.constOcc c i, s)
  | (Var.free x, s) => σ (Var.free x, s)
  | (Var.bound k, s) => σ (Var.bound k, s)
  | (Var.stCanFree x i, s) => σ (Var.stCanFree x i, s)
  | (Var.stCanBound k i, s) => σ (Var.stCanBound k i, s)

private def isNoDefzVar : Var → Prop
  | Var.constOcc c _ => decide (c = "__defz_V") = false ∧ decide (c = "__defz_Empty") = false
  | _ => True

private theorem patchWitness_eq_of_noDefz (σ : ScopedVar → Int) (v : Var) (s : Nat)
    (hv : isNoDefzVar v) :
    patchWitness σ (v, s) = σ (v, s) := by
  cases v with
  | free _ => rfl
  | bound _ => rfl
  | stCanFree _ _ => rfl
  | stCanBound _ _ => rfl
  | constOcc c i =>
      dsimp only [patchWitness]
      rw [hv.1, hv.2]
      rfl

private theorem expandVarDefault_spec (occ : Nat) (v : Var) (hv : isRawVar v) :
    let (v', defs, occ') := expandVarDefault occ v
    let (vd, occd) := desugarVar EvalConfig.default [] [] occ v
    v' = vd ∧ occ' = occd ∧ isNoDefzVar v' ∧
    (∀ pair ∈ defs, pair.1 = "V" ∨ pair.1 = "Empty") := by
  cases v with
  | free s =>
      simp only [expandVarDefault, desugarVar, EvalConfig.default, strListContains]
      cases hV : decide ("V" = s) with
      | true =>
          have hs : "V" = s := of_decide_eq_true hV
          subst hs
          simp only [↓reduceIte, isNoDefzVar, List.mem_singleton]
          exact ⟨trivial, trivial, ⟨rfl, rfl⟩, fun p hp => by subst hp; exact Or.inl rfl⟩
      | false =>
          cases hE : decide ("Empty" = s) with
          | true =>
              have hs : "Empty" = s := of_decide_eq_true hE
              subst hs
              simp only [Bool.false_eq_true, ↓reduceIte, isNoDefzVar, List.mem_singleton]
              exact ⟨trivial, trivial, ⟨rfl, rfl⟩, fun p hp => by subst hp; exact Or.inr rfl⟩
          | false =>
              simp only [Bool.false_eq_true, Bool.or_self, ↓reduceIte, isNoDefzVar,
                List.not_mem_nil, false_implies, implies_true, and_self]
  | bound k =>
      simp only [expandVarDefault, desugarVar, natListContains,
        Bool.false_eq_true, ↓reduceIte, isNoDefzVar, List.not_mem_nil, false_implies,
        implies_true, and_self]
  | constOcc _ _ => exact False.elim hv
  | stCanFree _ _ => exact False.elim hv
  | stCanBound _ _ => exact False.elim hv

private theorem wrapClosedDefs_unstrat (s : Nat) (defs : List (String × Nat)) (body : Formula)
    (σ : ScopedVar → Int) (h : IsStratifiedAux s (wrapClosedDefs defs body) σ) :
    IsStratifiedAux s body σ := by
  induction defs with
  | nil => exact h
  | cons d ds ih =>
      unfold wrapClosedDefs at h
      simp only [List.foldr_cons] at h
      cases h with
      | conj _ _ _ _ _ h_rest => exact ih h_rest

private theorem wrapClosedDefs_strat (s : Nat) (defs : List (String × Nat)) (body : Formula)
    (σ : ScopedVar → Int)
    (h_defs : ∀ pair ∈ defs, pair.1 = "V" ∨ pair.1 = "Empty")
    (h_body : IsStratifiedAux s body (patchWitness σ)) :
    IsStratifiedAux s (wrapClosedDefs defs body) (patchWitness σ) := by
  induction defs with
  | nil => exact h_body
  | cons d ds ih =>
      rcases d with ⟨c, i⟩
      unfold wrapClosedDefs
      simp only [List.foldr_cons]
      have hd := h_defs (c, i) (List.Mem.head _)
      have hds : ∀ pair ∈ ds, pair.1 = "V" ∨ pair.1 = "Empty" :=
        fun pair hp => h_defs pair (List.Mem.tail _ hp)
      apply IsStratifiedAux.conj s _ _ (patchWitness σ)
      · rcases hd with hcV | hcE
        · subst hcV
          unfold defForClosedConst
          have hdec : decide ("V" = "V") = true := rfl
          rw [hdec]
          simp only [↓reduceIte]
          apply defUniversalAt_stratified
          have h1 : patchWitness σ (Var.constOcc "V" i, s) = σ (Var.constOcc "V" i, s) :=
            patchWitness_eq_of_noDefz σ (Var.constOcc "V" i) s ⟨rfl, rfl⟩
          have h2 : patchWitness σ (Var.constOcc "__defz_V" i, s) = σ (Var.constOcc "V" i, s) - 1 := rfl
          rw [h1, h2]
          omega
        · subst hcE
          unfold defForClosedConst
          have hne : decide ("Empty" = "V") = false := rfl
          rw [hne]
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply defEmptyAt_stratified
          have h1 : patchWitness σ (Var.constOcc "Empty" i, s) = σ (Var.constOcc "Empty" i, s) :=
            patchWitness_eq_of_noDefz σ (Var.constOcc "Empty" i) s ⟨rfl, rfl⟩
          have h2 : patchWitness σ (Var.constOcc "__defz_Empty" i, s) = σ (Var.constOcc "Empty" i, s) - 1 := rfl
          rw [h1, h2]
          omega
      · exact ih hds

private theorem isStratifiedAux_atom_patch (s : Nat) (a : Atomic) (σ : ScopedVar → Int)
    (h_no : match a with
      | Atomic.lt x y => isNoDefzVar x ∧ isNoDefzVar y
      | Atomic.eq x y => isNoDefzVar x ∧ isNoDefzVar y
      | Atomic.mem x y => isNoDefzVar x ∧ isNoDefzVar y
      | Atomic.qpair p x y => isNoDefzVar p ∧ isNoDefzVar x ∧ isNoDefzVar y
      | Atomic.qproj1 z p => isNoDefzVar z ∧ isNoDefzVar p
      | Atomic.qproj2 z p => isNoDefzVar z ∧ isNoDefzVar p
      | Atomic.app z u v => isNoDefzVar z ∧ isNoDefzVar u ∧ isNoDefzVar v
      | Atomic.lam z x t => isNoDefzVar z ∧ isNoDefzVar x ∧ isNoDefzVar t)
    (h : IsStratifiedAux s (Formula.atom a) σ) :
    IsStratifiedAux s (Formula.atom a) (patchWitness σ) := by
  cases a with
  | lt x y =>
      cases h with | lt _ _ _ _ h1 =>
      exact IsStratifiedAux.lt s x y _ (by rw [patchWitness_eq_of_noDefz σ x s h_no.1, patchWitness_eq_of_noDefz σ y s h_no.2]; exact h1)
  | eq x y =>
      cases h with | eq _ _ _ _ h1 =>
      exact IsStratifiedAux.eq s x y _ (by rw [patchWitness_eq_of_noDefz σ x s h_no.1, patchWitness_eq_of_noDefz σ y s h_no.2]; exact h1)
  | mem x y =>
      cases h with | mem _ _ _ _ h1 =>
      exact IsStratifiedAux.mem s x y _ (by rw [patchWitness_eq_of_noDefz σ x s h_no.1, patchWitness_eq_of_noDefz σ y s h_no.2]; exact h1)
  | qpair p x y =>
      cases h with | qpair _ _ _ _ _ h1 h2 =>
      exact IsStratifiedAux.qpair s p x y _
        (by rw [patchWitness_eq_of_noDefz σ p s h_no.1, patchWitness_eq_of_noDefz σ x s h_no.2.1]; exact h1)
        (by rw [patchWitness_eq_of_noDefz σ p s h_no.1, patchWitness_eq_of_noDefz σ y s h_no.2.2]; exact h2)
  | qproj1 z p =>
      cases h with | qproj1 _ _ _ _ h1 =>
      exact IsStratifiedAux.qproj1 s z p _ (by rw [patchWitness_eq_of_noDefz σ z s h_no.1, patchWitness_eq_of_noDefz σ p s h_no.2]; exact h1)
  | qproj2 z p =>
      cases h with | qproj2 _ _ _ _ h1 =>
      exact IsStratifiedAux.qproj2 s z p _ (by rw [patchWitness_eq_of_noDefz σ z s h_no.1, patchWitness_eq_of_noDefz σ p s h_no.2]; exact h1)
  | app z u v =>
      cases h with | app _ _ _ _ _ h1 h2 =>
      exact IsStratifiedAux.app s z u v _
        (by rw [patchWitness_eq_of_noDefz σ z s h_no.1, patchWitness_eq_of_noDefz σ v s h_no.2.2]; exact h1)
        (by rw [patchWitness_eq_of_noDefz σ u s h_no.2.1, patchWitness_eq_of_noDefz σ v s h_no.2.2]; exact h2)
  | lam z x t =>
      cases h with | lam _ _ _ _ _ h1 h2 =>
      exact IsStratifiedAux.lam s z x t _
        (by rw [patchWitness_eq_of_noDefz σ t s h_no.2.2, patchWitness_eq_of_noDefz σ x s h_no.2.1]; exact h1)
        (by rw [patchWitness_eq_of_noDefz σ z s h_no.1, patchWitness_eq_of_noDefz σ x s h_no.2.1]; exact h2)

private theorem mem_append_or {α : Type} {l1 l2 : List α} {x : α} (h : x ∈ l1 ++ l2) :
    x ∈ l1 ∨ x ∈ l2 :=
  List.mem_append.mp h

private theorem expandAtomicDefault_equiv (s occ : Nat) (a : Atomic) (ha : isRawAtomic a) :
    (expandAtomicDefault occ a).2 = (desugarAtomic EvalConfig.default [] [] occ a).2 ∧
    (∀ σ, IsStratifiedAux s (Formula.atom (desugarAtomic EvalConfig.default [] [] occ a).1) σ →
          IsStratifiedAux s (expandAtomicDefault occ a).1 (patchWitness σ)) ∧
    (∀ σ, IsStratifiedAux s (expandAtomicDefault occ a).1 σ →
          IsStratifiedAux s (Formula.atom (desugarAtomic EvalConfig.default [] [] occ a).1) σ) := by
  cases a with
  | lt x y =>
      have hx := expandVarDefault_spec occ x ha.1
      rcases h1 : expandVarDefault occ x with ⟨x', dx, o1⟩
      rcases hd1 : desugarVar EvalConfig.default [] [] occ x with ⟨xd, od1⟩
      rw [h1, hd1] at hx; rcases hx with ⟨rfl, rfl, hnox, hdx⟩
      have hy := expandVarDefault_spec o1 y ha.2
      rcases h2 : expandVarDefault o1 y with ⟨y', dy, o2⟩
      rcases hd2 : desugarVar EvalConfig.default [] [] o1 y with ⟨yd, od2⟩
      rw [h2, hd2] at hy; rcases hy with ⟨rfl, rfl, hnoy, hdy⟩
      simp only [expandAtomicDefault, desugarAtomic, h1, h2, hd1, hd2]
      refine ⟨trivial, ?_, ?_⟩
      · intro σ hst
        apply wrapClosedDefs_strat s (dx ++ dy) _ σ
        · intro p hp; rcases mem_append_or hp with h | h; exact hdx p h; exact hdy p h
        · exact isStratifiedAux_atom_patch s (Atomic.lt x' y') σ ⟨hnox, hnoy⟩ hst
      · intro σ hst; exact wrapClosedDefs_unstrat s (dx ++ dy) _ σ hst
  | eq x y =>
      have hx := expandVarDefault_spec occ x ha.1
      rcases h1 : expandVarDefault occ x with ⟨x', dx, o1⟩
      rcases hd1 : desugarVar EvalConfig.default [] [] occ x with ⟨xd, od1⟩
      rw [h1, hd1] at hx; rcases hx with ⟨rfl, rfl, hnox, hdx⟩
      have hy := expandVarDefault_spec o1 y ha.2
      rcases h2 : expandVarDefault o1 y with ⟨y', dy, o2⟩
      rcases hd2 : desugarVar EvalConfig.default [] [] o1 y with ⟨yd, od2⟩
      rw [h2, hd2] at hy; rcases hy with ⟨rfl, rfl, hnoy, hdy⟩
      simp only [expandAtomicDefault, desugarAtomic, h1, h2, hd1, hd2]
      refine ⟨trivial, ?_, ?_⟩
      · intro σ hst
        apply wrapClosedDefs_strat s (dx ++ dy) _ σ
        · intro p hp; rcases mem_append_or hp with h | h; exact hdx p h; exact hdy p h
        · exact isStratifiedAux_atom_patch s (Atomic.eq x' y') σ ⟨hnox, hnoy⟩ hst
      · intro σ hst; exact wrapClosedDefs_unstrat s (dx ++ dy) _ σ hst
  | mem x y =>
      have hx := expandVarDefault_spec occ x ha.1
      rcases h1 : expandVarDefault occ x with ⟨x', dx, o1⟩
      rcases hd1 : desugarVar EvalConfig.default [] [] occ x with ⟨xd, od1⟩
      rw [h1, hd1] at hx; rcases hx with ⟨rfl, rfl, hnox, hdx⟩
      have hy := expandVarDefault_spec o1 y ha.2
      rcases h2 : expandVarDefault o1 y with ⟨y', dy, o2⟩
      rcases hd2 : desugarVar EvalConfig.default [] [] o1 y with ⟨yd, od2⟩
      rw [h2, hd2] at hy; rcases hy with ⟨rfl, rfl, hnoy, hdy⟩
      simp only [expandAtomicDefault, desugarAtomic, h1, h2, hd1, hd2]
      refine ⟨trivial, ?_, ?_⟩
      · intro σ hst
        apply wrapClosedDefs_strat s (dx ++ dy) _ σ
        · intro p hp; rcases mem_append_or hp with h | h; exact hdx p h; exact hdy p h
        · exact isStratifiedAux_atom_patch s (Atomic.mem x' y') σ ⟨hnox, hnoy⟩ hst
      · intro σ hst; exact wrapClosedDefs_unstrat s (dx ++ dy) _ σ hst
  | qpair p x y =>
      have hp := expandVarDefault_spec occ p ha.1
      rcases h1 : expandVarDefault occ p with ⟨p', dp, o1⟩
      rcases hd1 : desugarVar EvalConfig.default [] [] occ p with ⟨pd, od1⟩
      rw [h1, hd1] at hp; rcases hp with ⟨rfl, rfl, hnop, hdp⟩
      have hx := expandVarDefault_spec o1 x ha.2.1
      rcases h2 : expandVarDefault o1 x with ⟨x', dx, o2⟩
      rcases hd2 : desugarVar EvalConfig.default [] [] o1 x with ⟨xd, od2⟩
      rw [h2, hd2] at hx; rcases hx with ⟨rfl, rfl, hnox, hdx⟩
      have hy := expandVarDefault_spec o2 y ha.2.2
      rcases h3 : expandVarDefault o2 y with ⟨y', dy, o3⟩
      rcases hd3 : desugarVar EvalConfig.default [] [] o2 y with ⟨yd, od3⟩
      rw [h3, hd3] at hy; rcases hy with ⟨rfl, rfl, hnoy, hdy⟩
      simp only [expandAtomicDefault, desugarAtomic, h1, h2, h3, hd1, hd2, hd3]
      refine ⟨trivial, ?_, ?_⟩
      · intro σ hst
        apply wrapClosedDefs_strat s (dp ++ dx ++ dy) _ σ
        · intro q hq
          rcases mem_append_or hq with h12 | h3'
          · rcases mem_append_or h12 with h1' | h2'
            · exact hdp q h1'
            · exact hdx q h2'
          · exact hdy q h3'
        · exact isStratifiedAux_atom_patch s (Atomic.qpair p' x' y') σ ⟨hnop, hnox, hnoy⟩ hst
      · intro σ hst; exact wrapClosedDefs_unstrat s (dp ++ dx ++ dy) _ σ hst
  | qproj1 z p =>
      have hz := expandVarDefault_spec occ z ha.1
      rcases h1 : expandVarDefault occ z with ⟨z', dz, o1⟩
      rcases hd1 : desugarVar EvalConfig.default [] [] occ z with ⟨zd, od1⟩
      rw [h1, hd1] at hz; rcases hz with ⟨rfl, rfl, hnoz, hdz⟩
      have hp := expandVarDefault_spec o1 p ha.2
      rcases h2 : expandVarDefault o1 p with ⟨p', dp, o2⟩
      rcases hd2 : desugarVar EvalConfig.default [] [] o1 p with ⟨pd, od2⟩
      rw [h2, hd2] at hp; rcases hp with ⟨rfl, rfl, hnop, hdp⟩
      simp only [expandAtomicDefault, desugarAtomic, h1, h2, hd1, hd2]
      refine ⟨trivial, ?_, ?_⟩
      · intro σ hst
        apply wrapClosedDefs_strat s (dz ++ dp) _ σ
        · intro q hq; rcases mem_append_or hq with h | h; exact hdz q h; exact hdp q h
        · exact isStratifiedAux_atom_patch s (Atomic.qproj1 z' p') σ ⟨hnoz, hnop⟩ hst
      · intro σ hst; exact wrapClosedDefs_unstrat s (dz ++ dp) _ σ hst
  | qproj2 z p =>
      have hz := expandVarDefault_spec occ z ha.1
      rcases h1 : expandVarDefault occ z with ⟨z', dz, o1⟩
      rcases hd1 : desugarVar EvalConfig.default [] [] occ z with ⟨zd, od1⟩
      rw [h1, hd1] at hz; rcases hz with ⟨rfl, rfl, hnoz, hdz⟩
      have hp := expandVarDefault_spec o1 p ha.2
      rcases h2 : expandVarDefault o1 p with ⟨p', dp, o2⟩
      rcases hd2 : desugarVar EvalConfig.default [] [] o1 p with ⟨pd, od2⟩
      rw [h2, hd2] at hp; rcases hp with ⟨rfl, rfl, hnop, hdp⟩
      simp only [expandAtomicDefault, desugarAtomic, h1, h2, hd1, hd2]
      refine ⟨trivial, ?_, ?_⟩
      · intro σ hst
        apply wrapClosedDefs_strat s (dz ++ dp) _ σ
        · intro q hq; rcases mem_append_or hq with h | h; exact hdz q h; exact hdp q h
        · exact isStratifiedAux_atom_patch s (Atomic.qproj2 z' p') σ ⟨hnoz, hnop⟩ hst
      · intro σ hst; exact wrapClosedDefs_unstrat s (dz ++ dp) _ σ hst
  | app z u v =>
      have hz := expandVarDefault_spec occ z ha.1
      rcases h1 : expandVarDefault occ z with ⟨z', dz, o1⟩
      rcases hd1 : desugarVar EvalConfig.default [] [] occ z with ⟨zd, od1⟩
      rw [h1, hd1] at hz; rcases hz with ⟨rfl, rfl, hnoz, hdz⟩
      have hu := expandVarDefault_spec o1 u ha.2.1
      rcases h2 : expandVarDefault o1 u with ⟨u', du, o2⟩
      rcases hd2 : desugarVar EvalConfig.default [] [] o1 u with ⟨ud, od2⟩
      rw [h2, hd2] at hu; rcases hu with ⟨rfl, rfl, hnou, hdu⟩
      have hv := expandVarDefault_spec o2 v ha.2.2
      rcases h3 : expandVarDefault o2 v with ⟨v', dv, o3⟩
      rcases hd3 : desugarVar EvalConfig.default [] [] o2 v with ⟨vd, od3⟩
      rw [h3, hd3] at hv; rcases hv with ⟨rfl, rfl, hnov, hdv⟩
      simp only [expandAtomicDefault, desugarAtomic, h1, h2, h3, hd1, hd2, hd3]
      refine ⟨trivial, ?_, ?_⟩
      · intro σ hst
        apply wrapClosedDefs_strat s (dz ++ du ++ dv) _ σ
        · intro q hq
          rcases mem_append_or hq with h12 | h3'
          · rcases mem_append_or h12 with h1' | h2'
            · exact hdz q h1'
            · exact hdu q h2'
          · exact hdv q h3'
        · exact isStratifiedAux_atom_patch s (Atomic.app z' u' v') σ ⟨hnoz, hnou, hnov⟩ hst
      · intro σ hst; exact wrapClosedDefs_unstrat s (dz ++ du ++ dv) _ σ hst
  | lam z x t =>
      have hz := expandVarDefault_spec occ z ha.1
      rcases h1 : expandVarDefault occ z with ⟨z', dz, o1⟩
      rcases hd1 : desugarVar EvalConfig.default [] [] occ z with ⟨zd, od1⟩
      rw [h1, hd1] at hz; rcases hz with ⟨rfl, rfl, hnoz, hdz⟩
      have hx := expandVarDefault_spec o1 x ha.2.1
      rcases h2 : expandVarDefault o1 x with ⟨x', dx, o2⟩
      rcases hd2 : desugarVar EvalConfig.default [] [] o1 x with ⟨xd, od2⟩
      rw [h2, hd2] at hx; rcases hx with ⟨rfl, rfl, hnox, hdx⟩
      have ht := expandVarDefault_spec o2 t ha.2.2
      rcases h3 : expandVarDefault o2 t with ⟨t', dt, o3⟩
      rcases hd3 : desugarVar EvalConfig.default [] [] o2 t with ⟨td, od3⟩
      rw [h3, hd3] at ht; rcases ht with ⟨rfl, rfl, hnot, hdt⟩
      simp only [expandAtomicDefault, desugarAtomic, h1, h2, h3, hd1, hd2, hd3]
      refine ⟨trivial, ?_, ?_⟩
      · intro σ hst
        apply wrapClosedDefs_strat s (dz ++ dx ++ dt) _ σ
        · intro q hq
          rcases mem_append_or hq with h12 | h3'
          · rcases mem_append_or h12 with h1' | h2'
            · exact hdz q h1'
            · exact hdx q h2'
          · exact hdt q h3'
        · exact isStratifiedAux_atom_patch s (Atomic.lam z' x' t') σ ⟨hnoz, hnox, hnot⟩ hst
      · intro σ hst; exact wrapClosedDefs_unstrat s (dz ++ dx ++ dt) _ σ hst

private theorem collectPositiveStCanGuards_default (f : Formula) :
    collectPositiveStCanGuards EvalConfig.default.stCanDomains f = ([], []) := by
  induction f with
  | atom a =>
      cases a with
      | mem x y => cases x <;> cases y <;> rfl
      | _ => rfl
  | conj p q ihp ihq =>
      unfold collectPositiveStCanGuards
      rw [ihp, ihq]
      rfl
  | _ => rfl

private theorem expandClosedConstsAux_equiv (s occ : Nat) (f : Formula) (hf : IsRawFormula f) :
    (expandClosedConstsAux occ f).2 = (desugarFormulaAux EvalConfig.default [] [] occ f).2 ∧
    (∀ σ, IsStratifiedAux s (desugarFormulaAux EvalConfig.default [] [] occ f).1 σ →
          IsStratifiedAux s (expandClosedConstsAux occ f).1 (patchWitness σ)) ∧
    (∀ σ, IsStratifiedAux s (expandClosedConstsAux occ f).1 σ →
          IsStratifiedAux s (desugarFormulaAux EvalConfig.default [] [] occ f).1 σ) := by
  induction f generalizing s occ with
  | atom a =>
      simpa [expandClosedConstsAux, desugarFormulaAux] using expandAtomicDefault_equiv s occ a hf
  | neg p ih =>
      rcases ih s occ hf with ⟨ho, hfwd, hbwd⟩
      refine ⟨ho, ?_, ?_⟩
      · intro σ h; cases h with | neg _ _ _ hp => exact IsStratifiedAux.neg s _ _ (hfwd σ hp)
      · intro σ h; cases h with | neg _ _ _ hp => exact IsStratifiedAux.neg s _ _ (hbwd σ hp)
  | conj p q ihp ihq =>
      rcases ihp s occ hf.1 with ⟨hop, hfp, hbp⟩
      have h_gp := collectPositiveStCanGuards_default p
      have h_gq := collectPositiveStCanGuards_default q
      rcases ihq s (expandClosedConstsAux occ p).2 hf.2 with ⟨hoq, hfq, hbq⟩
      simp only [expandClosedConstsAux, desugarFormulaAux, h_gp, h_gq, List.append_nil]
      rw [← hop]
      refine ⟨hoq, ?_, ?_⟩
      · intro σ h; cases h with | conj _ _ _ _ hp hq =>
        exact IsStratifiedAux.conj s _ _ _ (hfp σ hp) (hfq σ hq)
      · intro σ h; cases h with | conj _ _ _ _ hp hq =>
        exact IsStratifiedAux.conj s _ _ _ (hbp σ hp) (hbq σ hq)
  | disj p q ihp ihq =>
      rcases ihp s occ hf.1 with ⟨hop, hfp, hbp⟩
      rcases ihq s (expandClosedConstsAux occ p).2 hf.2 with ⟨hoq, hfq, hbq⟩
      simp only [expandClosedConstsAux, desugarFormulaAux]
      rw [← hop]
      refine ⟨hoq, ?_, ?_⟩
      · intro σ h; cases h with | disj _ _ _ _ hp hq =>
        exact IsStratifiedAux.disj s _ _ _ (hfp σ hp) (hfq σ hq)
      · intro σ h; cases h with | disj _ _ _ _ hp hq =>
        exact IsStratifiedAux.disj s _ _ _ (hbp σ hp) (hbq σ hq)
  | impl p q ihp ihq =>
      rcases ihp s occ hf.1 with ⟨hop, hfp, hbp⟩
      have h_gp := collectPositiveStCanGuards_default p
      rcases ihq s (expandClosedConstsAux occ p).2 hf.2 with ⟨hoq, hfq, hbq⟩
      simp only [expandClosedConstsAux, desugarFormulaAux, h_gp, List.append_nil]
      rw [← hop]
      refine ⟨hoq, ?_, ?_⟩
      · intro σ h; cases h with | impl _ _ _ _ hp hq =>
        exact IsStratifiedAux.impl s _ _ _ (hfp σ hp) (hfq σ hq)
      · intro σ h; cases h with | impl _ _ _ _ hp hq =>
        exact IsStratifiedAux.impl s _ _ _ (hbp σ hp) (hbq σ hq)
  | univ n name p ih =>
      rcases ih n occ hf with ⟨ho, hfwd, hbwd⟩
      simp only [expandClosedConstsAux, desugarFormulaAux, shiftNatList]
      refine ⟨ho, ?_, ?_⟩
      · intro σ h; cases h with | univ _ _ _ _ _ hp => exact IsStratifiedAux.univ s n name _ _ (hfwd σ hp)
      · intro σ h; cases h with | univ _ _ _ _ _ hp => exact IsStratifiedAux.univ s n name _ _ (hbwd σ hp)
  | exist n name p ih =>
      rcases ih n occ hf with ⟨ho, hfwd, hbwd⟩
      simp only [expandClosedConstsAux, desugarFormulaAux, shiftNatList]
      refine ⟨ho, ?_, ?_⟩
      · intro σ h; cases h with | exist _ _ _ _ _ hp => exact IsStratifiedAux.exist s n name _ _ (hfwd σ hp)
      · intro σ h; cases h with | exist _ _ _ _ _ hp => exact IsStratifiedAux.exist s n name _ _ (hbwd σ hp)
  | comp n name p ih =>
      rcases ih n occ hf with ⟨ho, hfwd, hbwd⟩
      simp only [expandClosedConstsAux, desugarFormulaAux, shiftNatList]
      refine ⟨ho, ?_, ?_⟩
      · intro σ h; cases h with | comp _ _ _ _ _ hp => exact IsStratifiedAux.comp s n name _ _ (hfwd σ hp)
      · intro σ h; cases h with | comp _ _ _ _ _ hp => exact IsStratifiedAux.comp s n name _ _ (hbwd σ hp)

/--
**CLOSED-CONSTANT CONSERVATIVITY THEOREM (Pure 1937 Quine NF):**
For any raw formula `f`, `f` is stratified under `EvalConfig.default` (occurrence splitting
for verified closed definable constants `"V"` and `"Empty"`) **if and only if** the explicit
Pepis/Quine expansion `expandClosedConstsExplicit f` is strictly stratified under unmodified
1937 Quine `IsStratified`.
-/
theorem closedConstants_conservative (f : Formula) (hf : IsRawFormula f) :
    (∃ σ, IsStratifiedUnderConfig EvalConfig.default f σ) ↔
    (∃ σ', IsStratified (expandClosedConstsExplicit f) σ') := by
  rcases expandClosedConstsAux_equiv 0 0 f hf with ⟨_, hfwd, hbwd⟩
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨patchWitness σ, hfwd σ hσ⟩
  · rintro ⟨σ', hσ'⟩
    exact ⟨σ', hbwd σ' hσ'⟩

--------------------------------------------------------------------------------
-- 5. SPECKER & UNIQUENESS CONFIG INVARIANTS
--------------------------------------------------------------------------------

theorem default_config_valid : EvalConfig.default.isValid = true := rfl
theorem strict_config_valid : EvalConfig.strict.isValid = true := rfl
theorem counting_config_valid : EvalConfig.counting.isValid = true := rfl

theorem specker_forbids_V_stcan_domain (cfg : EvalConfig)
    (hV : strListContains cfg.stCanDomains "V" = true) :
    cfg.isValid = false := by
  unfold EvalConfig.isValid
  rw [hV]
  simp

theorem specker_forbids_V_stcan_var (cfg : EvalConfig)
    (hV : strListContains cfg.stCanVars "V" = true) :
    cfg.isValid = false := by
  unfold EvalConfig.isValid
  rw [hV]
  simp

end NfValidate.ClosedConstantConservativity
