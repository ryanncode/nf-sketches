import NfValidate
import NfValidate.GraphSemantics
import NfValidate.NegativeCycleExtraction

/-!
# Total Constructive Bellman-Ford Certification (`NfValidate.TotalCertification`)

Proves that `solveBellmanFordFallback` (and therefore `checkStratCertified`) is
**total**, **sound**, and **complete** without any `StratCert.uncertified`
escape hatch:
- `solveBellmanFordFallback_valid`: every `StratCert.valid w` passes `verifyWitness`.
- `solveBellmanFordFallback_invalid`: every `StratCert.invalid cyc` passes `verifyNegativeCycle`.

All proofs in this module are 100% Mathlib-free, `Classical.choice`-free, and flat
in `Type 0`/`Prop`.
-/

namespace NfValidate.TotalCertification

private theorem nat_beq_refl (n : Nat) : (n == n) = true := by
  change decide (n = n) = true
  exact decide_eq_true rfl

private theorem var_beq_refl (v : Var) : (v == v) = true := by
  change decide (v = v) = true
  exact decide_eq_true rfl

private theorem scopedVar_beq_refl (v : ScopedVar) : (v == v) = true := by
  rcases v with ⟨x, s⟩
  change ((x == x) && (s == s)) = true
  rw [var_beq_refl x, nat_beq_refl s]
  rfl

--------------------------------------------------------------------------------
-- 1. LIST & WITNESS MATERIALIZATION LEMMAS
--------------------------------------------------------------------------------

theorem mem_nub_iff {α : Type} [DecidableEq α] (l : List α) (x : α) :
    x ∈ nub l ↔ x ∈ l := by
  induction l with
  | nil => simp [nub]
  | cons hd tl ih =>
      unfold nub
      simp only [List.foldr_cons]
      change x ∈ (if (nub tl).contains hd then nub tl else hd :: nub tl) ↔ x ∈ hd :: tl
      split
      · next hcont =>
          have hhd : hd ∈ nub tl := List.contains_iff_mem.mp hcont
          constructor
          · intro hx; exact List.Mem.tail _ (ih.mp hx)
          · intro hx
            cases hx with
            | head => exact hhd
            | tail _ htl => exact ih.mpr htl
      · next _ =>
          constructor
          · intro hx
            cases hx with
            | head => exact List.Mem.head _
            | tail _ htl => exact List.Mem.tail _ (ih.mp htl)
          · intro hx
            cases hx with
            | head => exact List.Mem.head _
            | tail _ htl => exact List.Mem.tail _ (ih.mpr htl)

private theorem mem_edgeEndpoints_src (edges : List Edge) (e : Edge) (he : e ∈ edges) :
    e.src ∈ edges.foldr (fun e acc => e.src :: e.dst :: acc) [] := by
  induction edges with
  | nil => contradiction
  | cons hd tl ih =>
      simp only [List.foldr_cons]
      cases he with
      | head => exact List.Mem.head _
      | tail _ htl => exact List.Mem.tail _ (List.Mem.tail _ (ih htl))

private theorem mem_edgeEndpoints_dst (edges : List Edge) (e : Edge) (he : e ∈ edges) :
    e.dst ∈ edges.foldr (fun e acc => e.src :: e.dst :: acc) [] := by
  induction edges with
  | nil => contradiction
  | cons hd tl ih =>
      simp only [List.foldr_cons]
      cases he with
      | head => exact List.Mem.tail _ (List.Mem.head _)
      | tail _ htl => exact List.Mem.tail _ (List.Mem.tail _ (ih htl))

private theorem lookupScope_map (scopes : List Nat) (f : Nat → List (Var × Int)) (s : Nat)
    (hs : s ∈ scopes) :
    lookupScope (scopes.map (fun s' => (s', f s'))) s = f s := by
  induction scopes with
  | nil => contradiction
  | cons hd tl ih =>
      simp only [List.map_cons, lookupScope]
      split
      · next heq =>
          have hshd : s = hd := eq_of_beq heq
          subst hshd
          rfl
      · next hne =>
          cases hs with
          | head => exact absurd (nat_beq_refl s) hne
          | tail _ htl => exact ih htl

private theorem lookupVarWeight_map (xs : List Var) (g : Var → Int) (x : Var)
    (hx : x ∈ xs) :
    lookupVarWeight (xs.map (fun y => (y, g y))) x = g x := by
  induction xs with
  | nil => contradiction
  | cons hd tl ih =>
      simp only [List.map_cons, lookupVarWeight]
      split
      · next heq =>
          have hxhd : x = hd := eq_of_beq heq
          subst hxhd
          rfl
      · next hne =>
          cases hx with
          | head => exact absurd (var_beq_refl x) hne
          | tail _ htl => exact ih htl

theorem lookupWitness_materialize (verts : List ScopedVar) (dist : ScopedVar → Int)
    (v : ScopedVar) (hv : v ∈ verts) :
    lookupWitness (materializeWitness verts dist) v = dist v := by
  rcases v with ⟨x, s⟩
  unfold lookupWitness materializeWitness
  dsimp only
  have hs_map : s ∈ verts.map Prod.snd := List.mem_map.mpr ⟨(x, s), hv, rfl⟩
  have hs_nub : s ∈ nub (verts.map Prod.snd) := (mem_nub_iff _ s).mpr hs_map
  rw [lookupScope_map (nub (verts.map Prod.snd))
        (fun s' => ((verts.filter (fun v => v.2 == s')).map Prod.fst).map (fun y => (y, dist (y, s'))))
        s hs_nub]
  have hxs : (x, s) ∈ verts.filter (fun v => v.2 == s) :=
    List.mem_filter.mpr ⟨hv, nat_beq_refl s⟩
  have hx_mem : x ∈ (verts.filter (fun v => v.2 == s)).map Prod.fst :=
    List.mem_map.mpr ⟨(x, s), hxs, rfl⟩
  exact lookupVarWeight_map _ (fun y => dist (y, s)) x hx_mem

--------------------------------------------------------------------------------
-- 2. EDGE CHAIN & CYCLE-SPLIT INVARIANTS
--------------------------------------------------------------------------------

theorem edgeWeightSum_append (p1 p2 : List Edge) :
    edgeWeightSum (p1 ++ p2) = edgeWeightSum p1 + edgeWeightSum p2 := by
  induction p1 with
  | nil => simp [edgeWeightSum]
  | cons e es ih =>
      simp only [List.cons_append, edgeWeightSum, ih]
      omega

theorem isEdgeChainFrom_append (a b c : ScopedVar) (p1 p2 : List Edge)
    (h1 : isEdgeChainFrom a b p1 = true)
    (h2 : isEdgeChainFrom b c p2 = true) :
    isEdgeChainFrom a c (p1 ++ p2) = true := by
  induction p1 generalizing a with
  | nil =>
      have hab : a = b := eq_of_beq (by simpa [isEdgeChainFrom] using h1)
      subst hab
      simpa using h2
  | cons e es ih =>
      simp only [isEdgeChainFrom, Bool.and_eq_true] at h1
      simp only [List.cons_append, isEdgeChainFrom, Bool.and_eq_true]
      exact ⟨h1.1, ih e.dst h1.2⟩

theorem isEdgeChainFrom_concat_iff (a c : ScopedVar) (p : List Edge) (e : Edge) :
    isEdgeChainFrom a c (p ++ [e]) = true ↔
      isEdgeChainFrom a e.src p = true ∧ e.dst = c := by
  induction p generalizing a with
  | nil =>
      simp only [List.nil_append, isEdgeChainFrom, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2⟩
  | cons hd tl ih =>
      simp only [List.cons_append, isEdgeChainFrom, Bool.and_eq_true]
      rw [ih hd.dst]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩

theorem splitAtDst_chain (target start endV : ScopedVar) (p c suff : List Edge)
    (hsp : splitAtDst target p = some (c, suff))
    (hch : isEdgeChainFrom start endV p = true) :
    isEdgeChainFrom start target c = true ∧ isEdgeChainFrom target endV suff = true := by
  induction p generalizing start c suff with
  | nil => simp [splitAtDst] at hsp
  | cons e es ih =>
      simp only [isEdgeChainFrom, Bool.and_eq_true] at hch
      unfold splitAtDst at hsp
      split at hsp
      · next hdst =>
          injection hsp with hp
          injection hp with hc hsuff
          subst hc hsuff
          have hdt : e.dst = target := eq_of_beq hdst
          constructor
          · simp only [isEdgeChainFrom, Bool.and_eq_true]
            exact ⟨hch.1, by rw [hdt]; exact scopedVar_beq_refl target⟩
          · rw [← hdt]
            exact hch.2
      · next _ =>
          cases hrec : splitAtDst target es with
          | none => rw [hrec] at hsp; contradiction
          | some res =>
              rcases res with ⟨c', suff'⟩
              rw [hrec] at hsp
              injection hsp with hp
              injection hp with hc hsuff
              subst hc hsuff
              have ⟨h1, h2⟩ := ih e.dst c' suff' hrec hch.2
              exact ⟨by simp only [isEdgeChainFrom, Bool.and_eq_true]; exact ⟨hch.1, h1⟩, h2⟩

theorem splitAtDst_none_mem (target : ScopedVar) (p : List Edge)
    (hnone : splitAtDst target p = none) :
    ∀ e ∈ p, e.dst ≠ target := by
  induction p with
  | nil => intro e he; contradiction
  | cons hd tl ih =>
      unfold splitAtDst at hnone
      split at hnone
      · contradiction
      · next hne =>
          cases hrec : splitAtDst target tl with
          | some res => rw [hrec] at hnone; contradiction
          | none =>
              intro e he
              cases he with
              | head =>
                  intro heq
                  exact hne (by rw [heq]; exact scopedVar_beq_refl target)
              | tail _ htl => exact ih hrec e htl

theorem findCycleSplit_chain (start endV : ScopedVar) (p pref cyc suff : List Edge)
    (hsp : findCycleSplit p = some (pref, cyc, suff))
    (hch : isEdgeChainFrom start endV p = true) :
    ∃ u,
      isEdgeChainFrom start u pref = true ∧
      isEdgeChainFrom u u cyc = true ∧
      isEdgeChainFrom u endV suff = true := by
  induction p generalizing start pref cyc suff with
  | nil => simp [findCycleSplit] at hsp
  | cons e es ih =>
      unfold findCycleSplit at hsp
      cases hdst : splitAtDst e.src (e :: es) with
      | some res =>
          rcases res with ⟨c', suff'⟩
          rw [hdst] at hsp
          injection hsp with hp
          injection hp with hpref hrest
          injection hrest with hcyc hsuff
          subst hpref hcyc hsuff
          have hch_e : (e.src == start) = true ∧ isEdgeChainFrom e.dst endV es = true := by
            simpa [isEdgeChainFrom, Bool.and_eq_true] using hch
          have hsrc : e.src = start := eq_of_beq hch_e.1
          have ⟨h1, h2⟩ := splitAtDst_chain e.src start endV (e :: es) c' suff' hdst hch
          subst hsrc
          exact ⟨e.src, scopedVar_beq_refl e.src, h1, h2⟩
      | none =>
          rw [hdst] at hsp
          cases hrec : findCycleSplit es with
          | none => rw [hrec] at hsp; contradiction
          | some res =>
              rcases res with ⟨pref', cyc', suff'⟩
              rw [hrec] at hsp
              injection hsp with hp
              injection hp with hpref hrest
              injection hrest with hcyc hsuff
              subst hpref hcyc hsuff
              simp only [isEdgeChainFrom, Bool.and_eq_true] at hch
              rcases ih e.dst pref' cyc' suff' hrec hch.2 with ⟨u, h1, h2, h3⟩
              refine ⟨u, ?_, h2, h3⟩
              simp only [isEdgeChainFrom, Bool.and_eq_true]
              exact ⟨hch.1, h1⟩

private def walkVertices (start : ScopedVar) (p : List Edge) : List ScopedVar :=
  start :: p.map Edge.dst

private def NoDupIndices {α : Type} (xs : List α) : Prop :=
  ∀ (i j : Fin xs.length), i ≠ j → xs[i] ≠ xs[j]

private theorem noDupIndices_nil {α : Type} : NoDupIndices ([] : List α) := by
  intro i; exact absurd i.isLt (Nat.not_lt_zero _)

private theorem noDupIndices_cons {α : Type} {x : α} {tl : List α}
    (hx : x ∉ tl) (htl : NoDupIndices tl) : NoDupIndices (x :: tl) := by
  intro i j hne heq
  rcases i with ⟨iv, hi⟩
  rcases j with ⟨jv, hj⟩
  cases iv with
  | zero =>
      cases jv with
      | zero => exact hne rfl
      | succ j' =>
          have hj' : j' < tl.length := by simp at hj; omega
          have hmem : tl[j']'hj' ∈ tl := List.getElem_mem hj'
          simp at heq
          rw [heq] at hx
          exact hx hmem
  | succ i' =>
      cases jv with
      | zero =>
          have hi' : i' < tl.length := by simp at hi; omega
          have hmem : tl[i']'hi' ∈ tl := List.getElem_mem hi'
          simp at heq
          rw [← heq] at hx
          exact hx hmem
      | succ j' =>
          have hi' : i' < tl.length := by simp at hi; omega
          have hj' : j' < tl.length := by simp at hj; omega
          have hne' : (⟨i', hi'⟩ : Fin tl.length) ≠ ⟨j', hj'⟩ := by
            intro hfin
            apply hne
            apply Fin.ext
            have hv : i' = j' := congrArg Fin.val hfin
            simp [hv]
          exact htl ⟨i', hi'⟩ ⟨j', hj'⟩ hne' (by simpa using heq)

private theorem findCycleSplit_none_nodup (start endV : ScopedVar) (p : List Edge)
    (hnone : findCycleSplit p = none)
    (hch : isEdgeChainFrom start endV p = true) :
    NoDupIndices (walkVertices start p) := by
  induction p generalizing start with
  | nil =>
      apply noDupIndices_cons (by simp)
      exact noDupIndices_nil
  | cons e es ih =>
      unfold findCycleSplit at hnone
      cases hdst : splitAtDst e.src (e :: es) with
      | some _ => rw [hdst] at hnone; contradiction
      | none =>
          rw [hdst] at hnone
          cases hrec : findCycleSplit es with
          | some _ => rw [hrec] at hnone; contradiction
          | none =>
              simp only [isEdgeChainFrom, Bool.and_eq_true] at hch
              have hsrc : e.src = start := eq_of_beq hch.1
              have h_tl : NoDupIndices (walkVertices e.dst es) := ih e.dst hrec hch.2
              have h_not_mem : start ∉ (e :: es).map Edge.dst := by
                intro hm
                rcases List.mem_map.mp hm with ⟨e', he', heq⟩
                have hneq := splitAtDst_none_mem e.src (e :: es) hdst e' he'
                rw [hsrc] at hneq
                exact hneq heq
              simpa [walkVertices, List.map_cons] using noDupIndices_cons h_not_mem h_tl

theorem findCycleSplit_isSome_of_long_walk (edges : List Edge) (start endV : ScopedVar)
    (p : List Edge) (hch : isEdgeChainFrom start endV p = true)
    (hsub : ∀ e ∈ p, e ∈ edges)
    (hlen : (nub (edges.foldr (fun e acc => e.src :: e.dst :: acc) [])).length < p.length + 1)
    (hnonempty : p ≠ []) :
    ∃ pref cyc suff, findCycleSplit p = some (pref, cyc, suff) := by
  cases hsp : findCycleSplit p with
  | some res =>
      rcases res with ⟨pref, cyc, suff⟩
      exact ⟨pref, cyc, suff, rfl⟩
  | none =>
      exfalso
      let verts := nub (edges.foldr (fun e acc => e.src :: e.dst :: acc) [])
      have h_nodup := findCycleSplit_none_nodup start endV p hsp hch
      have h_in_verts : ∀ v ∈ walkVertices start p, v ∈ verts := by
        intro v hv
        cases p with
        | nil => exact absurd rfl hnonempty
        | cons e0 rest =>
            simp only [walkVertices, List.mem_cons] at hv
            rcases hv with hv_eq | hmap
            · rw [hv_eq]
              have hch_e : (e0.src == start) = true ∧ isEdgeChainFrom e0.dst endV rest = true := by
                simpa [isEdgeChainFrom, Bool.and_eq_true] using hch
              have hsrc : e0.src = start := eq_of_beq hch_e.1
              rw [← hsrc]
              exact (mem_nub_iff _ _).mpr (mem_edgeEndpoints_src edges e0 (hsub e0 (List.Mem.head _)))
            · rcases List.mem_map.mp hmap with ⟨e', he', rfl⟩
              exact (mem_nub_iff _ _).mpr (mem_edgeEndpoints_dst edges e' (hsub e' he'))
      have h_wlen : verts.length < (walkVertices start p).length := by
        simpa [walkVertices] using hlen
      rcases list_has_duplicate_of_subset (walkVertices start p) verts h_in_verts h_wlen with
        ⟨i, j, hne, heq⟩
      exact h_nodup i j hne heq

--------------------------------------------------------------------------------
-- 3. SYNCHRONOUS BELLMAN-FORD INVARIANTS & OPTIMALITY
--------------------------------------------------------------------------------

private def BFValid (edges : List Edge) (k : Nat) (st : ScopedVar → Int × List Edge) : Prop :=
  ∀ v, ∃ s,
    isEdgeChainFrom s v (st v).2 = true ∧
    (∀ e ∈ (st v).2, e ∈ edges) ∧
    edgeWeightSum (st v).2 = (st v).1 ∧
    (st v).2.length ≤ k

private theorem bfRelaxStep_valid (edges : List Edge) (k : Nat)
    (prev cur : ScopedVar → Int × List Edge) (e : Edge)
    (he : e ∈ edges)
    (hprev : BFValid edges k prev)
    (hcur : BFValid edges (k + 1) cur) :
    BFValid edges (k + 1) (bfRelaxStep prev cur e) := by
  intro v
  unfold bfRelaxStep
  dsimp only
  split
  · next _ =>
      if hv : v = e.dst then
        subst hv
        dsimp only
        rw [scopedVar_beq_refl e.dst]
        simp only [ite_true]
        rcases hprev e.src with ⟨s, hch, hsub, hsum, hlen⟩
        refine ⟨s, ?_, ?_, ?_, ?_⟩
        · exact (isEdgeChainFrom_concat_iff s e.dst (prev e.src).2 e).mpr ⟨hch, rfl⟩
        · intro e' he'
          rcases List.mem_append.mp he' with h1 | h2
          · exact hsub e' h1
          · cases h2 with
            | head => exact he
            | tail _ hnil => cases hnil
        · rw [edgeWeightSum_append, hsum]; simp only [edgeWeightSum]; omega
        · simp only [List.length_append, List.length_singleton]; omega
      else
        have hbeq : (v == e.dst) = false := beq_false_of_ne hv
        dsimp only
        rw [hbeq]
        simp only [Bool.false_eq_true, ite_false]
        exact hcur v
  · exact hcur v

private theorem bfRelaxStep_monotone (prev cur : ScopedVar → Int × List Edge)
    (e : Edge) (v : ScopedVar) :
    (bfRelaxStep prev cur e v).1 ≤ (cur v).1 := by
  unfold bfRelaxStep
  dsimp only
  split
  · next hlt =>
      dsimp only
      split
      · next hv =>
          have hveq : v = e.dst := eq_of_beq hv
          subst hveq
          omega
      · exact Int.le_refl _
  · exact Int.le_refl _

private theorem bfRelaxStep_edge_bound (prev cur : ScopedVar → Int × List Edge) (e : Edge) :
    (bfRelaxStep prev cur e e.dst).1 ≤ (prev e.src).1 + e.weight := by
  unfold bfRelaxStep
  dsimp only
  split
  · next _ =>
      dsimp only
      rw [scopedVar_beq_refl e.dst]
      exact Int.le_refl _
  · next hge => omega

private theorem foldl_bfRelaxStep_valid (edges remaining : List Edge) (k : Nat)
    (prev cur : ScopedVar → Int × List Edge)
    (hsub : ∀ e ∈ remaining, e ∈ edges)
    (hprev : BFValid edges k prev)
    (hcur : BFValid edges (k + 1) cur) :
    BFValid edges (k + 1) (remaining.foldl (bfRelaxStep prev) cur) := by
  induction remaining generalizing cur with
  | nil => exact hcur
  | cons e rest ih =>
      exact ih (bfRelaxStep prev cur e)
        (fun e' he' => hsub e' (List.Mem.tail _ he'))
        (bfRelaxStep_valid edges k prev cur e (hsub e (List.Mem.head _)) hprev hcur)

private theorem foldl_bfRelaxStep_monotone (remaining : List Edge)
    (prev cur : ScopedVar → Int × List Edge) (v : ScopedVar) :
    (remaining.foldl (bfRelaxStep prev) cur v).1 ≤ (cur v).1 := by
  induction remaining generalizing cur with
  | nil => exact Int.le_refl _
  | cons e rest ih =>
      have h1 := ih (bfRelaxStep prev cur e)
      have h2 := bfRelaxStep_monotone prev cur e v
      exact Int.le_trans h1 h2

private theorem foldl_bfRelaxStep_edge_bound (remaining : List Edge)
    (prev cur : ScopedVar → Int × List Edge) (e : Edge) (he : e ∈ remaining) :
    (remaining.foldl (bfRelaxStep prev) cur e.dst).1 ≤ (prev e.src).1 + e.weight := by
  induction remaining generalizing cur with
  | nil => contradiction
  | cons e' rest ih =>
      cases he with
      | head =>
          have h1 := foldl_bfRelaxStep_monotone rest prev (bfRelaxStep prev cur e) e.dst
          have h2 := bfRelaxStep_edge_bound prev cur e
          exact Int.le_trans h1 h2
      | tail _ htl =>
          exact ih (bfRelaxStep prev cur e') htl

theorem bfRelaxN_valid (edges : List Edge) (k : Nat) :
    BFValid edges k (bfRelaxN edges k) := by
  induction k with
  | zero =>
      intro v
      refine ⟨v, scopedVar_beq_refl v, ?_, rfl, Nat.zero_le _⟩
      intro e he; cases he
  | succ k ih =>
      unfold bfRelaxN bfRelaxPass
      have hcur : BFValid edges (k + 1) (bfRelaxN edges k) := by
        intro v
        rcases ih v with ⟨s, h1, h2, h3, h4⟩
        exact ⟨s, h1, h2, h3, by omega⟩
      exact foldl_bfRelaxStep_valid edges edges k (bfRelaxN edges k) (bfRelaxN edges k) (fun _ h => h) ih hcur

theorem bfRelaxN_step_monotone (edges : List Edge) (k : Nat) (v : ScopedVar) :
    (bfRelaxN edges (k + 1) v).1 ≤ (bfRelaxN edges k v).1 := by
  change (bfRelaxPass edges (bfRelaxN edges k) v).1 ≤ (bfRelaxN edges k v).1
  unfold bfRelaxPass
  exact foldl_bfRelaxStep_monotone edges (bfRelaxN edges k) (bfRelaxN edges k) v

theorem bfRelaxN_le_zero (edges : List Edge) (k : Nat) (v : ScopedVar) :
    (bfRelaxN edges k v).1 ≤ 0 := by
  induction k with
  | zero => simp [bfRelaxN, bfInit]
  | succ k ih =>
      exact Int.le_trans (bfRelaxN_step_monotone edges k v) ih

theorem bfRelaxN_edge_bound (edges : List Edge) (k : Nat) (e : Edge) (he : e ∈ edges) :
    (bfRelaxN edges (k + 1) e.dst).1 ≤ (bfRelaxN edges k e.src).1 + e.weight := by
  change (bfRelaxPass edges (bfRelaxN edges k) e.dst).1 ≤ (bfRelaxN edges k e.src).1 + e.weight
  unfold bfRelaxPass
  exact foldl_bfRelaxStep_edge_bound edges (bfRelaxN edges k) (bfRelaxN edges k) e he

/-- Every valid walk of length ≤ `k` ending at `target` has weight ≥ `(bfRelaxN edges k target).1`. -/
theorem bfRelaxN_optimal (edges : List Edge) (k : Nat) :
    ∀ (start target : ScopedVar) (q : List Edge),
      isEdgeChainFrom start target q = true →
      (∀ e ∈ q, e ∈ edges) →
      q.length ≤ k →
      (bfRelaxN edges k target).1 ≤ edgeWeightSum q := by
  induction k with
  | zero =>
      intro start target q _ _ hlen
      cases q with
      | nil => simpa [edgeWeightSum] using bfRelaxN_le_zero edges 0 target
      | cons _ _ => simp at hlen
  | succ k' ih =>
      intro start target q hch hsub hlen
      cases List.eq_nil_or_concat q with
      | inl hnil =>
          subst hnil
          simpa [edgeWeightSum] using bfRelaxN_le_zero edges (k' + 1) target
      | inr hcat =>
          rcases hcat with ⟨q', e, rfl⟩
          rw [List.concat_eq_append] at hch hsub hlen ⊢
          have ⟨hch', hdst⟩ := (isEdgeChainFrom_concat_iff start target q' e).mp hch
          subst hdst
          have he_in : e ∈ edges := hsub e (List.mem_append_right q' (List.Mem.head _))
          have hsub' : ∀ e' ∈ q', e' ∈ edges := fun e' he' => hsub e' (List.mem_append_left [e] he')
          have hlen' : q'.length ≤ k' := by simp only [List.length_append, List.length_singleton] at hlen; omega
          have hih := ih start e.src q' hch' hsub' hlen'
          have hstep := bfRelaxN_edge_bound edges k' e he_in
          rw [edgeWeightSum_append]
          simp only [edgeWeightSum]
          omega

--------------------------------------------------------------------------------
-- 4. TOTALITY & SOUNDNESS OF `extractNegCycle` AND `solveBellmanFordFallback`
--------------------------------------------------------------------------------

private theorem find?_eq_none_prop {α : Type} (p : α → Bool) (xs : List α)
    (h : xs.find? p = none) : ∀ x ∈ xs, p x = false := by
  induction xs with
  | nil => intro x hx; contradiction
  | cons hd tl ih =>
      simp only [List.find?] at h
      cases hp : p hd with
      | true => rw [hp] at h; contradiction
      | false =>
          rw [hp] at h
          intro x hx
          cases hx with
          | head => exact hp
          | tail _ htl => exact ih h x htl

private theorem find?_some_prop {α : Type} (p : α → Bool) (xs : List α) (x : α)
    (h : xs.find? p = some x) : p x = true := by
  induction xs with
  | nil => simp [List.find?] at h
  | cons hd tl ih =>
      simp only [List.find?] at h
      cases hp : p hd with
      | true =>
          rw [hp] at h
          injection h with hxeq
          subst hxeq
          exact hp
      | false =>
          rw [hp] at h
          exact ih h

private theorem extractNegCycle_verified_aux (edges : List Edge) (m : Nat) :
    ∀ (start target : ScopedVar) (p : List Edge),
      p.length ≤ m →
      isEdgeChainFrom start target p = true →
      (∀ e ∈ p, e ∈ edges) →
      edgeWeightSum p < (bfRelaxN edges (nub (edges.foldr (fun e acc => e.src :: e.dst :: acc) [])).length target).1 →
      verifyNegativeCycle (extractNegCycleFuel m p) edges = true := by
  induction m with
  | zero =>
      intro start target p hbound hch hsub hlt
      have hnil : p = [] := by
        cases p with
        | nil => rfl
        | cons _ _ => simp at hbound
      subst hnil
      have hopt := bfRelaxN_optimal edges (nub (edges.foldr (fun e acc => e.src :: e.dst :: acc) [])).length start target [] hch hsub (Nat.zero_le _)
      omega
  | succ m' ih =>
      intro start target p hbound hch hsub hlt
      have h_gt : (nub (edges.foldr (fun e acc => e.src :: e.dst :: acc) [])).length < p.length :=
        if hle : p.length ≤ (nub (edges.foldr (fun e acc => e.src :: e.dst :: acc) [])).length then by
          exfalso
          have hopt := bfRelaxN_optimal edges (nub (edges.foldr (fun e acc => e.src :: e.dst :: acc) [])).length start target p hch hsub hle
          omega
        else by
          omega
      have hne : p ≠ [] := by
        intro hnil; subst hnil; simp at h_gt
      have hlen1 : (nub (edges.foldr (fun e acc => e.src :: e.dst :: acc) [])).length < p.length + 1 := by omega
      rcases findCycleSplit_isSome_of_long_walk edges start target p hch hsub hlen1 hne with
        ⟨pref, cyc, suff, hsp⟩
      have ⟨happ, hcyc_pos⟩ := findCycleSplit_spec p pref cyc suff hsp
      rcases findCycleSplit_chain start target p pref cyc suff hsp hch with ⟨u, hch_pref, hch_cyc, hch_suff⟩
      unfold extractNegCycleFuel
      rw [hsp]
      dsimp only
      split
      · next hneg =>
          cases cyc with
          | nil => simp at hcyc_pos
          | cons e0 rest =>
              unfold verifyNegativeCycle
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              have hsub_cyc : ∀ e ∈ (e0 :: rest), e ∈ edges := by
                intro e he
                apply hsub e
                rw [← happ]
                exact List.mem_append_left suff (List.mem_append_right pref he)
              have hch_e : (e0.src == u) = true ∧ isEdgeChainFrom e0.dst u rest = true := by
                simpa [isEdgeChainFrom, Bool.and_eq_true] using hch_cyc
              have hsrc : e0.src = u := eq_of_beq hch_e.1
              refine ⟨⟨?_, ?_⟩, hneg⟩
              · apply List.all_eq_true.mpr
                intro e he
                exact List.contains_iff_mem.mpr (hsub_cyc e he)
              · rw [hsrc]; exact hch_cyc
      · next hnonneg =>
          have h_lt_len := findCycleSplit_splice_lt p pref cyc suff hsp
          have hbound' : (pref ++ suff).length ≤ m' := by omega
          have hch' : isEdgeChainFrom start target (pref ++ suff) = true :=
            isEdgeChainFrom_append start u target pref suff hch_pref hch_suff
          have hsub' : ∀ e ∈ (pref ++ suff), e ∈ edges := by
            intro e he
            apply hsub e
            rw [← happ]
            rcases List.mem_append.mp he with h1 | h2
            · exact List.mem_append_left suff (List.mem_append_left cyc h1)
            · exact List.mem_append_right (pref ++ cyc) h2
          have hsum_eq : edgeWeightSum p = edgeWeightSum pref + edgeWeightSum cyc + edgeWeightSum suff := by
            rw [← happ, edgeWeightSum_append, edgeWeightSum_append]
          have hsum_splice : edgeWeightSum (pref ++ suff) = edgeWeightSum pref + edgeWeightSum suff :=
            edgeWeightSum_append pref suff
          have hlt' : edgeWeightSum (pref ++ suff) < (bfRelaxN edges (nub (edges.foldr (fun e acc => e.src :: e.dst :: acc) [])).length target).1 := by
            omega
          exact ih start target (pref ++ suff) hbound' hch' hsub' hlt'

/--
Every `StratCert.valid w` produced by `solveBellmanFordFallback` passes the
zero-axiom `verifyWitness` kernel checker.
-/
theorem solveBellmanFordFallback_valid (edges : List Edge) (w : StratificationWitness)
    (h : solveBellmanFordFallback edges = StratCert.valid w) :
    verifyWitness w edges = true := by
  unfold solveBellmanFordFallback at h
  dsimp only at h
  let verts := nub (edges.foldr (fun e acc => e.src :: e.dst :: acc) [])
  let st := bfRelaxN edges verts.length
  cases hfind : edges.find? (fun e => decide ((st e.src).1 + e.weight < (st e.dst).1)) with
  | some e =>
      rw [hfind] at h
      contradiction
  | none =>
      rw [hfind] at h
      injection h with hw
      subst hw
      unfold verifyWitness verifyGraph
      apply List.all_eq_true.mpr
      intro e he
      unfold verifyEdge
      simp only [decide_eq_true_eq]
      have hsrc_v : e.src ∈ verts := (mem_nub_iff _ _).mpr (mem_edgeEndpoints_src edges e he)
      have hdst_v : e.dst ∈ verts := (mem_nub_iff _ _).mpr (mem_edgeEndpoints_dst edges e he)
      rw [lookupWitness_materialize verts (fun v => (st v).1) e.dst hdst_v]
      rw [lookupWitness_materialize verts (fun v => (st v).1) e.src hsrc_v]
      have hnot := find?_eq_none_prop (fun e => decide ((st e.src).1 + e.weight < (st e.dst).1)) edges hfind e he
      have hge : ¬ ((st e.src).1 + e.weight < (st e.dst).1) := of_decide_eq_false hnot
      omega

/--
Every `StratCert.invalid cyc` produced by `solveBellmanFordFallback` passes the
zero-axiom `verifyNegativeCycle` kernel checker.
-/
theorem solveBellmanFordFallback_invalid (edges : List Edge) (cyc : List Edge)
    (h : solveBellmanFordFallback edges = StratCert.invalid cyc) :
    verifyNegativeCycle cyc edges = true := by
  unfold solveBellmanFordFallback at h
  dsimp only at h
  let verts := nub (edges.foldr (fun e acc => e.src :: e.dst :: acc) [])
  let st := bfRelaxN edges verts.length
  cases hfind : edges.find? (fun e => decide ((st e.src).1 + e.weight < (st e.dst).1)) with
  | none =>
      rw [hfind] at h
      contradiction
  | some e =>
      rw [hfind] at h
      injection h with hcyc
      subst hcyc
      have he_in : e ∈ edges := List.mem_of_find?_eq_some hfind
      have hdec : decide ((st e.src).1 + e.weight < (st e.dst).1) = true :=
        find?_some_prop (fun e => decide ((st e.src).1 + e.weight < (st e.dst).1)) edges e hfind
      have hlt_edge : (st e.src).1 + e.weight < (st e.dst).1 := of_decide_eq_true hdec
      rcases bfRelaxN_valid edges verts.length e.src with ⟨s, hch_src, hsub_src, hsum_src, _⟩
      let p := (st e.src).2 ++ [e]
      have hch_p : isEdgeChainFrom s e.dst p = true :=
        (isEdgeChainFrom_concat_iff s e.dst (st e.src).2 e).mpr ⟨hch_src, rfl⟩
      have hsub_p : ∀ e' ∈ p, e' ∈ edges := by
        intro e' he'
        rcases List.mem_append.mp he' with h1 | h2
        · exact hsub_src e' h1
        · simp at h2; subst h2; exact he_in
      have hlt_p : edgeWeightSum p < (st e.dst).1 := by
        have hsum_p : edgeWeightSum p = (st e.src).1 + e.weight := by
          dsimp [p]
          rw [edgeWeightSum_append]
          change edgeWeightSum (bfRelaxN edges verts.length e.src).2 + edgeWeightSum [e] = (bfRelaxN edges verts.length e.src).1 + e.weight
          rw [hsum_src]
          simp [edgeWeightSum]
        omega
      exact extractNegCycle_verified_aux edges p.length s e.dst p (Nat.le_refl _) hch_p hsub_p hlt_p

end NfValidate.TotalCertification
