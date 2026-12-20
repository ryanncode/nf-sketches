import NfValidate.FintypeGraph
import NfValidate.TelescopingSum

/-!
# NegativeCycleExtraction

Applies a constructive, zero-Mathlib, `Classical.choice`-free finite-list
Pigeonhole Principle to extract looping sub-paths from any path whose vertex
count exceeds the finite vertex list.
-/

variable {V : Type}
variable {edges : List (GenericEdge V)}

private def removeFirst [DecidableEq V] (x : V) : List V → List V
  | [] => []
  | y :: tl => if x = y then tl else y :: removeFirst x tl

private theorem removeFirst_length_of_mem [DecidableEq V] (x : V) :
    ∀ (verts : List V), x ∈ verts → (removeFirst x verts).length + 1 = verts.length
  | [], h => nomatch h
  | y :: tl, h => by
      unfold removeFirst
      split
      · simp
      · next hne =>
        cases h with
        | head => exact absurd rfl hne
        | tail _ htl =>
          have ih := removeFirst_length_of_mem x tl htl
          simp
          omega

private theorem mem_removeFirst_of_ne [DecidableEq V] {x y : V} (hne : y ≠ x) :
    ∀ (verts : List V), y ∈ verts → y ∈ removeFirst x verts
  | [], h => nomatch h
  | z :: tl, h => by
      unfold removeFirst
      split
      · next hxz =>
        cases h with
        | head => exact absurd hxz.symm hne
        | tail _ htl => exact htl
      · next hxz =>
        cases h with
        | head => exact List.Mem.head _
        | tail _ htl => exact List.Mem.tail _ (mem_removeFirst_of_ne hne tl htl)

private theorem exists_getElem_of_mem [DecidableEq V] (x : V) :
    ∀ (xs : List V), x ∈ xs → ∃ (k : Nat) (hk : k < xs.length), xs[k]'hk = x
  | [], h => nomatch h
  | y :: tl, h =>
      if hxy : x = y then
        ⟨0, by simp, by simp [hxy]⟩
      else by
        cases h with
        | head => exact absurd rfl hxy
        | tail _ htl =>
          rcases exists_getElem_of_mem x tl htl with ⟨k, hk, heq⟩
          exact ⟨k + 1, by simp; omega, by simpa using heq⟩

/--
Constructive Pigeonhole Principle over finite lists (`Init`-only, zero `Classical.choice`):
if every element of `xs` belongs to `verts` and `verts.length < xs.length`, then
`xs` contains two distinct indices with equal elements.
-/
theorem list_has_duplicate_of_subset [DecidableEq V] :
    ∀ (xs verts : List V),
      (∀ x ∈ xs, x ∈ verts) →
      verts.length < xs.length →
      ∃ (i j : Fin xs.length), i ≠ j ∧ xs[i] = xs[j]
  | [], _, _, h_len => by simp at h_len
  | x :: tl, verts, h_sub, h_len =>
      if h_mem : x ∈ tl then by
        rcases exists_getElem_of_mem x tl h_mem with ⟨k, hk, h_eq⟩
        refine ⟨⟨0, by simp⟩, ⟨k + 1, by simp; omega⟩, ?_, ?_⟩
        · intro h_fin
          have : (0 : Nat) = k + 1 := congrArg Fin.val h_fin
          omega
        · simp [h_eq]
      else by
        have hx_verts : x ∈ verts := h_sub x (List.Mem.head _)
        have h_sub_tl : ∀ y ∈ tl, y ∈ removeFirst x verts := fun y hy =>
          mem_removeFirst_of_ne (fun (hxy : y = x) => h_mem (hxy ▸ hy)) verts (h_sub y (List.Mem.tail _ hy))
        have h_len_erase := removeFirst_length_of_mem x verts hx_verts
        have h_len_tl : (removeFirst x verts).length < tl.length := by
          simp at h_len
          omega
        rcases list_has_duplicate_of_subset tl (removeFirst x verts) h_sub_tl h_len_tl with
          ⟨i, j, hne, heq⟩
        refine ⟨⟨i.val + 1, by simp⟩, ⟨j.val + 1, by simp⟩, ?_, ?_⟩
        · intro h_fin
          apply hne
          apply Fin.ext
          have hval : i.val + 1 = j.val + 1 := congrArg Fin.val h_fin
          omega
        · simpa using heq

def pathVertices {n : Nat} {u v : V} : BoundedPath edges n u v → Fin (n + 1) → V
  | BoundedPath.nil _, _ => u
  | BoundedPath.cons e _ p, i =>
    if h : i.val = 0 then
      e.src
    else
      pathVertices p ⟨i.val - 1, by omega⟩

def pathVertexList {n : Nat} {u v : V} (p : BoundedPath edges n u v) : List V :=
  (List.finRange (n + 1)).map (pathVertices p)

/--
Proves that any path of length equal to `verts.length` whose vertices lie in `verts`
must revisit a vertex (`∃ i ≠ j, pathVertices p i = pathVertices p j`).
-/
theorem path_has_duplicate [DecidableEq V] (verts : List V)
    (p : BoundedPath edges verts.length u v)
    (h_verts : ∀ i : Fin (verts.length + 1), pathVertices p i ∈ verts) :
    ∃ (i j : Fin (verts.length + 1)), i ≠ j ∧ pathVertices p i = pathVertices p j := by
  have h_sub : ∀ x ∈ pathVertexList p, x ∈ verts := by
    intro x hx
    unfold pathVertexList at hx
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    exact h_verts i
  have h_len : verts.length < (pathVertexList p).length := by
    simp [pathVertexList]
  rcases list_has_duplicate_of_subset (pathVertexList p) verts h_sub h_len with ⟨i, j, hne, heq⟩
  have hi : i.val < verts.length + 1 := by
    have := i.isLt
    simp [pathVertexList] at this
    exact this
  have hj : j.val < verts.length + 1 := by
    have := j.isLt
    simp [pathVertexList] at this
    exact this
  refine ⟨⟨i.val, hi⟩, ⟨j.val, hj⟩, ?_, ?_⟩
  · intro h_fin
    injection h_fin with hval
    exact hne (Fin.ext hval)
  · have h_elem : (pathVertexList p)[i.val]'(i.isLt) = (pathVertexList p)[j.val]'(j.isLt) := heq
    simp only [pathVertexList, List.getElem_map, List.getElem_finRange] at h_elem
    exact h_elem

def pathEdges {n : Nat} {u v : V} : BoundedPath edges n u v → List (GenericEdge V)
  | BoundedPath.nil _ => []
  | BoundedPath.cons e _ p => e :: pathEdges p

theorem pathEdges_valid {n : Nat} {u v : V} (p : BoundedPath edges n u v) :
  EdgeChain (pathEdges p) u v := by
  induction p with
  | nil u => exact EdgeChain.nil u
  | cons e h_in p' ih => exact EdgeChain.cons e rfl ih

def GenericCycle (_edges : List (GenericEdge V)) (_u : V) := List (GenericEdge V)

def extractCycle {n : Nat} {u v : V} (p : BoundedPath edges n u v)
    (i j : Fin (n + 1)) (_hij : i.val < j.val) (_heq : pathVertices p i = pathVertices p j) :
    GenericCycle edges (pathVertices p i) :=
  (pathEdges p).drop i.val |>.take (j.val - i.val)

theorem negative_cycle_of_update {_u _v : V} (verts : List V) (M : V → Int)
    (p : BoundedPath edges verts.length _u _v)
    (i j : Fin (verts.length + 1)) (hij : i.val < j.val) (heq : pathVertices p i = pathVertices p j)
    (pref suff : List (GenericEdge V)) (strict_e : GenericEdge V)
    (h_extract : extractCycle p i j hij heq = pref ++ strict_e :: suff)
    (h_chain : EdgeChain (extractCycle p i j hij heq) (pathVertices p i) (pathVertices p i))
    (h_parent_pref : ∀ e ∈ pref, M e.dst ≥ M e.src + e.weight)
    (h_parent_suff : ∀ e ∈ suff, M e.dst ≥ M e.src + e.weight)
    (h_strict : M strict_e.dst > M strict_e.src + strict_e.weight) :
    cycleWeightSum (extractCycle p i j hij heq) < 0 := by
  rw [h_extract] at h_chain ⊢
  exact cycleWeightSum_negative_of_strict_ineq M pref suff strict_e (pathVertices p i) h_chain h_parent_pref h_parent_suff h_strict
