import NfValidate
import NfValidate.GraphSemantics
import NfValidate.TotalCertification

/-!
# Certified Stratification Soundness & Completeness

Proves both **soundness** and **completeness** for the live `checkStratCertified`
pipeline (supporting both strict Quine weak stratification `IsStratified` and
declared-constant SC bedrock `IsStratifiedWithSC`) via total, kernel-decidable
witness and negative-cycle checkers (`verifyWitness`, `verifyNegativeCycle`).

This architecture decouples formal certification from solver implementation
details (`O(V+E)` BFS potential walk, Tarjan SCC, Kahn topological sort, or
Bellman-Ford), guaranteeing zero `sorry`, zero `axiom`, and zero `native_decide`.
-/

/--
`IsStratifiedWithSC cfg inComp s f ctx` formally specifies Quine weak
stratification over AST `f` at quantifier scope `s`, tracking whether we are
inside a comprehension (`inComp`) and honoring declared SC/Universal constants
in `cfg` strictly outside comprehensions.
-/
inductive IsStratifiedWithSC (cfg : EvalConfig) : Bool → Nat → Formula → (ScopedVar → Int) → Prop where
  | lt (inComp : Bool) (s : Nat) (x y : Var) (ctx : ScopedVar → Int)
      (h : ctx (x, s) ≤ ctx (y, s) - 1) :
      IsStratifiedWithSC cfg inComp s (Formula.atom (Atomic.lt x y)) ctx
  | eq (inComp : Bool) (s : Nat) (x y : Var) (ctx : ScopedVar → Int)
      (h : ctx (x, s) = ctx (y, s)) :
      IsStratifiedWithSC cfg inComp s (Formula.atom (Atomic.eq x y)) ctx
  | mem (inComp : Bool) (s : Nat) (x y : Var) (ctx : ScopedVar → Int)
      (h : isSCNeutralized cfg inComp x y = true ∨ ctx (y, s) = ctx (x, s) + 1) :
      IsStratifiedWithSC cfg inComp s (Formula.atom (Atomic.mem x y)) ctx
  | qpair (inComp : Bool) (s : Nat) (p x y : Var) (ctx : ScopedVar → Int)
      (h1 : ctx (p, s) = ctx (x, s)) (h2 : ctx (p, s) = ctx (y, s)) :
      IsStratifiedWithSC cfg inComp s (Formula.atom (Atomic.qpair p x y)) ctx
  | qproj1 (inComp : Bool) (s : Nat) (z p : Var) (ctx : ScopedVar → Int)
      (h : ctx (z, s) = ctx (p, s)) :
      IsStratifiedWithSC cfg inComp s (Formula.atom (Atomic.qproj1 z p)) ctx
  | qproj2 (inComp : Bool) (s : Nat) (z p : Var) (ctx : ScopedVar → Int)
      (h : ctx (z, s) = ctx (p, s)) :
      IsStratifiedWithSC cfg inComp s (Formula.atom (Atomic.qproj2 z p)) ctx
  | app (inComp : Bool) (s : Nat) (z u v : Var) (ctx : ScopedVar → Int)
      (h1 : ctx (z, s) = ctx (v, s)) (h2 : ctx (u, s) ≤ ctx (v, s) + 1) :
      IsStratifiedWithSC cfg inComp s (Formula.atom (Atomic.app z u v)) ctx
  | lam (inComp : Bool) (s : Nat) (z x t : Var) (ctx : ScopedVar → Int)
      (h1 : ctx (t, s) = ctx (x, s)) (h2 : ctx (z, s) ≤ ctx (x, s) + 1) :
      IsStratifiedWithSC cfg inComp s (Formula.atom (Atomic.lam z x t)) ctx
  | neg (inComp : Bool) (s : Nat) (f : Formula) (ctx : ScopedVar → Int)
      (h : IsStratifiedWithSC cfg inComp s f ctx) :
      IsStratifiedWithSC cfg inComp s (Formula.neg f) ctx
  | conj (inComp : Bool) (s : Nat) (f g : Formula) (ctx : ScopedVar → Int)
      (hf : IsStratifiedWithSC cfg inComp s f ctx)
      (hg : IsStratifiedWithSC cfg inComp s g ctx) :
      IsStratifiedWithSC cfg inComp s (Formula.conj f g) ctx
  | disj (inComp : Bool) (s : Nat) (f g : Formula) (ctx : ScopedVar → Int)
      (hf : IsStratifiedWithSC cfg inComp s f ctx)
      (hg : IsStratifiedWithSC cfg inComp s g ctx) :
      IsStratifiedWithSC cfg inComp s (Formula.disj f g) ctx
  | impl (inComp : Bool) (s : Nat) (f g : Formula) (ctx : ScopedVar → Int)
      (hf : IsStratifiedWithSC cfg inComp s f ctx)
      (hg : IsStratifiedWithSC cfg inComp s g ctx) :
      IsStratifiedWithSC cfg inComp s (Formula.impl f g) ctx
  | univ (inComp : Bool) (s n : Nat) (name : String) (f : Formula) (ctx : ScopedVar → Int)
      (h : IsStratifiedWithSC cfg inComp n f ctx) :
      IsStratifiedWithSC cfg inComp s (Formula.univ n name f) ctx
  | exist (inComp : Bool) (s n : Nat) (name : String) (f : Formula) (ctx : ScopedVar → Int)
      (h : IsStratifiedWithSC cfg inComp n f ctx) :
      IsStratifiedWithSC cfg inComp s (Formula.exist n name f) ctx
  | comp (inComp : Bool) (s n : Nat) (name : String) (f : Formula) (ctx : ScopedVar → Int)
      (h : IsStratifiedWithSC cfg true n f ctx) :
      IsStratifiedWithSC cfg inComp s (Formula.comp n name f) ctx

/-- Pure Quine weak stratification (strict mode: no SC exemptions). -/
inductive IsStratifiedAux : Nat → Formula → (ScopedVar → Int) → Prop where
  | lt (s : Nat) (x y : Var) (ctx : ScopedVar → Int)
      (h : ctx (x, s) ≤ ctx (y, s) - 1) : IsStratifiedAux s (Formula.atom (Atomic.lt x y)) ctx
  | eq (s : Nat) (x y : Var) (ctx : ScopedVar → Int)
      (h : ctx (x, s) = ctx (y, s)) : IsStratifiedAux s (Formula.atom (Atomic.eq x y)) ctx
  | mem (s : Nat) (x y : Var) (ctx : ScopedVar → Int)
      (h : ctx (y, s) = ctx (x, s) + 1) : IsStratifiedAux s (Formula.atom (Atomic.mem x y)) ctx
  | qpair (s : Nat) (p x y : Var) (ctx : ScopedVar → Int)
      (h1 : ctx (p, s) = ctx (x, s)) (h2 : ctx (p, s) = ctx (y, s)) : IsStratifiedAux s (Formula.atom (Atomic.qpair p x y)) ctx
  | qproj1 (s : Nat) (z p : Var) (ctx : ScopedVar → Int)
      (h : ctx (z, s) = ctx (p, s)) : IsStratifiedAux s (Formula.atom (Atomic.qproj1 z p)) ctx
  | qproj2 (s : Nat) (z p : Var) (ctx : ScopedVar → Int)
      (h : ctx (z, s) = ctx (p, s)) : IsStratifiedAux s (Formula.atom (Atomic.qproj2 z p)) ctx
  | app (s : Nat) (z u v : Var) (ctx : ScopedVar → Int)
      (h1 : ctx (z, s) = ctx (v, s)) (h2 : ctx (u, s) ≤ ctx (v, s) + 1) : IsStratifiedAux s (Formula.atom (Atomic.app z u v)) ctx
  | lam (s : Nat) (z x t : Var) (ctx : ScopedVar → Int)
      (h1 : ctx (t, s) = ctx (x, s)) (h2 : ctx (z, s) ≤ ctx (x, s) + 1) : IsStratifiedAux s (Formula.atom (Atomic.lam z x t)) ctx
  | neg (s : Nat) (f : Formula) (ctx : ScopedVar → Int)
      (h : IsStratifiedAux s f ctx) : IsStratifiedAux s (Formula.neg f) ctx
  | conj (s : Nat) (f g : Formula) (ctx : ScopedVar → Int)
      (hf : IsStratifiedAux s f ctx) (hg : IsStratifiedAux s g ctx) : IsStratifiedAux s (Formula.conj f g) ctx
  | disj (s : Nat) (f g : Formula) (ctx : ScopedVar → Int)
      (hf : IsStratifiedAux s f ctx) (hg : IsStratifiedAux s g ctx) : IsStratifiedAux s (Formula.disj f g) ctx
  | impl (s : Nat) (f g : Formula) (ctx : ScopedVar → Int)
      (hf : IsStratifiedAux s f ctx) (hg : IsStratifiedAux s g ctx) : IsStratifiedAux s (Formula.impl f g) ctx
  | univ (s n : Nat) (name : String) (f : Formula) (ctx : ScopedVar → Int)
      (h : IsStratifiedAux n f ctx) : IsStratifiedAux s (Formula.univ n name f) ctx
  | exist (s n : Nat) (name : String) (f : Formula) (ctx : ScopedVar → Int)
      (h : IsStratifiedAux n f ctx) : IsStratifiedAux s (Formula.exist n name f) ctx
  | comp (s n : Nat) (name : String) (f : Formula) (ctx : ScopedVar → Int)
      (h : IsStratifiedAux n f ctx) : IsStratifiedAux s (Formula.comp n name f) ctx

def IsStratified (f : Formula) (ctx : ScopedVar → Int) : Prop :=
  IsStratifiedAux 0 f ctx

theorem isSCNeutralized_strict (inComp : Bool) (x y : Var) :
    isSCNeutralized EvalConfig.strict inComp x y = false := by
  simp [isSCNeutralized, EvalConfig.strict]

theorem isStratifiedWithSC_strict_iff (inComp : Bool) (s : Nat) (f : Formula) (ctx : ScopedVar → Int) :
    IsStratifiedWithSC EvalConfig.strict inComp s f ctx ↔ IsStratifiedAux s f ctx := by
  constructor
  · intro h
    induction h with
    | lt _ s x y ctx h => exact IsStratifiedAux.lt s x y ctx h
    | eq _ s x y ctx h => exact IsStratifiedAux.eq s x y ctx h
    | mem ic s x y ctx h =>
        rcases h with hsc | heq
        · rw [isSCNeutralized_strict] at hsc; contradiction
        · exact IsStratifiedAux.mem s x y ctx heq
    | qpair _ s p x y ctx h1 h2 => exact IsStratifiedAux.qpair s p x y ctx h1 h2
    | qproj1 _ s z p ctx h => exact IsStratifiedAux.qproj1 s z p ctx h
    | qproj2 _ s z p ctx h => exact IsStratifiedAux.qproj2 s z p ctx h
    | app _ s z u v ctx h1 h2 => exact IsStratifiedAux.app s z u v ctx h1 h2
    | lam _ s z x t ctx h1 h2 => exact IsStratifiedAux.lam s z x t ctx h1 h2
    | neg _ s f ctx _ ih => exact IsStratifiedAux.neg s f ctx ih
    | conj _ s f g ctx _ _ ihf ihg => exact IsStratifiedAux.conj s f g ctx ihf ihg
    | disj _ s f g ctx _ _ ihf ihg => exact IsStratifiedAux.disj s f g ctx ihf ihg
    | impl _ s f g ctx _ _ ihf ihg => exact IsStratifiedAux.impl s f g ctx ihf ihg
    | univ _ s n name f ctx _ ih => exact IsStratifiedAux.univ s n name f ctx ih
    | exist _ s n name f ctx _ ih => exact IsStratifiedAux.exist s n name f ctx ih
    | comp _ s n name f ctx _ ih => exact IsStratifiedAux.comp s n name f ctx ih
  · intro h
    induction h generalizing inComp with
    | lt s x y ctx h => exact IsStratifiedWithSC.lt inComp s x y ctx h
    | eq s x y ctx h => exact IsStratifiedWithSC.eq inComp s x y ctx h
    | mem s x y ctx h => exact IsStratifiedWithSC.mem inComp s x y ctx (Or.inr h)
    | qpair s p x y ctx h1 h2 => exact IsStratifiedWithSC.qpair inComp s p x y ctx h1 h2
    | qproj1 s z p ctx h => exact IsStratifiedWithSC.qproj1 inComp s z p ctx h
    | qproj2 s z p ctx h => exact IsStratifiedWithSC.qproj2 inComp s z p ctx h
    | app s z u v ctx h1 h2 => exact IsStratifiedWithSC.app inComp s z u v ctx h1 h2
    | lam s z x t ctx h1 h2 => exact IsStratifiedWithSC.lam inComp s z x t ctx h1 h2
    | neg s f ctx _ ih => exact IsStratifiedWithSC.neg inComp s f ctx (ih inComp)
    | conj s f g ctx _ _ ihf ihg => exact IsStratifiedWithSC.conj inComp s f g ctx (ihf inComp) (ihg inComp)
    | disj s f g ctx _ _ ihf ihg => exact IsStratifiedWithSC.disj inComp s f g ctx (ihf inComp) (ihg inComp)
    | impl s f g ctx _ _ ihf ihg => exact IsStratifiedWithSC.impl inComp s f g ctx (ihf inComp) (ihg inComp)
    | univ s n name f ctx _ ih => exact IsStratifiedWithSC.univ inComp s n name f ctx (ih inComp)
    | exist s n name f ctx _ ih => exact IsStratifiedWithSC.exist inComp s n name f ctx (ih inComp)
    | comp s n name f ctx _ ih => exact IsStratifiedWithSC.comp inComp s n name f ctx (ih true)

--------------------------------------------------------------------------------
-- 1. GRAPH <-> SYNTAX EQUIVALENCE (BOTH DIRECTIONS)
--------------------------------------------------------------------------------

theorem buildEdges_append (cs1 cs2 : List Constraint) :
    buildEdges (cs1 ++ cs2) = buildEdges cs1 ++ buildEdges cs2 := by
  induction cs1 with
  | nil => rfl
  | cons c cs ih =>
    simp [buildEdges]
    split <;> simp [ih]

theorem satisfies_append_iff {d : ScopedVar → Int} {E1 E2 : List Edge} :
    SatisfiesGraph d (E1 ++ E2) ↔ SatisfiesGraph d E1 ∧ SatisfiesGraph d E2 := by
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_append_left E2 he),
           fun e he => h e (List.mem_append_right E1 he)⟩
  · rintro ⟨h1, h2⟩ e he
    rcases List.mem_append.mp he with h | h
    · exact h1 e h
    · exact h2 e h

/-- Graph satisfiability implies syntactic weak stratification (with SC config). -/
theorem stratifiedWithSC_of_satisfies (cfg : EvalConfig) (inComp : Bool) (s : Nat) (f : Formula) (ctx : ScopedVar → Int)
    (h_sat : SatisfiesGraph ctx (buildEdges (extractConstraintsWithSC cfg inComp s f))) :
    IsStratifiedWithSC cfg inComp s f ctx := by
  induction f generalizing s inComp with
  | atom a =>
    cases a with
    | lt x y =>
      have h1 := h_sat { src := (y, s), dst := (x, s), weight := -1 } (by simp [extractConstraintsWithSC, buildEdges])
      unfold SatisfiesEdge at h1; dsimp at h1
      exact IsStratifiedWithSC.lt inComp s x y ctx (by omega)
    | eq x y =>
      have h1 := h_sat { src := (x, s), dst := (y, s), weight := 0 } (by simp [extractConstraintsWithSC, buildEdges])
      have h2 := h_sat { src := (y, s), dst := (x, s), weight := 0 } (by simp [extractConstraintsWithSC, buildEdges])
      unfold SatisfiesEdge at h1 h2; dsimp at h1 h2
      exact IsStratifiedWithSC.eq inComp s x y ctx (by omega)
    | mem x y =>
      by_cases hsc : isSCNeutralized cfg inComp x y = true
      · exact IsStratifiedWithSC.mem inComp s x y ctx (Or.inl hsc)
      · have hsc_f : isSCNeutralized cfg inComp x y = false := by
          cases h : isSCNeutralized cfg inComp x y
          · rfl
          · exact absurd h hsc
        have h1 := h_sat { src := (x, s), dst := (y, s), weight := 1 } (by simp [extractConstraintsWithSC, hsc_f, buildEdges])
        have h2 := h_sat { src := (y, s), dst := (x, s), weight := -1 } (by simp [extractConstraintsWithSC, hsc_f, buildEdges])
        unfold SatisfiesEdge at h1 h2; dsimp at h1 h2
        exact IsStratifiedWithSC.mem inComp s x y ctx (Or.inr (by omega))
    | qpair p x y =>
      have h1 := h_sat { src := (p, s), dst := (x, s), weight := 0 } (by simp [extractConstraintsWithSC, buildEdges])
      have h2 := h_sat { src := (x, s), dst := (p, s), weight := 0 } (by simp [extractConstraintsWithSC, buildEdges])
      have h3 := h_sat { src := (p, s), dst := (y, s), weight := 0 } (by simp [extractConstraintsWithSC, buildEdges])
      have h4 := h_sat { src := (y, s), dst := (p, s), weight := 0 } (by simp [extractConstraintsWithSC, buildEdges])
      unfold SatisfiesEdge at h1 h2 h3 h4; dsimp at h1 h2 h3 h4
      exact IsStratifiedWithSC.qpair inComp s p x y ctx (by omega) (by omega)
    | qproj1 z p =>
      have h1 := h_sat { src := (z, s), dst := (p, s), weight := 0 } (by simp [extractConstraintsWithSC, buildEdges])
      have h2 := h_sat { src := (p, s), dst := (z, s), weight := 0 } (by simp [extractConstraintsWithSC, buildEdges])
      unfold SatisfiesEdge at h1 h2; dsimp at h1 h2
      exact IsStratifiedWithSC.qproj1 inComp s z p ctx (by omega)
    | qproj2 z p =>
      have h1 := h_sat { src := (z, s), dst := (p, s), weight := 0 } (by simp [extractConstraintsWithSC, buildEdges])
      have h2 := h_sat { src := (p, s), dst := (z, s), weight := 0 } (by simp [extractConstraintsWithSC, buildEdges])
      unfold SatisfiesEdge at h1 h2; dsimp at h1 h2
      exact IsStratifiedWithSC.qproj2 inComp s z p ctx (by omega)
    | app z u v =>
      have h1 := h_sat { src := (v, s), dst := (z, s), weight := 0 } (by simp [extractConstraintsWithSC, buildEdges])
      have h2 := h_sat { src := (z, s), dst := (v, s), weight := 0 } (by simp [extractConstraintsWithSC, buildEdges])
      have h3 := h_sat { src := (v, s), dst := (u, s), weight := 1 } (by simp [extractConstraintsWithSC, buildEdges])
      unfold SatisfiesEdge at h1 h2 h3; dsimp at h1 h2 h3
      exact IsStratifiedWithSC.app inComp s z u v ctx (by omega) (by omega)
    | lam z x t =>
      have h1 := h_sat { src := (x, s), dst := (t, s), weight := 0 } (by simp [extractConstraintsWithSC, buildEdges])
      have h2 := h_sat { src := (t, s), dst := (x, s), weight := 0 } (by simp [extractConstraintsWithSC, buildEdges])
      have h3 := h_sat { src := (x, s), dst := (z, s), weight := 1 } (by simp [extractConstraintsWithSC, buildEdges])
      unfold SatisfiesEdge at h1 h2 h3; dsimp at h1 h2 h3
      exact IsStratifiedWithSC.lam inComp s z x t ctx (by omega) (by omega)
  | neg p ih =>
    exact IsStratifiedWithSC.neg inComp s p ctx (ih inComp s h_sat)
  | conj p q ihp ihq =>
    simp only [extractConstraintsWithSC, buildEdges_append, satisfies_append_iff] at h_sat
    exact IsStratifiedWithSC.conj inComp s p q ctx (ihp inComp s h_sat.1) (ihq inComp s h_sat.2)
  | disj p q ihp ihq =>
    simp only [extractConstraintsWithSC, buildEdges_append, satisfies_append_iff] at h_sat
    exact IsStratifiedWithSC.disj inComp s p q ctx (ihp inComp s h_sat.1) (ihq inComp s h_sat.2)
  | impl p q ihp ihq =>
    simp only [extractConstraintsWithSC, buildEdges_append, satisfies_append_iff] at h_sat
    exact IsStratifiedWithSC.impl inComp s p q ctx (ihp inComp s h_sat.1) (ihq inComp s h_sat.2)
  | univ n name p ih =>
    exact IsStratifiedWithSC.univ inComp s n name p ctx (ih inComp n h_sat)
  | exist n name p ih =>
    exact IsStratifiedWithSC.exist inComp s n name p ctx (ih inComp n h_sat)
  | comp n name p ih =>
    exact IsStratifiedWithSC.comp inComp s n name p ctx (ih true n h_sat)

/-- Converse (for completeness): syntactic weak stratification implies graph satisfiability. -/
theorem satisfies_of_stratifiedWithSC (cfg : EvalConfig) (inComp : Bool) (s : Nat) (f : Formula) (ctx : ScopedVar → Int)
    (h_strat : IsStratifiedWithSC cfg inComp s f ctx) :
    SatisfiesGraph ctx (buildEdges (extractConstraintsWithSC cfg inComp s f)) := by
  induction h_strat with
  | lt _ s x y ctx h =>
    intro e he
    simp [extractConstraintsWithSC, buildEdges] at he
    subst he; unfold SatisfiesEdge; dsimp; omega
  | eq _ s x y ctx h =>
    intro e he
    simp [extractConstraintsWithSC, buildEdges] at he
    rcases he with rfl | rfl <;> (unfold SatisfiesEdge; dsimp; omega)
  | mem ic s x y ctx h =>
    intro e he
    by_cases hsc : isSCNeutralized cfg ic x y = true
    · simp [extractConstraintsWithSC, hsc, buildEdges] at he
    · have hsc_f : isSCNeutralized cfg ic x y = false := by
        cases h0 : isSCNeutralized cfg ic x y
        · rfl
        · exact absurd h0 hsc
      rcases h with hsc_t | heq
      · exact absurd hsc_t hsc
      · simp [extractConstraintsWithSC, hsc_f, buildEdges] at he
        rcases he with rfl | rfl <;> (unfold SatisfiesEdge; dsimp; omega)
  | qpair _ s p x y ctx h1 h2 =>
    intro e he
    simp [extractConstraintsWithSC, buildEdges] at he
    rcases he with rfl | rfl | rfl | rfl <;> (unfold SatisfiesEdge; dsimp; omega)
  | qproj1 _ s z p ctx h =>
    intro e he
    simp [extractConstraintsWithSC, buildEdges] at he
    rcases he with rfl | rfl <;> (unfold SatisfiesEdge; dsimp; omega)
  | qproj2 _ s z p ctx h =>
    intro e he
    simp [extractConstraintsWithSC, buildEdges] at he
    rcases he with rfl | rfl <;> (unfold SatisfiesEdge; dsimp; omega)
  | app _ s z u v ctx h1 h2 =>
    intro e he
    simp [extractConstraintsWithSC, buildEdges] at he
    rcases he with rfl | rfl | rfl <;> (unfold SatisfiesEdge; dsimp; omega)
  | lam _ s z x t ctx h1 h2 =>
    intro e he
    simp [extractConstraintsWithSC, buildEdges] at he
    rcases he with rfl | rfl | rfl <;> (unfold SatisfiesEdge; dsimp; omega)
  | neg _ _ _ _ _ ih => exact ih
  | conj _ _ _ _ _ _ _ ihf ihg =>
    simp only [extractConstraintsWithSC, buildEdges_append, satisfies_append_iff]
    exact ⟨ihf, ihg⟩
  | disj _ _ _ _ _ _ _ ihf ihg =>
    simp only [extractConstraintsWithSC, buildEdges_append, satisfies_append_iff]
    exact ⟨ihf, ihg⟩
  | impl _ _ _ _ _ _ _ ihf ihg =>
    simp only [extractConstraintsWithSC, buildEdges_append, satisfies_append_iff]
    exact ⟨ihf, ihg⟩
  | univ _ _ _ _ _ _ _ ih => exact ih
  | exist _ _ _ _ _ _ _ ih => exact ih
  | comp _ _ _ _ _ _ _ ih => exact ih

--------------------------------------------------------------------------------
-- 2. SOUNDNESS OF TOTAL WITNESS & NEGATIVE CYCLE CHECKERS
--------------------------------------------------------------------------------

theorem verifyWitness_sound (w : StratificationWitness) (edges : List Edge)
    (h : verifyWitness w edges = true) :
    SatisfiesGraph (lookupWitness w) edges := by
  intro e he
  unfold verifyWitness verifyGraph at h
  have h_edge : verifyEdge (lookupWitness w) e = true := List.all_eq_true.mp h e he
  unfold verifyEdge at h_edge
  unfold SatisfiesEdge
  exact of_decide_eq_true h_edge

private def pathOfEdgeChain (graphEdges : List Edge) (curr target : ScopedVar) :
    (cyc : List Edge) →
    (h_sub : ∀ e ∈ cyc, e ∈ graphEdges) →
    (h_chain : isEdgeChainFrom curr target cyc = true) →
    { p : Path graphEdges curr target // pathWeight p = edgeWeightSum cyc }
  | [], _, h_chain =>
    have heq : curr = target := eq_of_beq (by simpa [isEdgeChainFrom] using h_chain)
    ⟨heq ▸ Path.nil curr, by cases heq; rfl⟩
  | e :: es, h_sub, h_chain =>
    have h_and : (e.src == curr) = true ∧ isEdgeChainFrom e.dst target es = true := by
      simpa [isEdgeChainFrom, Bool.and_eq_true] using h_chain
    have h_src : e.src = curr := eq_of_beq h_and.1
    have h_in : e ∈ graphEdges := h_sub e (List.Mem.head _)
    have h_sub_tl : ∀ e' ∈ es, e' ∈ graphEdges := fun e' he' => h_sub e' (List.Mem.tail _ he')
    let ⟨p_tl, hp_tl⟩ := pathOfEdgeChain graphEdges e.dst target es h_sub_tl h_and.2
    ⟨h_src ▸ Path.cons e h_in p_tl, by
      cases h_src
      simp [pathWeight, edgeWeightSum, hp_tl]⟩

theorem verifyNegativeCycle_sound (cyc graphEdges : List Edge)
    (h : verifyNegativeCycle cyc graphEdges = true) :
    Nonempty (NegativeCycle graphEdges) := by
  cases cyc with
  | nil => simp [verifyNegativeCycle] at h
  | cons e0 rest =>
    unfold verifyNegativeCycle at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨h_all_in, h_chain⟩, h_neg_dec⟩
    have h_sub : ∀ e ∈ (e0 :: rest), e ∈ graphEdges := by
      intro e he
      have h_cont : graphEdges.contains e = true := List.all_eq_true.mp h_all_in e he
      exact List.contains_iff_mem.mp h_cont
    have h_neg : edgeWeightSum (e0 :: rest) < 0 := of_decide_eq_true h_neg_dec
    let ⟨p, hp⟩ := pathOfEdgeChain graphEdges e0.src e0.src (e0 :: rest) h_sub h_chain
    exact ⟨{ u := e0.src, cycle := p, is_negative := by rw [hp]; exact h_neg }⟩

--------------------------------------------------------------------------------
-- 3. MASTER SOUNDNESS & COMPLETENESS THEOREMS FOR THE LIVE ENGINE
--------------------------------------------------------------------------------

/--
**MASTER SOUNDNESS THEOREM (SC-Parameterized):**
If `checkStratCertified cfg f` returns `StratCert.valid w`, then `lookupWitness w`
is a mathematically sound weak stratification assignment for `f` under `cfg`.
-/
theorem certified_stratification_sound (cfg : EvalConfig) (f : Formula) (w : StratificationWitness)
    (h : checkStratCertified cfg f = StratCert.valid w) :
    IsStratifiedWithSC cfg false 0 f (lookupWitness w) := by
  dsimp [checkStratCertified] at h
  cases h_eval : evaluateClausePartitioned (getFormulaVars f) (extractConstraintsWithSC cfg false 0 f) with
  | success w' =>
      rw [h_eval] at h
      dsimp at h
      split at h
      · next h_ver =>
          injection h with hw
          subst hw
          exact stratifiedWithSC_of_satisfies cfg false 0 f (lookupWitness w')
            (verifyWitness_sound w' _ h_ver)
      · exact stratifiedWithSC_of_satisfies cfg false 0 f (lookupWitness w)
          (verifyWitness_sound w _ (NfValidate.TotalCertification.solveBellmanFordFallback_valid _ w h))
  | failure c cyc =>
      rw [h_eval] at h
      dsimp at h
      split at h
      · contradiction
      · exact stratifiedWithSC_of_satisfies cfg false 0 f (lookupWitness w)
          (verifyWitness_sound w _ (NfValidate.TotalCertification.solveBellmanFordFallback_valid _ w h))

/--
**MASTER STRICT SOUNDNESS THEOREM (Pure Quine NF):**
In strict mode (`EvalConfig.strict`), a certified witness proves pure `IsStratified f`.
-/
theorem certified_strict_sound (f : Formula) (w : StratificationWitness)
    (h : checkStratCertified EvalConfig.strict f = StratCert.valid w) :
    IsStratified f (lookupWitness w) := by
  exact (isStratifiedWithSC_strict_iff false 0 f (lookupWitness w)).mp
    (certified_stratification_sound EvalConfig.strict f w h)

/--
**MASTER COMPLETENESS THEOREM (Refutation / Negative Cycle):**
If `checkStratCertified cfg f` returns `StratCert.invalid cyc`, then **no**
stratification assignment `ctx` can possibly exist for `f` under `cfg`.
-/
theorem certified_stratification_complete (cfg : EvalConfig) (f : Formula) (cyc : List Edge)
    (h : checkStratCertified cfg f = StratCert.invalid cyc) :
    ¬ ∃ ctx, IsStratifiedWithSC cfg false 0 f ctx := by
  dsimp [checkStratCertified] at h
  cases h_eval : evaluateClausePartitioned (getFormulaVars f) (extractConstraintsWithSC cfg false 0 f) with
  | success w' =>
      rw [h_eval] at h
      dsimp at h
      split at h
      · contradiction
      · have h_ver := NfValidate.TotalCertification.solveBellmanFordFallback_invalid _ cyc h
        rcases verifyNegativeCycle_sound cyc _ h_ver with ⟨nc⟩
        rintro ⟨ctx, h_strat⟩
        exact no_valid_context_for_negative_cycle nc ctx
          (satisfies_of_stratifiedWithSC cfg false 0 f ctx h_strat)
  | failure c cyc' =>
      rw [h_eval] at h
      dsimp at h
      split at h
      · next h_ver =>
          injection h with hcyc
          subst hcyc
          rcases verifyNegativeCycle_sound cyc' _ h_ver with ⟨nc⟩
          rintro ⟨ctx, h_strat⟩
          exact no_valid_context_for_negative_cycle nc ctx
            (satisfies_of_stratifiedWithSC cfg false 0 f ctx h_strat)
      · have h_ver := NfValidate.TotalCertification.solveBellmanFordFallback_invalid _ cyc h
        rcases verifyNegativeCycle_sound cyc _ h_ver with ⟨nc⟩
        rintro ⟨ctx, h_strat⟩
        exact no_valid_context_for_negative_cycle nc ctx
          (satisfies_of_stratifiedWithSC cfg false 0 f ctx h_strat)

/-- **MASTER STRICT COMPLETENESS THEOREM (Pure Quine NF).** -/
theorem certified_strict_complete (f : Formula) (cyc : List Edge)
    (h : checkStratCertified EvalConfig.strict f = StratCert.invalid cyc) :
    ¬ ∃ ctx, IsStratified f ctx := by
  rintro ⟨ctx, h_strat⟩
  have h_sc := (isStratifiedWithSC_strict_iff false 0 f ctx).mpr h_strat
  exact certified_stratification_complete EvalConfig.strict f cyc h ⟨ctx, h_sc⟩

/--
**MASTER TOTAL CERTIFICATION THEOREM:**
Every formula under every `EvalConfig` yields either a machine-checked valid witness
or a machine-checked negative-cycle refutation (no `uncertified` escape hatch).
-/
theorem certified_stratification_total (cfg : EvalConfig) (f : Formula) :
    (∃ w, checkStratCertified cfg f = StratCert.valid w ∧ IsStratifiedWithSC cfg false 0 f (lookupWitness w)) ∨
    (∃ cyc, checkStratCertified cfg f = StratCert.invalid cyc ∧ ¬ ∃ ctx, IsStratifiedWithSC cfg false 0 f ctx) := by
  cases h : checkStratCertified cfg f with
  | valid w =>
      exact Or.inl ⟨w, rfl, certified_stratification_sound cfg f w h⟩
  | invalid cyc =>
      exact Or.inr ⟨cyc, rfl, certified_stratification_complete cfg f cyc h⟩

/-- Constructive decidability of weak stratification (zero `Classical.choice` for fallback). -/
theorem stratification_decidable_with_sc (cfg : EvalConfig) (f : Formula) :
    (∃ ctx, IsStratifiedWithSC cfg false 0 f ctx) ∨ (¬ ∃ ctx, IsStratifiedWithSC cfg false 0 f ctx) := by
  rcases certified_stratification_total cfg f with ⟨w, _, hw⟩ | ⟨_, _, hno⟩
  · exact Or.inl ⟨lookupWitness w, hw⟩
  · exact Or.inr hno

/-- Backwards-compatible alias for `evaluateStratification` soundness. -/
theorem stratification_sound (f : Formula) (w : StratificationWitness)
    (h_eval : evaluateStratification f = StratificationResult.success w) :
    IsStratified f (lookupWitness w) := by
  unfold evaluateStratification evaluateFormulaWithConfig at h_eval
  cases h_cert : checkStratCertified EvalConfig.strict f with
  | valid w' =>
      rw [h_cert] at h_eval
      injection h_eval with hw
      subst hw
      exact certified_strict_sound f w' h_cert
  | invalid _ => rw [h_cert] at h_eval; contradiction

/-- Backwards-compatible soundness bridge for `checkStrat` (used by `seq-embed`). -/
theorem checkStrat_sound (f : Formula) (w : StratificationWitness)
    (h : checkStrat f = some w) :
    IsStratified f (lookupWitness w) := by
  unfold checkStrat checkStratWithConfig at h
  cases h_cert : checkStratCertified EvalConfig.strict f with
  | valid w' =>
      rw [h_cert] at h
      injection h with hw
      subst hw
      exact certified_strict_sound f w' h_cert
  | invalid _ => rw [h_cert] at h; contradiction
