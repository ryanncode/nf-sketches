import UntypedComb.Core
import UntypedComb.DAG
import UntypedComb.MCM
import UntypedComb.Reduction

/-!
# UntypedComb.Realizability — Bounded-Pole Interactive Realizability

Implements an executable and constructively verified bounded-pole realizability
layer over untyped combinators (`Comb`), paired 1-to-1 with `monist-comb`'s
`realizability.rs`.

Rather than forcing untyped self-referential terms into a static termination-checked
type system, specifications are expressed via:
- A bounded **Pole** `PoleConfig` (step budget derived from exact Karp MCM
  `computeKIterationLimit` and Strongly Cantorian depth `scDepth`).
- Open-term **Counter-Environments** (`CounterEnv`) coupled around a target term `t`.
- Orthogonality tests (`satisfiesCounterEnv`, `realizesOrthogonality`) checking
  whether the coupled execution lands in `PoleOutcome.convergedNormalForm`.
-/

namespace UntypedComb

/-- Resource-bounded pole specification (1-to-1 parity with Rust `PoleConfig`). -/
structure PoleConfig where
  maxSteps : Nat
  scDepth : Nat := 0
  deriving Repr, BEq, DecidableEq

/-- Dynamic step limit mirroring Buss's Σ_1^b SC depth shift in `monist-comb`. -/
def PoleConfig.effectiveLimit (cfg : PoleConfig) : Nat :=
  if cfg.scDepth > 0 then
    cfg.maxSteps >>> (min cfg.scDepth 31)
  else
    cfg.maxSteps

/-- Constructs a bounded pole directly from a compiled DAG's exact Karp MCM limit. -/
def PoleConfig.fromDAG (d : DAG) (scDepth : Nat := 0) : PoleConfig :=
  { maxSteps := computeKIterationLimit d, scDepth := scDepth }

/-- Convergence / halt classification (1-to-1 parity with Rust `PoleOutcome`). -/
inductive PoleOutcome where
  | convergedNormalForm (steps : Nat)
  | stepBudgetExceeded (steps : Nat) (remainingRedexes : Nat)
  | scCutExceeded (steps : Nat) (scDepth : Nat)
  | negativeCycleRegress
  | resourceExhausted
  deriving Repr, BEq, DecidableEq

def PoleOutcome.inPole : PoleOutcome → Bool
  | PoleOutcome.convergedNormalForm _ => true
  | _ => false

/-- Counter-environment (evaluation context / test harness) coupled to an untyped term. -/
inductive CounterEnv where
  | idEnv
  | applyArg (arg : Comb)
  | discardConst (witness : Comb)
  | seq (outer inner : CounterEnv)
  deriving Repr, BEq, DecidableEq

def applyCounterEnv : CounterEnv → Comb → Comb
  | CounterEnv.idEnv, t => t
  | CounterEnv.applyArg arg, t => Comb.app t arg
  | CounterEnv.discardConst witness, t => Comb.app (Comb.app Comb.K witness) t
  | CounterEnv.seq outer inner, t => applyCounterEnv outer (applyCounterEnv inner t)

/-- Total fuel-bounded reduction into the pole (zero `partial`, fully canonical). -/
def evalFuel : Nat → Nat → Nat → Comb → PoleOutcome × Comb
  | 0, steps, scDepth, t =>
      match reduceStep t with
      | none => (PoleOutcome.convergedNormalForm steps, t)
      | some _ =>
          if scDepth > 0 then
            (PoleOutcome.scCutExceeded steps scDepth, t)
          else
            (PoleOutcome.stepBudgetExceeded steps 1, t)
  | fuel + 1, steps, scDepth, t =>
      match reduceStep t with
      | none => (PoleOutcome.convergedNormalForm steps, t)
      | some t' => evalFuel fuel (steps + 1) scDepth t'

/--
Evaluates an untyped term `t` coupled with counter-environment `env` inside the
bounded pole `cfg`. A zero `maxSteps` budget (e.g., from a negative Karp MCM cycle)
immediately reports `PoleOutcome.negativeCycleRegress`.
-/
def evalInPole (cfg : PoleConfig) (t : Comb) (env : CounterEnv := .idEnv) : PoleOutcome × Comb :=
  let coupled := applyCounterEnv env t
  if cfg.maxSteps == 0 then
    (PoleOutcome.negativeCycleRegress, coupled)
  else
    evalFuel cfg.effectiveLimit 0 cfg.scDepth coupled

/-- Checks orthogonality `⟨t | env⟩ ∈ ⫫_cfg`. -/
def satisfiesCounterEnv (cfg : PoleConfig) (t : Comb) (env : CounterEnv) : Bool :=
  (evalInPole cfg t env).1.inPole

/-- Checks whether `t` realizes every counter-environment in behavioral test suite `tests`. -/
def realizesOrthogonality (cfg : PoleConfig) (t : Comb) (tests : List CounterEnv) : Bool :=
  tests.all (satisfiesCounterEnv cfg t)

--------------------------------------------------------------------------------
-- CONSTRUCTIVE ADEQUACY & MONOTONICITY THEOREMS (ZERO `Classical.choice`)
--------------------------------------------------------------------------------

/-- Any negative-MCM zero-budget pole rejects execution as `negativeCycleRegress`. -/
theorem negative_cycle_fails_pole (scDepth : Nat) (t : Comb) (env : CounterEnv) :
    (evalInPole { maxSteps := 0, scDepth := scDepth } t env).1 = PoleOutcome.negativeCycleRegress := by
  rfl

/-- Any normal form with non-zero pole budget converges in 0 steps under `idEnv`. -/
theorem normal_form_in_pole (cfg : PoleConfig) (t : Comb)
    (h_pos : cfg.maxSteps ≠ 0) (h_nf : reduceStep t = none) :
    (evalInPole cfg t .idEnv).1 = PoleOutcome.convergedNormalForm 0 := by
  unfold evalInPole
  have h_beq : (cfg.maxSteps == 0) = false := beq_false_of_ne h_pos
  simp only [applyCounterEnv, h_beq, Bool.false_eq_true, ↓reduceIte]
  cases h_eff : cfg.effectiveLimit with
  | zero => simp [evalFuel, h_nf]
  | succ f => simp [evalFuel, h_nf]

/--
Fuel monotonicity: once a term converges in `s` steps within fuel `f1`,
any larger fuel budget `f2 ≥ f1` preserves exact convergence in `s` steps.
-/
theorem evalFuel_monotone :
    ∀ (f1 f2 steps scDepth s : Nat) (t : Comb),
      f1 ≤ f2 →
      (evalFuel f1 steps scDepth t).1 = PoleOutcome.convergedNormalForm s →
      (evalFuel f2 steps scDepth t).1 = PoleOutcome.convergedNormalForm s
  | 0, f2, steps, scDepth, s, t, _, h_conv => by
      cases h_red : reduceStep t with
      | none =>
          simp only [evalFuel, h_red] at h_conv
          cases f2 with
          | zero => simpa [evalFuel, h_red] using h_conv
          | succ f2' => simpa [evalFuel, h_red] using h_conv
      | some t' =>
          simp only [evalFuel, h_red] at h_conv
          split at h_conv <;> cases h_conv
  | f1 + 1, 0, _, _, _, _, h_le, _ => by omega
  | f1 + 1, f2 + 1, steps, scDepth, s, t, h_le, h_conv => by
      cases h_red : reduceStep t with
      | none =>
          simpa [evalFuel, h_red] using h_conv
      | some t' =>
          simp only [evalFuel, h_red] at h_conv ⊢
          exact evalFuel_monotone f1 f2 (steps + 1) scDepth s t' (by omega) h_conv

/--
Interactive erasure adequacy: coupling ANY untyped term `t` (even a diverging
self-applicator) with a `discardConst witness` environment converges in 1 step
whenever `witness` is a normal form and `effectiveLimit ≥ 1`.
-/
theorem discard_env_always_converges (cfg : PoleConfig) (t witness : Comb)
    (h_pos : cfg.maxSteps ≠ 0)
    (h_eff : 1 ≤ cfg.effectiveLimit)
    (h_w_nf : reduceStep witness = none) :
    (evalInPole cfg t (.discardConst witness)).1 = PoleOutcome.convergedNormalForm 1 := by
  unfold evalInPole
  have h_beq : (cfg.maxSteps == 0) = false := beq_false_of_ne h_pos
  simp only [applyCounterEnv, h_beq, Bool.false_eq_true, ↓reduceIte]
  cases h_f : cfg.effectiveLimit with
  | zero => omega
  | succ f' =>
      simp only [evalFuel, reduceStep]
      cases f' with
      | zero => simp [evalFuel, h_w_nf]
      | succ f'' => simp [evalFuel, h_w_nf]

end UntypedComb
