import Init.Data.List.Basic
import Lean

import NfValidate
import UntypedComb.Core
import UntypedComb.Reduction

open Lean
namespace ITP

open Formula

abbrev Context := List (String × Formula)

structure Goal where
  ctx : Context
  target : Formula
  deriving Repr, BEq, ToJson, FromJson

abbrev ProofState := List Goal

def Tactic := ProofState → Except String ProofState

--------------------------------------------------------------------------------
-- HELPER FUNCTIONS: ALPHA-EQUIVALENCE, SUBSTITUTION, POSITIVE EQUALITIES
--------------------------------------------------------------------------------

/-- Structural alpha-equivalence ignoring binder display names and scope IDs. -/
def alphaEq : Formula → Formula → Bool
  | atom a1, atom a2 => a1 == a2
  | neg p1, neg p2 => alphaEq p1 p2
  | conj l1 r1, conj l2 r2 => alphaEq l1 l2 && alphaEq r1 r2
  | disj l1 r1, disj l2 r2 => alphaEq l1 l2 && alphaEq r1 r2
  | impl l1 r1, impl l2 r2 => alphaEq l1 l2 && alphaEq r1 r2
  | univ _ _ p1, univ _ _ p2 => alphaEq p1 p2
  | exist _ _ p1, exist _ _ p2 => alphaEq p1 p2
  | comp _ _ p1, comp _ _ p2 => alphaEq p1 p2
  | _, _ => false

def mapAtomicVars (f : Var → Var) : Atomic → Atomic
  | Atomic.lt x y => Atomic.lt (f x) (f y)
  | Atomic.eq x y => Atomic.eq (f x) (f y)
  | Atomic.mem x y => Atomic.mem (f x) (f y)
  | Atomic.qpair p x y => Atomic.qpair (f p) (f x) (f y)
  | Atomic.qproj1 z p => Atomic.qproj1 (f z) (f p)
  | Atomic.qproj2 z p => Atomic.qproj2 (f z) (f p)
  | Atomic.app z u v => Atomic.app (f z) (f u) (f v)
  | Atomic.lam z x t => Atomic.lam (f z) (f x) (f t)

def mapVars (f : Var → Var) : Formula → Formula
  | Formula.atom a => Formula.atom (mapAtomicVars f a)
  | Formula.neg p => Formula.neg (mapVars f p)
  | Formula.conj p q => Formula.conj (mapVars f p) (mapVars f q)
  | Formula.disj p q => Formula.disj (mapVars f p) (mapVars f q)
  | Formula.impl p q => Formula.impl (mapVars f p) (mapVars f q)
  | Formula.univ n s p => Formula.univ n s (mapVars f p)
  | Formula.exist n s p => Formula.exist n s (mapVars f p)
  | Formula.comp n s p => Formula.comp n s (mapVars f p)

/-- Substitutes De Bruijn index `targetBound` with `replacement` (opening a binder and shifting outer bound vars down). -/
def substBoundVar (targetBound : Nat) (replacement : Var) : Formula → Formula
  | atom a =>
      let f : Var → Var := fun v =>
        match v with
        | Var.bound idx =>
          if idx == targetBound then replacement
          else if idx > targetBound then Var.bound (idx - 1)
          else v
        | _ => v
      atom (mapAtomicVars f a)
  | neg p => neg (substBoundVar targetBound replacement p)
  | conj p q => conj (substBoundVar targetBound replacement p) (substBoundVar targetBound replacement q)
  | disj p q => disj (substBoundVar targetBound replacement p) (substBoundVar targetBound replacement q)
  | impl p q => impl (substBoundVar targetBound replacement p) (substBoundVar targetBound replacement q)
  | univ n v p => univ n v (substBoundVar (targetBound + 1) replacement p)
  | exist n v p => exist n v (substBoundVar (targetBound + 1) replacement p)
  | comp n v p => comp n v (substBoundVar (targetBound + 1) replacement p)

/-- Substitutes free/specific variable `x` with `y` across all 8 atomic constructors. -/
def substVar (x y : Var) : Formula → Formula :=
  mapVars (fun v => if v == x then y else v)

/--
Extracts ONLY top-level positive equality hypotheses (`a = b` and positive conjunctions).
Never extracts equalities from negations, disjunctions, implications, or membership atoms.
-/
def collectPositiveEqs : Formula → List (Var × Var)
  | atom (Atomic.eq a b) => [(a, b)]
  | conj p q => collectPositiveEqs p ++ collectPositiveEqs q
  | _ => []

private def positiveEqSCCs (ctx : Context) : List (List ScopedVar) :=
  let eqPairs := ctx.foldl (fun acc (_, f) => acc ++ collectPositiveEqs f) []
  let constraints : List Constraint := eqPairs.map fun (a, b) =>
    { v1 := (a, 0), v2 := (b, 0), diff := 0, directed := false }
  let vars := getVars constraints
  let edges := buildEdges constraints
  tarjanSCCZero vars edges

--------------------------------------------------------------------------------
-- CORE PROPOSITIONAL & QUANTIFIER DEDUCTION TACTICS
--------------------------------------------------------------------------------

def introTactic (name : String) : Tactic
  | [] => Except.error "No active goals."
  | g :: gs =>
    match g.target with
    | impl p q => Except.ok ({ g with ctx := (name, p) :: g.ctx, target := q } :: gs)
    | univ _ _ p =>
      let instantiated := substBoundVar 0 (Var.free name) p
      Except.ok ({ g with target := instantiated } :: gs)
    | _ => Except.error "intro: goal is not an implication or universal quantifier."

def exactTactic (name : String) : Tactic
  | [] => Except.error "No active goals."
  | g :: gs =>
    match g.ctx.find? (fun (n, _) => n == name) with
    | some (_, f) =>
      if alphaEq f g.target then Except.ok gs
      else Except.error s!"exact: hypothesis {name} does not match goal."
    | none => Except.error s!"exact: hypothesis {name} not found."

def applyTactic (name : String) : Tactic
  | [] => Except.error "No active goals."
  | g :: gs =>
    match g.ctx.find? (fun (n, _) => n == name) with
    | some (_, impl p q) =>
      if alphaEq q g.target then Except.ok ({ g with target := p } :: gs)
      else Except.error s!"apply: conclusion of {name} does not match goal."
    | some _ => Except.error s!"apply: hypothesis {name} is not an implication."
    | none => Except.error s!"apply: hypothesis {name} not found."

def splitTactic : Tactic
  | [] => Except.error "No active goals."
  | g :: gs =>
    match g.target with
    | conj p q => Except.ok ({ g with target := p } :: { g with target := q } :: gs)
    | _ => Except.error "split: goal is not a conjunction."

def leftTactic : Tactic
  | [] => Except.error "No active goals."
  | g :: gs =>
    match g.target with
    | disj p _ => Except.ok ({ g with target := p } :: gs)
    | _ => Except.error "left: goal is not a disjunction."

def rightTactic : Tactic
  | [] => Except.error "No active goals."
  | g :: gs =>
    match g.target with
    | disj _ q => Except.ok ({ g with target := q } :: gs)
    | _ => Except.error "right: goal is not a disjunction."

def destructTactic (name : String) (n1 n2 : String) : Tactic
  | [] => Except.error "No active goals."
  | g :: gs =>
    let name1 := if n1.isEmpty then s!"{name}_1" else n1
    let name2 := if n2.isEmpty then s!"{name}_2" else n2
    match g.ctx.find? (fun (n, _) => n == name) with
    | some (_, conj p q) =>
      let ctx' := g.ctx.filter (fun (n, _) => n != name)
      let ctx'' := (name1, p) :: (name2, q) :: ctx'
      Except.ok ({ g with ctx := ctx'' } :: gs)
    | some (_, disj p q) =>
      let ctx' := g.ctx.filter (fun (n, _) => n != name)
      let g1 := { g with ctx := (name1, p) :: ctx' }
      let g2 := { g with ctx := (name2, q) :: ctx' }
      Except.ok (g1 :: g2 :: gs)
    | some _ => Except.error s!"destruct: hypothesis {name} is not a conjunction or disjunction."
    | none => Except.error s!"destruct: hypothesis {name} not found."

def deferTactic : Tactic
  | [] => Except.error "No active goals."
  | g :: gs =>
    if gs.isEmpty then
      Except.error "Only one active goal."
    else
      Except.ok (gs ++ [g])

def focusHypTactic (name : String) : Tactic
  | [] => Except.error "No active goals."
  | g :: gs =>
    match g.ctx.find? (fun (n, _) => n == name) with
    | some hyp =>
      let ctx' := g.ctx.filter (fun (n, _) => n != name)
      Except.ok ({ g with ctx := hyp :: ctx' } :: gs)
    | none => Except.error s!"focus_hyp: hypothesis {name} not found."

def haveTactic (name : String) (f : Formula) : Tactic
  | [] => Except.error "No active goals."
  | g :: gs =>
    let g1 := { g with target := f }
    let g2 := { g with ctx := (name, f) :: g.ctx }
    Except.ok (g1 :: g2 :: gs)

/--
Topologically-gated cut tactic (1-to-1 parity with `monist-seq::tactic_cut`):
Rejects unstratifiable cut formulas with an Extensionality Collision; otherwise
adds `"Cut" : f` to prove the current target first, followed by subgoal `⊢ f`.
-/
def cutTacticWithConfig (cfg : EvalConfig) (f : Formula) : Tactic
  | [] => Except.error "No active goals."
  | g :: gs =>
    match checkStratCertified cfg f with
    | StratCert.invalid cyc =>
        let verts := match cyc with | [] => [] | e0 :: _ => cyc.map (·.src) ++ [e0.src]
        Except.error s!"Extensionality Collision! {formatDetailedCycle verts cyc}"
    | StratCert.valid _ =>
        let g1 := { g with target := f }
        let g2 := { g with ctx := ("Cut", f) :: g.ctx }
        Except.ok (g2 :: g1 :: gs)

def cutTactic (f : Formula) : Tactic :=
  cutTacticWithConfig EvalConfig.default f

def rewriteTactic (name : String) : Tactic
  | [] => Except.error "No active goals."
  | g :: gs =>
    match g.ctx.find? (fun (n, _) => n == name) with
    | some (_, atom (Atomic.eq x y)) =>
      Except.ok ({ g with target := substVar x y g.target } :: gs)
    | some _ => Except.error s!"rewrite: hypothesis {name} is not an equality."
    | none => Except.error s!"rewrite: hypothesis {name} not found."

/-- Simplifies double negations, De Morgan's laws, negated implications, and quantifier duality without destroying positive implications. -/
partial def simpFormula : Formula → Formula
  | neg (neg p) => simpFormula p
  | neg (conj p q) => disj (simpFormula (neg p)) (simpFormula (neg q))
  | neg (disj p q) => conj (simpFormula (neg p)) (simpFormula (neg q))
  | neg (impl p q) => conj (simpFormula p) (simpFormula (neg q))
  | neg (univ n v p) => exist n v (simpFormula (neg p))
  | neg (exist n v p) => univ n v (simpFormula (neg p))
  | neg p => neg (simpFormula p)
  | conj p q => conj (simpFormula p) (simpFormula q)
  | disj p q => disj (simpFormula p) (simpFormula q)
  | impl p q => impl (simpFormula p) (simpFormula q)
  | univ n v p => univ n v (simpFormula p)
  | exist n v p => exist n v (simpFormula p)
  | comp n v p => comp n v (simpFormula p)
  | a => a

/-- Simplification tactic: normalizes negations in target and context hypotheses. -/
def simpTactic : Tactic
  | [] => Except.error "No active goals."
  | g :: gs =>
    let ctx' := g.ctx.map (fun (n, f) => (n, simpFormula f))
    Except.ok ({ g with ctx := ctx', target := simpFormula g.target } :: gs)

--------------------------------------------------------------------------------
-- SOUND TOPOLOGICAL & MONIST TACTICS (1-TO-1 PARITY WITH `monist-seq`)
--------------------------------------------------------------------------------

/--
Sound equality congruence closure via 0-weight Tarjan SCCs over ONLY positive
equality hypotheses in `g.ctx` (never includes `g.target`, negations, or implications).
-/
def reflTactic : Tactic
  | [] => Except.error "No active goals."
  | g :: gs =>
    match g.target with
    | atom (Atomic.eq a b) =>
      if a == b then
        Except.ok gs
      else
        let sccs := positiveEqSCCs g.ctx
        let repA := getRepresentative (a, 0) sccs
        let repB := getRepresentative (b, 0) sccs
        let inSCC := sccs.any (fun scc => scc.contains (a, 0) && scc.contains (b, 0))
        if inSCC && repA == repB then
          Except.ok gs
        else
          Except.error "refl: equality not provable from positive context equalities."
    | _ => Except.error "refl: goal is not an equality."

/--
Sound 0-weight SCC contraction over positive context equalities ONLY
(never contracts unproved equalities from `g.target` itself).
-/
def collapseLoopTactic : Tactic
  | [] => Except.error "No active goals."
  | g :: gs =>
    let sccs := positiveEqSCCs g.ctx
    let repFn : Var → Var := fun v =>
      match sccs.find? (fun scc => scc.contains (v, 0)) with
      | some (rep :: _) => rep.1
      | _ => v
    Except.ok ({ g with target := mapVars repFn g.target } :: gs)

private def isAdmissibilityGoal (cfg : EvalConfig) : Formula → Bool
  | Formula.comp _ _ _ => true
  | Formula.atom (Atomic.eq a b) => a == b
  | Formula.atom (Atomic.mem (Var.free x) (Var.free y)) =>
      (strListContains cfg.closedConstants x && strListContains cfg.closedConstants y) ||
      strListContains cfg.stCanVars x ||
      strListContains cfg.stCanVars y
  | _ => false

/--
Sound stratification oracle tactic:
1. Certifies weak stratification of `ctx ∧ target` under `cfg` (`desugarFormula cfg`).
2. Closes the goal ONLY if `target` is a stratification/comprehension admissibility
   goal (`{x | P}`, `x = x`, closed-constant `V ∈ V`, or declared stCan membership).
3. For general propositions, leaves the goal open if stratified (preventing false proofs
   of arbitrary unproved formulas) and rejects with Extensionality Collision if unstratified.
-/
def stratifyTacticWithConfig (cfg : EvalConfig) : Tactic
  | [] => Except.error "No active goals."
  | g :: gs =>
    let ctxFormulas := g.ctx.map (·.2)
    let fullFormula := ctxFormulas.foldl Formula.conj g.target
    match checkStratCertified cfg fullFormula with
    | StratCert.valid _ =>
        if isAdmissibilityGoal cfg g.target then
          Except.ok gs
        else
          Except.ok (g :: gs)
    | StratCert.invalid cyc =>
        let verts := match cyc with | [] => [] | e0 :: _ => cyc.map (·.src) ++ [e0.src]
        Except.error s!"stratify: Extensionality Collision! {formatDetailedCycle verts cyc}"

def stratifyTactic : Tactic :=
  stratifyTacticWithConfig EvalConfig.default

/-- Applies Forster T-functor elevation (`x ↦ x_iota`) to a named free variable (or all free vars if none given). -/
def elevateTactic (targetName : Option String := none) : Tactic
  | [] => Except.error "No active goals."
  | g :: gs =>
    let elevateVar : Var → Var
      | Var.free s =>
          match targetName with
          | some t => if t.isEmpty || s == t then Var.free (s ++ "_iota") else Var.free s
          | none => Var.free (s ++ "_iota")
      | other => other
    Except.ok ({ g with target := mapVars elevateVar g.target } :: gs)

/-- Schonfinkel bracket abstraction preserving variable identifiers across all AST constructors. -/
def schonfinkelBracket (x : String) (M : UntypedComb.Comb) : UntypedComb.Comb :=
  match M with
  | UntypedComb.Comb.var y =>
    if x == y then UntypedComb.Comb.I
    else UntypedComb.Comb.app UntypedComb.Comb.K (UntypedComb.Comb.var y)
  | UntypedComb.Comb.app M1 M2 =>
    UntypedComb.Comb.app (UntypedComb.Comb.app UntypedComb.Comb.S (schonfinkelBracket x M1)) (schonfinkelBracket x M2)
  | _ => UntypedComb.Comb.app UntypedComb.Comb.K M

private def combVar (env : List String) : Var → UntypedComb.Comb
  | Var.free s => UntypedComb.Comb.var s
  | Var.bound n =>
      match env[n]? with
      | some key => UntypedComb.Comb.var key
      | none => UntypedComb.Comb.var s!"b{n}"
  | Var.constOcc c i => UntypedComb.Comb.var s!"{c}#{i}"
  | Var.stCanFree x i => UntypedComb.Comb.var s!"{x}#{i}"
  | Var.stCanBound k i => UntypedComb.Comb.var s!"b{k}#{i}"

def schonfinkelAtomic (env : List String := []) : Atomic → UntypedComb.Comb
  | Atomic.eq x y => UntypedComb.Comb.app (UntypedComb.Comb.app (UntypedComb.Comb.terminal "EQ") (combVar env x)) (combVar env y)
  | Atomic.mem x y => UntypedComb.Comb.app (UntypedComb.Comb.app (UntypedComb.Comb.terminal "MEM") (combVar env x)) (combVar env y)
  | Atomic.lt x y => UntypedComb.Comb.app (UntypedComb.Comb.app (UntypedComb.Comb.terminal "LT") (combVar env x)) (combVar env y)
  | Atomic.qpair p x y => UntypedComb.Comb.app (UntypedComb.Comb.app (UntypedComb.Comb.app (UntypedComb.Comb.terminal "QPAIR") (combVar env p)) (combVar env x)) (combVar env y)
  | Atomic.qproj1 z p => UntypedComb.Comb.app (UntypedComb.Comb.app (UntypedComb.Comb.terminal "QPROJ1") (combVar env z)) (combVar env p)
  | Atomic.qproj2 z p => UntypedComb.Comb.app (UntypedComb.Comb.app (UntypedComb.Comb.terminal "QPROJ2") (combVar env z)) (combVar env p)
  | Atomic.app z u v => UntypedComb.Comb.app (UntypedComb.Comb.app (UntypedComb.Comb.app (UntypedComb.Comb.terminal "APP") (combVar env z)) (combVar env u)) (combVar env v)
  | Atomic.lam z x t => UntypedComb.Comb.app (UntypedComb.Comb.app (UntypedComb.Comb.app (UntypedComb.Comb.terminal "LAM") (combVar env z)) (combVar env x)) (combVar env t)

private def schonfinkelFormulaAux (env : List String) : Formula → UntypedComb.Comb
  | Formula.atom a => schonfinkelAtomic env a
  | Formula.neg p => UntypedComb.Comb.app (UntypedComb.Comb.terminal "NOT") (schonfinkelFormulaAux env p)
  | Formula.conj p q => UntypedComb.Comb.app (UntypedComb.Comb.app (UntypedComb.Comb.terminal "AND") (schonfinkelFormulaAux env p)) (schonfinkelFormulaAux env q)
  | Formula.disj p q => UntypedComb.Comb.app (UntypedComb.Comb.app (UntypedComb.Comb.terminal "OR") (schonfinkelFormulaAux env p)) (schonfinkelFormulaAux env q)
  | Formula.impl p q => UntypedComb.Comb.app (UntypedComb.Comb.app (UntypedComb.Comb.terminal "IMPL") (schonfinkelFormulaAux env p)) (schonfinkelFormulaAux env q)
  | Formula.univ _ s p =>
      let key := s!"__b_{env.length}_{s}"
      UntypedComb.Comb.app (UntypedComb.Comb.terminal "FORALL") (schonfinkelBracket key (schonfinkelFormulaAux (key :: env) p))
  | Formula.exist _ s p =>
      let key := s!"__b_{env.length}_{s}"
      UntypedComb.Comb.app (UntypedComb.Comb.terminal "EXISTS") (schonfinkelBracket key (schonfinkelFormulaAux (key :: env) p))
  | Formula.comp _ s p =>
      let key := s!"__b_{env.length}_{s}"
      UntypedComb.Comb.app (UntypedComb.Comb.terminal "COMP") (schonfinkelBracket key (schonfinkelFormulaAux (key :: env) p))

def schonfinkelFormula (f : Formula) : UntypedComb.Comb :=
  schonfinkelFormulaAux [] f

def schonfinkelTacticWithConfig (cfg : EvalConfig) : ProofState → Except String (ProofState × UntypedComb.Comb)
  | [] => Except.error "No active goals."
  | g :: gs =>
    match checkStratCertified cfg g.target with
    | StratCert.invalid _ => Except.error "schonfinkel: target contains an unstratifiable Extensionality Collision."
    | StratCert.valid _ => Except.ok (g :: gs, schonfinkelFormula g.target)

def schonfinkelTactic : Tactic := fun ps =>
  match schonfinkelTacticWithConfig EvalConfig.default ps with
  | Except.ok (ps', _) => Except.ok ps'
  | Except.error e => Except.error e

/--
Strongly Cantorian domain/atom cut: registers a genuinely Strongly Cantorian domain or
nominal atom (e.g. `N` under Rosser's Axiom of Counting, or a singleton-fixed atom `Omega`).
Explicitly rejects `"V"` per Specker's theorem (`|V| > |P_1(V)|`).
-/
def scCutTactic (cfg : EvalConfig) (varName : String) (ps : ProofState) :
    Except String (ProofState × EvalConfig) :=
  match ps with
  | [] => Except.error "No active goals."
  | g :: gs =>
    if varName == "V" then
      Except.error "Specker's theorem: Universal Set V is provably non-Cantorian and cannot be registered via sc_cut."
    else
      let newDomains := if cfg.stCanDomains.contains varName then cfg.stCanDomains else cfg.stCanDomains ++ [varName]
      let newVars := if cfg.stCanVars.contains varName then cfg.stCanVars else cfg.stCanVars ++ [varName]
      let newCfg : EvalConfig := { cfg with stCanDomains := newDomains, stCanVars := newVars }
      let v := Var.free varName
      let hypName := s!"STCAN_{varName}"
      let newCtx := if g.ctx.any (fun (n, _) => n == hypName) then g.ctx else (hypName, Formula.atom (Atomic.eq v v)) :: g.ctx
      Except.ok ({ g with ctx := newCtx } :: gs, newCfg)

/-- Geometric diagnostic step on the active goal target. -/
def stepTacticWithConfig (cfg : EvalConfig) : Tactic
  | [] => Except.error "No active goals."
  | g :: gs =>
    match checkStratCertified cfg g.target with
    | StratCert.valid _ => Except.ok (g :: gs)
    | StratCert.invalid cyc =>
        let verts := match cyc with | [] => [] | e0 :: _ => cyc.map (·.src) ++ [e0.src]
        Except.error s!"step: negative-weight cycle detected: {formatDetailedCycle verts cyc}"

def stepTactic : Tactic :=
  stepTacticWithConfig EvalConfig.default

end ITP
