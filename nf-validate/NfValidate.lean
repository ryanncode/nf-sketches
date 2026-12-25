import Init.Data.List.Basic
import Std.Data.HashMap
import Lean

open Lean

/-!
# NF Validate: Core Syntax, O(V+E) Solver, and Certified Stratification Pipeline

This module implements the core AST, canonical weak-stratification constraint
extraction (with optional Strongly Cantorian constant support), an O(V+E)
equality-graph potential solver + Tarjan/Kahn DAG fast-path + Bellman-Ford
fallback, and total decidable witness/cycle checkers (`verifyWitness`,
`verifyNegativeCycle`) certified in `NfValidate.StratificationSoundness`.
-/

inductive Var where
  | free : String → Var
  | bound : Nat → Var
  | constOcc : String → Nat → Var
  | stCanFree : String → Nat → Var
  | stCanBound : Nat → Nat → Var
  deriving Repr, DecidableEq, Hashable, ToJson, FromJson

instance : Inhabited Var where
  default := Var.free ""

--------------------------------------------------------------------------------
-- 1. ABSTRACT SYNTAX TREE (AST)
--------------------------------------------------------------------------------

inductive Atomic where
  | lt : Var → Var → Atomic
  | eq : Var → Var → Atomic
  | mem : Var → Var → Atomic
  | qpair : Var → Var → Var → Atomic -- p = <x, y>_Q
  | qproj1 : Var → Var → Atomic      -- z = π_1(p)
  | qproj2 : Var → Var → Atomic      -- z = π_2(p)
  | app : Var → Var → Var → Atomic   -- z = u(v)
  | lam : Var → Var → Var → Atomic   -- z = λx. t
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Formula where
  | atom : Atomic → Formula
  | neg : Formula → Formula
  | conj : Formula → Formula → Formula
  | disj : Formula → Formula → Formula
  | impl : Formula → Formula → Formula
  | univ : Nat → String → Formula → Formula
  | exist : Nat → String → Formula → Formula
  | comp : Nat → String → Formula → Formula
  deriving Repr, DecidableEq, ToJson, FromJson

def Formula.lt (x y : Var) : Formula := Formula.atom (Atomic.lt x y)
def Formula.eq (x y : Var) : Formula := Formula.atom (Atomic.eq x y)
def Formula.mem (x y : Var) : Formula := Formula.atom (Atomic.mem x y)

--------------------------------------------------------------------------------
-- 2. EVALUATION CONFIG (VERIFIED CLOSED DEFINABLE CONSTANTS & TRUE STCAN DOMAINS)
--------------------------------------------------------------------------------

/--
Verified base-NF closed definable constants backed by closed stratified defining
predicates with unique existence (∃! u. Δ_c(u) via Stratified Comprehension +
Extensionality):
- `"V"`: Universal Set (∀z. z ∈ u ↔ z = z)
- `"Empty"`: Empty Set (∀z. ¬(z ∈ u))
Arbitrary unchecked symbols are rejected so elimination of defined descriptions
remains sound under negation and nested quantifiers.
-/
def verifiedClosedConstants : List String := ["V", "Empty"]

/--
Configuration controlling closed definable constant desugaring and opt-in
Strongly Cantorian (stCan) domains in Quine's New Foundations (NF):
- `EvalConfig.strict`: Raw un-desugared 1937 Quine stratification (`V ∈ V` fails raw syntax).
- `EvalConfig.default` (`pure-nf`): Pure 1937 Quine NF with occurrence-polymorphic
  desugaring for verified closed definable constants (`["V", "Empty"]`); zero extra axioms.
- `EvalConfig.counting` (`counting`): Pure NF + Rosser's Axiom of Counting (`"N"` as
  a genuinely Strongly Cantorian domain enabling unstratified induction over `n ∈ N`).
`"V"` is provably non-Cantorian by Specker's theorem and is strictly forbidden in
`stCanDomains` and `stCanVars`.
-/
structure EvalConfig where
  closedConstants : List String := ["V", "Empty"]
  stCanDomains : List String := []
  stCanVars : List String := []
  deriving Repr, DecidableEq, ToJson, FromJson

def EvalConfig.strict : EvalConfig :=
  { closedConstants := [], stCanDomains := [], stCanVars := [] }

def EvalConfig.default : EvalConfig :=
  { closedConstants := ["V", "Empty"], stCanDomains := [], stCanVars := [] }

def EvalConfig.counting : EvalConfig :=
  { closedConstants := ["V", "Empty"], stCanDomains := ["N"], stCanVars := [] }

def strListContains : List String → String → Bool
  | [], _ => false
  | x :: rest, s => if decide (x = s) then true else strListContains rest s

def natListContains : List Nat → Nat → Bool
  | [], _ => false
  | x :: rest, k => if Nat.beq x k then true else natListContains rest k

/-- Validity invariant: closed constants must be verified, and `"V"` can never be stCan. -/
def EvalConfig.isValid (cfg : EvalConfig) : Bool :=
  cfg.closedConstants.all (fun c => strListContains verifiedClosedConstants c) &&
  !strListContains cfg.stCanDomains "V" &&
  !strListContains cfg.stCanVars "V"

def EvalConfig.mkChecked (closedConsts stDomains stVars : List String) : Except String EvalConfig :=
  if strListContains stDomains "V" || strListContains stVars "V" then
    Except.error "Specker's theorem: Universal Set V is provably non-Cantorian and cannot be registered as Strongly Cantorian."
  else if !closedConsts.all (fun c => strListContains verifiedClosedConstants c) then
    Except.error "Unverified closed constant: closedConstants must belong to the verified base-NF registry (V, Empty) backed by unique existence."
  else
    Except.ok { closedConstants := closedConsts, stCanDomains := stDomains, stCanVars := stVars }

--------------------------------------------------------------------------------
-- 2.5 PURE ZERO-AXIOM DESUGARING (CLOSED-CONSTANT & STCAN OCCURRENCE SPLITTING)
--------------------------------------------------------------------------------

/--
Collects variables positively guarded by `v ∈ dom` (`dom ∈ domains`) through
conjunctions only (never through disjunction, negation, or implication).
-/
def collectPositiveStCanGuards (domains : List String) : Formula → List String × List Nat
  | Formula.atom a =>
      match a with
      | Atomic.mem x y =>
          match x, y with
          | Var.free xf, Var.free dom =>
              if strListContains domains dom then ([xf], []) else ([], [])
          | Var.bound k, Var.free dom =>
              if strListContains domains dom then ([], [k]) else ([], [])
          | Var.free _, Var.bound _ => ([], [])
          | Var.free _, Var.constOcc _ _ => ([], [])
          | Var.free _, Var.stCanFree _ _ => ([], [])
          | Var.free _, Var.stCanBound _ _ => ([], [])
          | Var.bound _, Var.bound _ => ([], [])
          | Var.bound _, Var.constOcc _ _ => ([], [])
          | Var.bound _, Var.stCanFree _ _ => ([], [])
          | Var.bound _, Var.stCanBound _ _ => ([], [])
          | Var.constOcc _ _, _ => ([], [])
          | Var.stCanFree _ _, _ => ([], [])
          | Var.stCanBound _ _, _ => ([], [])
      | Atomic.lt _ _ => ([], [])
      | Atomic.eq _ _ => ([], [])
      | Atomic.qpair _ _ _ => ([], [])
      | Atomic.qproj1 _ _ => ([], [])
      | Atomic.qproj2 _ _ => ([], [])
      | Atomic.app _ _ _ => ([], [])
      | Atomic.lam _ _ _ => ([], [])
  | Formula.conj p q =>
      let (fp, bp) := collectPositiveStCanGuards domains p
      let (fq, bq) := collectPositiveStCanGuards domains q
      (fp ++ fq, bp ++ bq)
  | Formula.neg _ => ([], [])
  | Formula.disj _ _ => ([], [])
  | Formula.impl _ _ => ([], [])
  | Formula.univ _ _ _ => ([], [])
  | Formula.exist _ _ _ => ([], [])
  | Formula.comp _ _ _ => ([], [])

def desugarVar (cfg : EvalConfig) (gFree : List String) (gBound : List Nat) (occ : Nat) : Var → Var × Nat
  | Var.free s =>
      if strListContains cfg.closedConstants s then
        (Var.constOcc s occ, occ + 1)
      else if strListContains cfg.stCanVars s || strListContains gFree s then
        (Var.stCanFree s occ, occ + 1)
      else
        (Var.free s, occ)
  | Var.bound k =>
      if natListContains gBound k then
        (Var.stCanBound k occ, occ + 1)
      else
        (Var.bound k, occ)
  | Var.constOcc c i => (Var.constOcc c i, occ)
  | Var.stCanFree x i => (Var.stCanFree x i, occ)
  | Var.stCanBound k i => (Var.stCanBound k i, occ)

def desugarAtomic (cfg : EvalConfig) (gFree : List String) (gBound : List Nat) (occ : Nat) :
    Atomic → Atomic × Nat
  | Atomic.lt x y =>
      let (x', o1) := desugarVar cfg gFree gBound occ x
      let (y', o2) := desugarVar cfg gFree gBound o1 y
      (Atomic.lt x' y', o2)
  | Atomic.eq x y =>
      let (x', o1) := desugarVar cfg gFree gBound occ x
      let (y', o2) := desugarVar cfg gFree gBound o1 y
      (Atomic.eq x' y', o2)
  | Atomic.mem x y =>
      let (x', o1) := desugarVar cfg gFree gBound occ x
      let (y', o2) := desugarVar cfg gFree gBound o1 y
      (Atomic.mem x' y', o2)
  | Atomic.qpair p x y =>
      let (p', o1) := desugarVar cfg gFree gBound occ p
      let (x', o2) := desugarVar cfg gFree gBound o1 x
      let (y', o3) := desugarVar cfg gFree gBound o2 y
      (Atomic.qpair p' x' y', o3)
  | Atomic.qproj1 z p =>
      let (z', o1) := desugarVar cfg gFree gBound occ z
      let (p', o2) := desugarVar cfg gFree gBound o1 p
      (Atomic.qproj1 z' p', o2)
  | Atomic.qproj2 z p =>
      let (z', o1) := desugarVar cfg gFree gBound occ z
      let (p', o2) := desugarVar cfg gFree gBound o1 p
      (Atomic.qproj2 z' p', o2)
  | Atomic.app z u v =>
      let (z', o1) := desugarVar cfg gFree gBound occ z
      let (u', o2) := desugarVar cfg gFree gBound o1 u
      let (v', o3) := desugarVar cfg gFree gBound o2 v
      (Atomic.app z' u' v', o3)
  | Atomic.lam z x t =>
      let (z', o1) := desugarVar cfg gFree gBound occ z
      let (x', o2) := desugarVar cfg gFree gBound o1 x
      let (t', o3) := desugarVar cfg gFree gBound o2 t
      (Atomic.lam z' x' t', o3)

/--
Deterministic, structurally recursive occurrence-splitting pass.
- Free occurrences of `cfg.closedConstants` split into `Var.constOcc c i`.
- Variables in `cfg.stCanVars` or positively guarded by `v ∈ dom` (`dom ∈ cfg.stCanDomains`)
  across `conj` / `impl`-LHS split into `Var.stCanFree` / `Var.stCanBound`.
- Under `EvalConfig.strict`, returns `(f, occ)` identically.
-/
def shiftNatList : List Nat → List Nat
  | [] => []
  | k :: ks => (k + 1) :: shiftNatList ks

def desugarFormulaAux (cfg : EvalConfig) (gFree : List String) (gBound : List Nat) (occ : Nat) :
    Formula → Formula × Nat
  | Formula.atom a =>
      let (a', o1) := desugarAtomic cfg gFree gBound occ a
      (Formula.atom a', o1)
  | Formula.neg p =>
      let (p', o1) := desugarFormulaAux cfg gFree gBound occ p
      (Formula.neg p', o1)
  | Formula.conj p q =>
      let (fp, bp) := collectPositiveStCanGuards cfg.stCanDomains p
      let (fq, bq) := collectPositiveStCanGuards cfg.stCanDomains q
      let gFree' := gFree ++ fp ++ fq
      let gBound' := gBound ++ bp ++ bq
      let (p', o1) := desugarFormulaAux cfg gFree' gBound' occ p
      let (q', o2) := desugarFormulaAux cfg gFree' gBound' o1 q
      (Formula.conj p' q', o2)
  | Formula.disj p q =>
      let (p', o1) := desugarFormulaAux cfg gFree gBound occ p
      let (q', o2) := desugarFormulaAux cfg gFree gBound o1 q
      (Formula.disj p' q', o2)
  | Formula.impl p q =>
      let (fp, bp) := collectPositiveStCanGuards cfg.stCanDomains p
      let (p', o1) := desugarFormulaAux cfg gFree gBound occ p
      let (q', o2) := desugarFormulaAux cfg (gFree ++ fp) (gBound ++ bp) o1 q
      (Formula.impl p' q', o2)
  | Formula.univ n name p =>
      let (p', o1) := desugarFormulaAux cfg gFree (shiftNatList gBound) occ p
      (Formula.univ n name p', o1)
  | Formula.exist n name p =>
      let (p', o1) := desugarFormulaAux cfg gFree (shiftNatList gBound) occ p
      (Formula.exist n name p', o1)
  | Formula.comp n name p =>
      let (p', o1) := desugarFormulaAux cfg gFree (shiftNatList gBound) occ p
      (Formula.comp n name p', o1)

def desugarFormula (cfg : EvalConfig) (f : Formula) : Formula :=
  (desugarFormulaAux cfg [] [] 0 f).1

--------------------------------------------------------------------------------
-- 3. CANONICAL CONSTRAINT GENERATION (PURE 1937 QUINE WEAK STRATIFICATION)
--------------------------------------------------------------------------------

abbrev ScopedVar := Var × Nat

structure Constraint where
  v1 : ScopedVar
  v2 : ScopedVar
  diff : Int
  directed : Bool := false -- If true, generates only v1 -> v2 (weight diff)
  deriving Repr, DecidableEq, ToJson, FromJson

/--
Canonical pure 1937 Quine constraint extraction across all subformulas (no DNF
disjunct dropping and zero edge deletion). Edge `u -> v` with weight `w` encodes
`d[v] ≤ d[u] + w`:
- `x = y`        : `x ↔ y (0)`                     (`d[x] = d[y]`)
- `x ∈ y`        : `x → y (+1), y → x (-1)`        (`d[y] = d[x] + 1`)
- `x < y`        : `y → x (-1)` directed           (`d[x] ≤ d[y] - 1`)
- `qpair(p,x,y)` : `p ↔ x (0), p ↔ y (0)`          (`d[p] = d[x] = d[y]`)
- `qproj1(z,p)`  : `z ↔ p (0)`                     (`d[z] = d[p]`)
- `qproj2(z,p)`  : `z ↔ p (0)`                     (`d[z] = d[p]`)
- `app(z,u,v)`   : `v ↔ z (0), v → u (+1)` dir     (`d[z] = d[v], d[u] ≤ d[v] + 1`)
- `lam(z,x,t)`   : `x ↔ t (0), x → z (+1)` dir     (`d[t] = d[x], d[z] ≤ d[x] + 1`)
-/
def extractConstraintsAux (scope : Nat) : Formula → List Constraint
  | Formula.atom (Atomic.lt x y) =>
      [{ v1 := (y, scope), v2 := (x, scope), diff := -1, directed := true }]
  | Formula.atom (Atomic.eq x y) =>
      [{ v1 := (x, scope), v2 := (y, scope), diff := 0, directed := false }]
  | Formula.atom (Atomic.mem x y) =>
      [{ v1 := (x, scope), v2 := (y, scope), diff := 1, directed := false }]
  | Formula.atom (Atomic.qpair p x y) =>
      [{ v1 := (p, scope), v2 := (x, scope), diff := 0, directed := false },
       { v1 := (p, scope), v2 := (y, scope), diff := 0, directed := false }]
  | Formula.atom (Atomic.qproj1 z p) =>
      [{ v1 := (z, scope), v2 := (p, scope), diff := 0, directed := false }]
  | Formula.atom (Atomic.qproj2 z p) =>
      [{ v1 := (z, scope), v2 := (p, scope), diff := 0, directed := false }]
  | Formula.atom (Atomic.app z u v) =>
      [{ v1 := (v, scope), v2 := (z, scope), diff := 0, directed := false },
       { v1 := (v, scope), v2 := (u, scope), diff := 1, directed := true }]
  | Formula.atom (Atomic.lam z x t) =>
      [{ v1 := (x, scope), v2 := (t, scope), diff := 0, directed := false },
       { v1 := (x, scope), v2 := (z, scope), diff := 1, directed := true }]
  | Formula.neg p => extractConstraintsAux scope p
  | Formula.conj p q => extractConstraintsAux scope p ++ extractConstraintsAux scope q
  | Formula.disj p q => extractConstraintsAux scope p ++ extractConstraintsAux scope q
  | Formula.impl p q => extractConstraintsAux scope p ++ extractConstraintsAux scope q
  | Formula.univ n _ p => extractConstraintsAux n p
  | Formula.exist n _ p => extractConstraintsAux n p
  | Formula.comp n _ p => extractConstraintsAux n p

def extractConstraints (f : Formula) : List Constraint :=
  extractConstraintsAux 0 f

/-- Extracts canonical pure-NF constraints after deterministic `desugarFormula cfg f`. -/
def extractConstraintsForConfig (cfg : EvalConfig) (f : Formula) : List Constraint :=
  extractConstraints (desugarFormula cfg f)

def varNamePlain : Var → String
  | Var.free s => s
  | Var.bound n => s!"b{n}"
  | Var.constOcc c i => s!"{c}#{i}"
  | Var.stCanFree x i => s!"{x}#{i}"
  | Var.stCanBound k i => s!"b{k}#{i}"

private def collectDesugarActionsVar (scope : Nat) : Var → List String
  | Var.constOcc c i => [s!"Closed constant {c} → {c}#{i} at scope {scope} (conservative pure NF)"]
  | Var.stCanFree x i => [s!"Nominal stCan variable {x} → {x}#{i} at scope {scope}"]
  | Var.stCanBound k i => [s!"Nominal stCan bound b{k} → b{k}#{i} at scope {scope}"]
  | _ => []

private def collectDesugarActionsAux (scope : Nat) : Formula → List String
  | Formula.atom (Atomic.lt x y) => collectDesugarActionsVar scope x ++ collectDesugarActionsVar scope y
  | Formula.atom (Atomic.eq x y) => collectDesugarActionsVar scope x ++ collectDesugarActionsVar scope y
  | Formula.atom (Atomic.mem x y) => collectDesugarActionsVar scope x ++ collectDesugarActionsVar scope y
  | Formula.atom (Atomic.qpair p x y) =>
      collectDesugarActionsVar scope p ++ collectDesugarActionsVar scope x ++ collectDesugarActionsVar scope y
  | Formula.atom (Atomic.qproj1 z p) => collectDesugarActionsVar scope z ++ collectDesugarActionsVar scope p
  | Formula.atom (Atomic.qproj2 z p) => collectDesugarActionsVar scope z ++ collectDesugarActionsVar scope p
  | Formula.atom (Atomic.app z u v) =>
      collectDesugarActionsVar scope z ++ collectDesugarActionsVar scope u ++ collectDesugarActionsVar scope v
  | Formula.atom (Atomic.lam z x t) =>
      collectDesugarActionsVar scope z ++ collectDesugarActionsVar scope x ++ collectDesugarActionsVar scope t
  | Formula.neg p => collectDesugarActionsAux scope p
  | Formula.conj p q => collectDesugarActionsAux scope p ++ collectDesugarActionsAux scope q
  | Formula.disj p q => collectDesugarActionsAux scope p ++ collectDesugarActionsAux scope q
  | Formula.impl p q => collectDesugarActionsAux scope p ++ collectDesugarActionsAux scope q
  | Formula.univ n _ p => collectDesugarActionsAux n p
  | Formula.exist n _ p => collectDesugarActionsAux n p
  | Formula.comp n _ p => collectDesugarActionsAux n p

def extractDesugarActions (cfg : EvalConfig) (f : Formula) : List String :=
  collectDesugarActionsAux 0 (desugarFormula cfg f)

--------------------------------------------------------------------------------
-- 4. GRAPH REPRESENTATION
--------------------------------------------------------------------------------

structure Edge where
  src : ScopedVar
  dst : ScopedVar
  weight : Int
  deriving Repr, DecidableEq, ToJson, FromJson

def buildEdges : List Constraint → List Edge
  | [] => []
  | c :: cs =>
      if c.directed then
        { src := c.v1, dst := c.v2, weight := c.diff } :: buildEdges cs
      else
        { src := c.v1, dst := c.v2, weight := c.diff } ::
        { src := c.v2, dst := c.v1, weight := -c.diff } ::
        buildEdges cs

def getVarsAux : List Constraint → List ScopedVar
  | [] => []
  | c :: cs => c.v1 :: c.v2 :: getVarsAux cs

def nub {α : Type} [DecidableEq α] (l : List α) : List α :=
  l.foldr (fun x acc => if acc.contains x then acc else x :: acc) []

def getVars (cs : List Constraint) : List ScopedVar :=
  nub (getVarsAux cs)

def getFormulaVarsAux (scope : Nat) : Formula → List ScopedVar
  | Formula.atom (Atomic.lt x y) => [(x, scope), (y, scope)]
  | Formula.atom (Atomic.eq x y) => [(x, scope), (y, scope)]
  | Formula.atom (Atomic.mem x y) => [(x, scope), (y, scope)]
  | Formula.atom (Atomic.qpair p x y) => [(p, scope), (x, scope), (y, scope)]
  | Formula.atom (Atomic.qproj1 z p) => [(z, scope), (p, scope)]
  | Formula.atom (Atomic.qproj2 z p) => [(z, scope), (p, scope)]
  | Formula.atom (Atomic.app z u v) => [(z, scope), (u, scope), (v, scope)]
  | Formula.atom (Atomic.lam z x t) => [(z, scope), (x, scope), (t, scope)]
  | Formula.neg p => getFormulaVarsAux scope p
  | Formula.conj p q => getFormulaVarsAux scope p ++ getFormulaVarsAux scope q
  | Formula.disj p q => getFormulaVarsAux scope p ++ getFormulaVarsAux scope q
  | Formula.impl p q => getFormulaVarsAux scope p ++ getFormulaVarsAux scope q
  | Formula.univ n _ p => getFormulaVarsAux n p
  | Formula.exist n _ p => getFormulaVarsAux n p
  | Formula.comp n _ p => getFormulaVarsAux n p

def getFormulaVars (f : Formula) : List ScopedVar :=
  nub (getFormulaVarsAux 0 f)

--------------------------------------------------------------------------------
-- 5. REFERENCE BELLMAN-FORD PRIMITIVES (USED BY INVARIANT & K-BOUND PROOFS)
--------------------------------------------------------------------------------

def lookup (l : List (ScopedVar × Int)) (k : ScopedVar) : Int :=
  match l with
  | [] => 0
  | (k', v) :: xs => if k == k' then v else lookup xs k

def update (l : List (ScopedVar × Int)) (k : ScopedVar) (v : Int) : List (ScopedVar × Int) :=
  match l with
  | [] => [(k, v)]
  | (k', v') :: xs => if k == k' then (k, v) :: xs else (k', v') :: update xs k v

def lookupPred (l : List (ScopedVar × ScopedVar)) (k : ScopedVar) : Option ScopedVar :=
  match l with
  | [] => none
  | (k', v) :: xs => if k == k' then some v else lookupPred xs k

def updatePred (l : List (ScopedVar × ScopedVar)) (k : ScopedVar) (v : ScopedVar) : List (ScopedVar × ScopedVar) :=
  match l with
  | [] => [(k, v)]
  | (k', v') :: xs => if k == k' then (k, v) :: xs else (k', v') :: updatePred xs k v

def relaxEdges (edges : List Edge) (dist : List (ScopedVar × Int)) (pred : List (ScopedVar × ScopedVar)) :
    List (ScopedVar × Int) × List (ScopedVar × ScopedVar) × Bool :=
  edges.foldl (fun (accD, accP, changed) e =>
    let du := lookup accD e.src
    let dv := lookup accD e.dst
    if du + e.weight < dv then
      (update accD e.dst (du + e.weight), updatePred accP e.dst e.src, true)
    else
      (accD, accP, changed)
  ) (dist, pred, false)

def getCycleForward (pred : List (ScopedVar × ScopedVar)) (start : ScopedVar) (n : Nat) : List ScopedVar :=
  let rec goUp (curr : ScopedVar) (steps : Nat) : ScopedVar :=
    match steps with
    | 0 => curr
    | s + 1 => match lookupPred pred curr with
               | some p => goUp p s
               | none => curr
  let cycleStart := goUp start n

  let rec collect (curr : ScopedVar) (acc : List ScopedVar) (fuel : Nat) : List ScopedVar :=
    match fuel with
    | 0 => curr :: acc
    | f + 1 =>
      if acc.contains curr then curr :: acc
      else match lookupPred pred curr with
           | some p => collect p (curr :: acc) f
           | none => curr :: acc

  collect cycleStart [] n

--------------------------------------------------------------------------------
-- 6. FAST O(V+E) GRAPH ALGORITHMS (ARRAY + HASHMAP BACKED)
--------------------------------------------------------------------------------

abbrev StratificationWitness := List (Nat × List (Var × Int))

inductive StratificationResult where
  | success (witness : StratificationWitness)
  | failure (cycle : List ScopedVar) (edges : List Edge)
  deriving Repr, DecidableEq

/--
Total certified stratification output guaranteed by kernel-verified checkers:
- `valid w`: `verifyWitness w edges = true`
- `invalid cyc`: `verifyNegativeCycle cyc edges = true`
-/
inductive StratCert where
  | valid (witness : StratificationWitness)
  | invalid (cycle : List Edge)
  deriving Repr, DecidableEq

def lookupScope (w : StratificationWitness) (scope : Nat) : List (Var × Int) :=
  match w with
  | [] => []
  | (s, l) :: xs => if scope == s then l else lookupScope xs scope

def lookupVarWeight (l : List (Var × Int)) (v : Var) : Int :=
  match l with
  | [] => 0
  | (v', weight) :: xs => if v == v' then weight else lookupVarWeight xs v

def lookupWitness (w : StratificationWitness) (v : ScopedVar) : Int :=
  lookupVarWeight (lookupScope w v.2) v.1

--------------------------------------------------------------------------------
-- 6.1 TOTAL KERNEL-DECIDABLE WITNESS & NEGATIVE CYCLE CHECKERS
--------------------------------------------------------------------------------

def edgeWeightSum : List Edge → Int
  | [] => 0
  | e :: es => e.weight + edgeWeightSum es

def isEdgeChainFrom (curr target : ScopedVar) : List Edge → Bool
  | [] => curr == target
  | e :: es => e.src == curr && isEdgeChainFrom e.dst target es

/-- Total O(E) checker: every edge satisfies `d[dst] - d[src] ≤ weight`. -/
def verifyEdge (lookupFn : ScopedVar → Int) (e : Edge) : Bool :=
  decide (lookupFn e.dst - lookupFn e.src ≤ e.weight)

def verifyGraph (lookupFn : ScopedVar → Int) (edges : List Edge) : Bool :=
  edges.all (verifyEdge lookupFn)

def verifyWitness (w : StratificationWitness) (edges : List Edge) : Bool :=
  verifyGraph (lookupWitness w) edges

/-- Total checker: `cyc` is a non-empty closed walk of edges in `graphEdges` with total weight < 0. -/
def verifyNegativeCycle (cyc : List Edge) (graphEdges : List Edge) : Bool :=
  match cyc with
  | [] => false
  | e :: _ =>
    cyc.all (fun edge => graphEdges.contains edge) &&
    isEdgeChainFrom e.src e.src cyc &&
    decide (edgeWeightSum cyc < 0)

--------------------------------------------------------------------------------
-- 6.2 FAST O(V+E) TARJAN SCC (0-WEIGHT EDGES) & KAHN TOPO SORT
--------------------------------------------------------------------------------

private def indexVars (vars : List ScopedVar) : Array ScopedVar × Std.HashMap ScopedVar Nat :=
  let arr := vars.toArray
  let map := Id.run do
    let mut m : Std.HashMap ScopedVar Nat := {}
    for i in [:arr.size] do
      m := m.insert arr[i]! i
    return m
  (arr, map)

/-- O(V+E) Tarjan SCC on 0-weight edges using Array + HashMap. -/
def tarjanSCCZero (vars : List ScopedVar) (edges : List Edge) : List (List ScopedVar) := Id.run do
  let (varArr, varMap) := indexVars vars
  let n := varArr.size
  if n == 0 then return []

  let mut adj : Array (Array Nat) := Array.replicate n #[]
  for e in edges do
    if e.weight == 0 then
      if let (some u, some v) := (varMap[e.src]?, varMap[e.dst]?) then
        adj := adj.set! u (adj[u]!.push v)

  let mut dfn : Array Nat := Array.replicate n 0
  let mut low : Array Nat := Array.replicate n 0
  let mut onStack : Array Bool := Array.replicate n false
  let mut tarjanStack : Array Nat := #[]
  let mut timer : Nat := 1
  let mut sccs : List (List ScopedVar) := []

  -- Iterative Tarjan DFS to guarantee termination and avoid stack overflow
  for start in [:n] do
    if dfn[start]! == 0 then
      -- Call stack frames: (node, nextNeighborIdx)
      let mut callStack : Array (Nat × Nat) := #[(start, 0)]
      dfn := dfn.set! start timer
      low := low.set! start timer
      timer := timer + 1
      tarjanStack := tarjanStack.push start
      onStack := onStack.set! start true

      while !callStack.isEmpty do
        let (u, ni) := callStack.back!
        let neighbors := adj[u]!
        if ni < neighbors.size then
          callStack := callStack.set! (callStack.size - 1) (u, ni + 1)
          let v := neighbors[ni]!
          if dfn[v]! == 0 then
            dfn := dfn.set! v timer
            low := low.set! v timer
            timer := timer + 1
            tarjanStack := tarjanStack.push v
            onStack := onStack.set! v true
            callStack := callStack.push (v, 0)
          else if onStack[v]! then
            if dfn[v]! < low[u]! then
              low := low.set! u dfn[v]!
        else
          callStack := callStack.pop
          if !callStack.isEmpty then
            let (p, _) := callStack.back!
            if low[u]! < low[p]! then
              low := low.set! p low[u]!
          if low[u]! == dfn[u]! then
            let mut comp : List ScopedVar := []
            let mut done := false
            while !done && !tarjanStack.isEmpty do
              let w := tarjanStack.back!
              tarjanStack := tarjanStack.pop
              onStack := onStack.set! w false
              comp := varArr[w]! :: comp
              if w == u then done := true
            sccs := comp :: sccs

  return sccs

/-- Backwards-compatible alias for `tarjanSCCZero`. -/
def kosarajuSCC (vars : List ScopedVar) (edges : List Edge) : List (List ScopedVar) :=
  tarjanSCCZero vars edges

def getRepresentative (u : ScopedVar) (sccs : List (List ScopedVar)) : ScopedVar :=
  match sccs.find? (fun scc => scc.contains u) with
  | some scc => match scc.head? with
                | some rep => rep
                | none => u
  | none => u

--------------------------------------------------------------------------------
-- 6.3 FAST PATH 1: O(V+E) BFS POTENTIAL SOLVER FOR EQUALITY GRAPHS (PURE NF)
--------------------------------------------------------------------------------

/--
Solves a bidirectional equality-constraint graph (where every edge `u -> v` of
weight `w` has inverse `v -> u` of weight `-w`) in O(V+E) time via BFS.
Returns either a satisfying distance assignment or an exact closed negative-weight
cycle `List Edge` extracted via BFS-tree LCA.
-/
def solveEqualityBFS (vars : List ScopedVar) (edges : List Edge) :
    Except (List ScopedVar × List Edge) (List (ScopedVar × Int)) := Id.run do
  let (varArr, varMap) := indexVars vars
  let n := varArr.size
  if n == 0 then return Except.ok []

  let mut adj : Array (Array (Nat × Int)) := Array.replicate n #[]
  for e in edges do
    if let (some u, some v) := (varMap[e.src]?, varMap[e.dst]?) then
      -- Direct self-loop check
      if u == v && e.weight < 0 then
        let cyc := [e]
        return Except.error ([e.src, e.dst], cyc)
      adj := adj.set! u (adj[u]!.push (v, e.weight))

  let mut visited : Array Bool := Array.replicate n false
  let mut dist : Array Int := Array.replicate n 0
  let mut depth : Array Nat := Array.replicate n 0
  let mut parent : Array (Option (Nat × Int)) := Array.replicate n none

  for root in [:n] do
    if !visited[root]! then
      visited := visited.set! root true
      dist := dist.set! root 0
      depth := depth.set! root 0
      let mut queue : Array Nat := #[root]
      let mut qHead : Nat := 0

      while qHead < queue.size do
        let u := queue[qHead]!
        qHead := qHead + 1
        let du := dist[u]!
        for (v, w) in adj[u]! do
          if !visited[v]! then
            visited := visited.set! v true
            dist := dist.set! v (du + w)
            depth := depth.set! v (depth[u]! + 1)
            parent := parent.set! v (some (u, w))
            queue := queue.push v
          else if dist[v]! != du + w then
            -- Reconstruct exact simple cycle via BFS-tree LCA:
            -- Walk v -> ... -> lca (reverse tree edges) ++ lca -> ... -> u (forward tree edges) ++ (u -> v, w)
            let mut a := v
            let mut b := u
            let mut upFromV : List Edge := []
            let mut downToU : List Edge := []
            let mut fuel := n + 2
            while a != b && fuel > 0 do
              fuel := fuel - 1
              if depth[a]! >= depth[b]! then
                match parent[a]! with
                | some (pa, wa) =>
                    upFromV := upFromV ++ [{ src := varArr[a]!, dst := varArr[pa]!, weight := -wa }]
                    a := pa
                | none => fuel := 0
              else
                match parent[b]! with
                | some (pb, wb) =>
                    downToU := { src := varArr[pb]!, dst := varArr[b]!, weight := wb } :: downToU
                    b := pb
                | none => fuel := 0
            let closingEdge : Edge := { src := varArr[u]!, dst := varArr[v]!, weight := w }
            let rawCycle : List Edge := upFromV ++ downToU ++ [closingEdge]
            let finalCycle : List Edge :=
              if edgeWeightSum rawCycle < 0 then
                rawCycle
              else
                (rawCycle.reverse).map (fun e => { src := e.dst, dst := e.src, weight := -e.weight })
            let verts : List ScopedVar :=
              match finalCycle with
              | [] => []
              | e0 :: _ => finalCycle.map (·.src) ++ [e0.src]
            return Except.error (verts, finalCycle)

  let mut out : List (ScopedVar × Int) := []
  for i in [:n] do
    out := (varArr[i]!, dist[i]!) :: out
  return Except.ok out.reverse

--------------------------------------------------------------------------------
-- 6.4 FAST PATH 2 (TARJAN + KAHN DAG) & BELLMAN-FORD FALLBACK
--------------------------------------------------------------------------------

/-- O(V+E) Tarjan SCC contraction + Kahn DAG shortest path, with Bellman-Ford fallback. -/
def solveGeneralGraph (vars : List ScopedVar) (edges : List Edge) :
    Except (List ScopedVar × List Edge) (List (ScopedVar × Int)) := Id.run do
  let (varArr, varMap) := indexVars vars
  let n := varArr.size
  if n == 0 then return Except.ok []

  -- Index edges
  let mut idxEdges : Array (Nat × Nat × Int) := #[]
  for e in edges do
    if let (some u, some v) := (varMap[e.src]?, varMap[e.dst]?) then
      idxEdges := idxEdges.push (u, v, e.weight)

  -- Fast Path 2: Contract 0-weight SCCs via Tarjan and attempt Kahn's DAG shortest path
  let sccs := tarjanSCCZero vars edges
  let numC := sccs.length
  let mut compOf : Array Nat := Array.replicate n 0
  let mut ci := 0
  for scc in sccs do
    for sv in scc do
      if let some u := varMap[sv]? then
        compOf := compOf.set! u ci
    ci := ci + 1

  let mut cAdj : Array (Array (Nat × Int)) := Array.replicate numC #[]
  let mut inDeg : Array Nat := Array.replicate numC 0
  let mut hasSelfNeg := false
  let mut selfNegEdge : Option Edge := none

  for (u, v, w) in idxEdges do
    let cu := compOf[u]!
    let cv := compOf[v]!
    if cu == cv then
      if w < 0 then
        hasSelfNeg := true
        selfNegEdge := some { src := varArr[u]!, dst := varArr[v]!, weight := w }
    else
      cAdj := cAdj.set! cu (cAdj[cu]!.push (cv, w))
      inDeg := inDeg.set! cv (inDeg[cv]! + 1)

  if !hasSelfNeg then
    let mut q : Array Nat := #[]
    for c in [:numC] do
      if inDeg[c]! == 0 then
        q := q.push c
    let mut qHead := 0
    let mut order : Array Nat := #[]
    while qHead < q.size do
      let u := q[qHead]!
      qHead := qHead + 1
      order := order.push u
      for (v, _) in cAdj[u]! do
        let nd := inDeg[v]! - 1
        inDeg := inDeg.set! v nd
        if nd == 0 then
          q := q.push v

    if order.size == numC then
      let mut cDist : Array Int := Array.replicate numC 0
      for u in order do
        let du := cDist[u]!
        for (v, w) in cAdj[u]! do
          if du + w < cDist[v]! then
            cDist := cDist.set! v (du + w)
      let mut out : List (ScopedVar × Int) := []
      for i in [:n] do
        out := (varArr[i]!, cDist[compOf[i]!]!) :: out
      return Except.ok out.reverse

  -- Fallback: O(V*E) Bellman-Ford with exact closed negative cycle edge extraction
  let mut dist : Array Int := Array.replicate n 0
  let mut pred : Array (Option (Nat × Int)) := Array.replicate n none

  for _ in [:n - 1] do
    let mut changed := false
    for (u, v, w) in idxEdges do
      if dist[u]! + w < dist[v]! then
        dist := dist.set! v (dist[u]! + w)
        pred := pred.set! v (some (u, w))
        changed := true
    if !changed then break

  let mut conflict : Option Nat := none
  for (u, v, w) in idxEdges do
    if dist[u]! + w < dist[v]! then
      dist := dist.set! v (dist[u]! + w)
      pred := pred.set! v (some (u, w))
      conflict := some v
      break

  match conflict with
  | none =>
      let mut out : List (ScopedVar × Int) := []
      for i in [:n] do
        out := (varArr[i]!, dist[i]!) :: out
      return Except.ok out.reverse
  | some startNode =>
      let mut curr := startNode
      for _ in [:n] do
        match pred[curr]! with
        | some (p, _) => curr := p
        | none => break
      let cycleStart := curr
      let mut cycEdges : List Edge := []
      let mut fuel := n + 1
      let mut done := false
      while !done && fuel > 0 do
        fuel := fuel - 1
        match pred[curr]! with
        | some (p, w) =>
            cycEdges := { src := varArr[p]!, dst := varArr[curr]!, weight := w } :: cycEdges
            curr := p
            if curr == cycleStart then done := true
        | none => done := true
      let verts : List ScopedVar :=
        match cycEdges with
        | [] => []
        | e0 :: _ => cycEdges.map (·.src) ++ [e0.src]
      return Except.error (verts, cycEdges)

def evaluateClause (vars : List ScopedVar) (constraints : List Constraint) :
    Except (List ScopedVar × List Edge) (List (ScopedVar × Int)) :=
  let edges := buildEdges constraints
  if vars.isEmpty then
    Except.ok []
  else if constraints.all (fun c => !c.directed) then
    solveEqualityBFS vars edges
  else
    solveGeneralGraph vars edges

--------------------------------------------------------------------------------
-- 7. SCOPE-PARTITIONED EVALUATION & CERTIFIED ENTRYPOINTS
--------------------------------------------------------------------------------

def extractScopeConstraints (targetScope : Nat) (currentScope : Nat) :
    Formula → List Constraint
  | Formula.atom (Atomic.lt x y) =>
      if currentScope == targetScope then [{ v1 := (y, currentScope), v2 := (x, currentScope), diff := -1, directed := true }] else []
  | Formula.atom (Atomic.eq x y) =>
      if currentScope == targetScope then [{ v1 := (x, currentScope), v2 := (y, currentScope), diff := 0, directed := false }] else []
  | Formula.atom (Atomic.mem x y) =>
      if currentScope == targetScope then [{ v1 := (x, currentScope), v2 := (y, currentScope), diff := 1, directed := false }] else []
  | Formula.atom (Atomic.qpair p x y) =>
      if currentScope == targetScope then
        [{ v1 := (p, currentScope), v2 := (x, currentScope), diff := 0, directed := false },
         { v1 := (p, currentScope), v2 := (y, currentScope), diff := 0, directed := false }]
      else []
  | Formula.atom (Atomic.qproj1 z p) =>
      if currentScope == targetScope then [{ v1 := (z, currentScope), v2 := (p, currentScope), diff := 0, directed := false }] else []
  | Formula.atom (Atomic.qproj2 z p) =>
      if currentScope == targetScope then [{ v1 := (z, currentScope), v2 := (p, currentScope), diff := 0, directed := false }] else []
  | Formula.atom (Atomic.app z u v) =>
      if currentScope == targetScope then
        [{ v1 := (v, currentScope), v2 := (z, currentScope), diff := 0, directed := false },
         { v1 := (v, currentScope), v2 := (u, currentScope), diff := 1, directed := true }]
      else []
  | Formula.atom (Atomic.lam z x t) =>
      if currentScope == targetScope then
        [{ v1 := (x, currentScope), v2 := (t, currentScope), diff := 0, directed := false },
         { v1 := (x, currentScope), v2 := (z, currentScope), diff := 1, directed := true }]
      else []
  | Formula.neg p => extractScopeConstraints targetScope currentScope p
  | Formula.conj p q => extractScopeConstraints targetScope currentScope p ++ extractScopeConstraints targetScope currentScope q
  | Formula.disj p q => extractScopeConstraints targetScope currentScope p ++ extractScopeConstraints targetScope currentScope q
  | Formula.impl p q => extractScopeConstraints targetScope currentScope p ++ extractScopeConstraints targetScope currentScope q
  | Formula.univ n _ p => extractScopeConstraints targetScope n p
  | Formula.exist n _ p => extractScopeConstraints targetScope n p
  | Formula.comp n _ p => extractScopeConstraints targetScope n p

def extractScopeVars (targetScope : Nat) (currentScope : Nat) : Formula → List ScopedVar
  | Formula.atom (Atomic.lt x y) => if currentScope == targetScope then [(x, currentScope), (y, currentScope)] else []
  | Formula.atom (Atomic.eq x y) => if currentScope == targetScope then [(x, currentScope), (y, currentScope)] else []
  | Formula.atom (Atomic.mem x y) => if currentScope == targetScope then [(x, currentScope), (y, currentScope)] else []
  | Formula.atom (Atomic.qpair p x y) => if currentScope == targetScope then [(p, currentScope), (x, currentScope), (y, currentScope)] else []
  | Formula.atom (Atomic.qproj1 z p) => if currentScope == targetScope then [(z, currentScope), (p, currentScope)] else []
  | Formula.atom (Atomic.qproj2 z p) => if currentScope == targetScope then [(z, currentScope), (p, currentScope)] else []
  | Formula.atom (Atomic.app z u v) => if currentScope == targetScope then [(z, currentScope), (u, currentScope), (v, currentScope)] else []
  | Formula.atom (Atomic.lam z x t) => if currentScope == targetScope then [(z, currentScope), (x, currentScope), (t, currentScope)] else []
  | Formula.neg p => extractScopeVars targetScope currentScope p
  | Formula.conj p q => extractScopeVars targetScope currentScope p ++ extractScopeVars targetScope currentScope q
  | Formula.disj p q => extractScopeVars targetScope currentScope p ++ extractScopeVars targetScope currentScope q
  | Formula.impl p q => extractScopeVars targetScope currentScope p ++ extractScopeVars targetScope currentScope q
  | Formula.univ n _ p => extractScopeVars targetScope n p
  | Formula.exist n _ p => extractScopeVars targetScope n p
  | Formula.comp n _ p => extractScopeVars targetScope n p

theorem filter_constraints_eq_extractScope (f : Formula) (scope targetScope : Nat) :
  (extractConstraintsAux scope f).filter (fun c => c.v1.2 == targetScope) = extractScopeConstraints targetScope scope f := by
  induction f generalizing scope
  case atom a =>
    cases a <;>
    (by_cases h : scope = targetScope <;> simp [extractConstraintsAux, extractScopeConstraints, h])
  case neg p ih =>
    simp [extractConstraintsAux, extractScopeConstraints]
    exact ih scope
  case conj p q ih1 ih2 =>
    simp [extractConstraintsAux, extractScopeConstraints, List.filter_append]
    rw [ih1, ih2]
  case disj p q ih1 ih2 =>
    simp [extractConstraintsAux, extractScopeConstraints, List.filter_append]
    rw [ih1, ih2]
  case impl p q ih1 ih2 =>
    simp [extractConstraintsAux, extractScopeConstraints, List.filter_append]
    rw [ih1, ih2]
  case univ n x p ih =>
    simp [extractConstraintsAux, extractScopeConstraints]
    exact ih n
  case exist n x p ih =>
    simp [extractConstraintsAux, extractScopeConstraints]
    exact ih n
  case comp n x p ih =>
    simp [extractConstraintsAux, extractScopeConstraints]
    exact ih n

theorem filter_vars_eq_extractScope (f : Formula) (scope targetScope : Nat) :
  (getFormulaVarsAux scope f).filter (fun v => v.2 == targetScope) = extractScopeVars targetScope scope f := by
  induction f generalizing scope
  case atom a =>
    cases a <;>
    (by_cases h : scope = targetScope <;> simp [getFormulaVarsAux, extractScopeVars, h])
  case neg p ih =>
    simp [getFormulaVarsAux, extractScopeVars]
    rw [ih]
  case conj p q ih1 ih2 =>
    simp [getFormulaVarsAux, extractScopeVars, List.filter_append]
    rw [ih1, ih2]
  case disj p q ih1 ih2 =>
    simp [getFormulaVarsAux, extractScopeVars, List.filter_append]
    rw [ih1, ih2]
  case impl p q ih1 ih2 =>
    simp [getFormulaVarsAux, extractScopeVars, List.filter_append]
    rw [ih1, ih2]
  case univ n x p ih =>
    simp [getFormulaVarsAux, extractScopeVars]
    rw [ih]
  case exist n x p ih =>
    simp [getFormulaVarsAux, extractScopeVars]
    rw [ih]
  case comp n x p ih =>
    simp [getFormulaVarsAux, extractScopeVars]
    rw [ih]

def evalScopes (vars : List ScopedVar) (constraints : List Constraint) (ss : List Nat)
    (accWitness : StratificationWitness) : StratificationResult :=
  match ss with
  | [] => StratificationResult.success accWitness
  | s :: rest =>
    let sVars := vars.filter (fun v => v.2 == s)
    let sConstraints := constraints.filter (fun c => c.v1.2 == s)
    match evaluateClause sVars sConstraints with
    | Except.ok dist =>
        let scopeDist := dist.map (fun ⟨⟨v, _⟩, weight⟩ => (v, weight))
        evalScopes vars constraints rest ((s, scopeDist) :: accWitness)
    | Except.error (cycle, edges) => StratificationResult.failure cycle edges

def evaluateClausePartitioned (vars : List ScopedVar) (constraints : List Constraint) : StratificationResult :=
  let scopes := nub (vars.map (fun v => v.2))
  evalScopes vars constraints scopes []

--------------------------------------------------------------------------------
-- 7.1 TOTAL CONSTRUCTIVE BELLMAN-FORD FALLBACK (CLOSES `StratCert` COMPLETELY)
--------------------------------------------------------------------------------

/-- Materializes a total potential function `dist` on `verts` into a `StratificationWitness`. -/
def materializeWitness (verts : List ScopedVar) (dist : ScopedVar → Int) : StratificationWitness :=
  let scopes := nub (verts.map Prod.snd)
  scopes.map fun s =>
    let sVars := (verts.filter (fun v => v.2 == s)).map Prod.fst
    (s, sVars.map fun x => (x, dist (x, s)))

def bfInit : ScopedVar → Int × List Edge := fun _ => (0, [])

def bfRelaxStep (prev : ScopedVar → Int × List Edge) (cur : ScopedVar → Int × List Edge) (e : Edge) :
    ScopedVar → Int × List Edge :=
  let (du, pu) := prev e.src
  let (dv, _) := cur e.dst
  if du + e.weight < dv then
    fun v => if v == e.dst then (du + e.weight, pu ++ [e]) else cur v
  else
    cur

def bfRelaxPass (edges : List Edge) (prev : ScopedVar → Int × List Edge) : ScopedVar → Int × List Edge :=
  edges.foldl (bfRelaxStep prev) prev

def bfRelaxN (edges : List Edge) : Nat → (ScopedVar → Int × List Edge)
  | 0 => bfInit
  | k + 1 => bfRelaxPass edges (bfRelaxN edges k)

/-- Splits `p` at the first edge whose destination equals `target`. -/
def splitAtDst (target : ScopedVar) : List Edge → Option (List Edge × List Edge)
  | [] => none
  | e :: es =>
      if e.dst == target then
        some ([e], es)
      else
        match splitAtDst target es with
        | some (c, suff) => some (e :: c, suff)
        | none => none

theorem splitAtDst_spec (target : ScopedVar) (p : List Edge) (c suff : List Edge)
    (h : splitAtDst target p = some (c, suff)) :
    c ++ suff = p ∧ 0 < c.length := by
  induction p generalizing c suff with
  | nil => simp [splitAtDst] at h
  | cons e es ih =>
      unfold splitAtDst at h
      split at h
      · injection h with hpair
        injection hpair with hc hsuff
        subst hc hsuff
        simp
      · cases hrec : splitAtDst target es with
        | none => rw [hrec] at h; contradiction
        | some res =>
            rcases res with ⟨c', suff'⟩
            rw [hrec] at h
            injection h with hpair
            injection hpair with hc hsuff
            subst hc hsuff
            have ⟨happ, hpos⟩ := ih c' suff' hrec
            exact ⟨by simp [happ], by simp⟩

/-- Splits a walk `p` into `(pref, cyc, suff)` where `cyc` is a non-empty closed cycle. -/
def findCycleSplit : List Edge → Option (List Edge × List Edge × List Edge)
  | [] => none
  | e :: es =>
      match splitAtDst e.src (e :: es) with
      | some (cyc, suff) => some ([], cyc, suff)
      | none =>
          match findCycleSplit es with
          | some (pref, cyc, suff) => some (e :: pref, cyc, suff)
          | none => none

theorem findCycleSplit_spec (p pref cyc suff : List Edge)
    (h : findCycleSplit p = some (pref, cyc, suff)) :
    pref ++ cyc ++ suff = p ∧ 0 < cyc.length := by
  induction p generalizing pref cyc suff with
  | nil => simp [findCycleSplit] at h
  | cons e es ih =>
      unfold findCycleSplit at h
      cases hsp : splitAtDst e.src (e :: es) with
      | some res =>
          rcases res with ⟨c', suff'⟩
          rw [hsp] at h
          injection h with hpair
          injection hpair with hpref hrest
          injection hrest with hcyc hsuff
          subst hpref hcyc hsuff
          have ⟨happ, hpos⟩ := splitAtDst_spec e.src (e :: es) c' suff' hsp
          exact ⟨by simpa using happ, hpos⟩
      | none =>
          rw [hsp] at h
          cases hrec : findCycleSplit es with
          | none => rw [hrec] at h; contradiction
          | some res =>
              rcases res with ⟨pref', cyc', suff'⟩
              rw [hrec] at h
              injection h with hpair
              injection hpair with hpref hrest
              injection hrest with hcyc hsuff
              subst hpref hcyc hsuff
              have ⟨happ, hpos⟩ := ih pref' cyc' suff' hrec
              exact ⟨by simpa [List.cons_append] using congrArg (e :: ·) happ, hpos⟩

theorem findCycleSplit_splice_lt (p pref cyc suff : List Edge)
    (h : findCycleSplit p = some (pref, cyc, suff)) :
    (pref ++ suff).length < p.length := by
  have ⟨happ, hpos⟩ := findCycleSplit_spec p pref cyc suff h
  have hlen : (pref ++ cyc ++ suff).length = p.length := congrArg List.length happ
  simp only [List.length_append] at hlen ⊢
  omega

/-- Structurally recursive cycle extractor splicing out non-negative cycles up to `fuel` steps. -/
def extractNegCycleFuel : Nat → List Edge → List Edge
  | 0, _ => []
  | fuel + 1, p =>
      match findCycleSplit p with
      | none => []
      | some (pref, cyc, suff) =>
          if edgeWeightSum cyc < 0 then
            cyc
          else
            extractNegCycleFuel fuel (pref ++ suff)

/-- Iteratively splices out non-negative cycles from a witness walk until a strictly negative cycle is found. -/
def extractNegCycle (p : List Edge) : List Edge :=
  extractNegCycleFuel p.length p

/--
Total constructive Bellman-Ford solver guaranteed (proved in `NfValidate.TotalCertification`)
to return either a verified witness (`verifyWitness w edges = true`) or a verified negative
cycle (`verifyNegativeCycle cyc edges = true`). Used as the mathematically unreachable
fallback behind the fast O(V+E) solver so `checkStratCertified` is total without `uncertified`.
-/
def solveBellmanFordFallback (edges : List Edge) : StratCert :=
  let verts := nub (edges.foldr (fun e acc => e.src :: e.dst :: acc) [])
  let n := verts.length
  let st := bfRelaxN edges n
  match edges.find? (fun e => decide ((st e.src).1 + e.weight < (st e.dst).1)) with
  | none =>
      StratCert.valid (materializeWitness verts (fun v => (st v).1))
  | some e =>
      StratCert.invalid (extractNegCycle ((st e.src).2 ++ [e]))

/--
Runs `desugarFormula cfg f`, solves the resulting pure 1937 Quine constraint graph via
the fast O(V+E) / Tarjan-DAG / Bellman-Ford pipeline, and certifies the output via
`verifyWitness` (SAT) or `verifyNegativeCycle` (UNSAT), falling back to the formally
verified total `solveBellmanFordFallback` so `StratCert` is total with zero `uncertified`.
-/
def checkStratCertified (cfg : EvalConfig) (f : Formula) : StratCert :=
  let desugared := desugarFormula cfg f
  let constraints := extractConstraints desugared
  let edges := buildEdges constraints
  let vars := getFormulaVars desugared
  match evaluateClausePartitioned vars constraints with
  | StratificationResult.success w =>
      if verifyWitness w edges then
        StratCert.valid w
      else
        solveBellmanFordFallback edges
  | StratificationResult.failure _ cycEdges =>
      if verifyNegativeCycle cycEdges edges then
        StratCert.invalid cycEdges
      else
        solveBellmanFordFallback edges

def evaluateFormulaWithConfig (cfg : EvalConfig) (f : Formula) : StratificationResult :=
  match checkStratCertified cfg f with
  | StratCert.valid w => StratificationResult.success w
  | StratCert.invalid cycEdges =>
      let verts := match cycEdges with
        | [] => []
        | e0 :: _ => cycEdges.map (·.src) ++ [e0.src]
      StratificationResult.failure verts cycEdges

/-- Pure strict Quine weak stratification (no SC exemptions). -/
def evaluateStratification (f : Formula) : StratificationResult :=
  evaluateFormulaWithConfig EvalConfig.strict f

/-- Default evaluation with pre-registered Universal Set constant `V` outside comprehensions. -/
def evaluateFullFormula (f : Formula) : StratificationResult :=
  evaluateFormulaWithConfig EvalConfig.default f

def checkStratWithConfig (cfg : EvalConfig) (f : Formula) : Option StratificationWitness :=
  match checkStratCertified cfg f with
  | StratCert.valid w => some w
  | _ => none

/-- Comprehension stratification check (always strict: `EvalConfig.strict`). -/
def checkStrat (f : Formula) : Option StratificationWitness :=
  checkStratWithConfig EvalConfig.strict f

--------------------------------------------------------------------------------
-- 8. FORMULA NORMALIZATION HELPERS (USED BY ITP `simp` TACTIC)
--------------------------------------------------------------------------------

def formulaSize : Formula → Nat
  | Formula.atom _ => 1
  | Formula.neg p => 1 + formulaSize p
  | Formula.conj p q => 1 + formulaSize p + formulaSize q
  | Formula.disj p q => 1 + formulaSize p + formulaSize q
  | Formula.impl p q => 1 + formulaSize p + formulaSize q
  | Formula.univ _ _ p => 1 + formulaSize p
  | Formula.exist _ _ p => 1 + formulaSize p
  | Formula.comp _ _ p => 1 + formulaSize p

@[simp] theorem size_atom (a) : formulaSize (Formula.atom a) = 1 := rfl
@[simp] theorem size_neg (p) : formulaSize (Formula.neg p) = 1 + formulaSize p := rfl
@[simp] theorem size_conj (p q) : formulaSize (Formula.conj p q) = 1 + formulaSize p + formulaSize q := rfl
@[simp] theorem size_disj (p q) : formulaSize (Formula.disj p q) = 1 + formulaSize p + formulaSize q := rfl
@[simp] theorem size_impl (p q) : formulaSize (Formula.impl p q) = 1 + formulaSize p + formulaSize q := rfl
@[simp] theorem size_univ (n x p) : formulaSize (Formula.univ n x p) = 1 + formulaSize p := rfl
@[simp] theorem size_exist (n x p) : formulaSize (Formula.exist n x p) = 1 + formulaSize p := rfl
@[simp] theorem size_comp (n x p) : formulaSize (Formula.comp n x p) = 1 + formulaSize p := rfl

@[simp] theorem size_pos (f : Formula) : 0 < formulaSize f := by
  cases f <;> simp <;> omega

def pushNeg : Formula → Formula
  | Formula.neg (Formula.neg p) =>
      have : formulaSize p < formulaSize (Formula.neg (Formula.neg p)) := by simp; omega
      pushNeg p
  | Formula.neg (Formula.conj p q) =>
      have : formulaSize (Formula.neg p) < formulaSize (Formula.neg (Formula.conj p q)) := by simp <;> omega
      have : formulaSize (Formula.neg q) < formulaSize (Formula.neg (Formula.conj p q)) := by simp <;> omega
      Formula.disj (pushNeg (Formula.neg p)) (pushNeg (Formula.neg q))
  | Formula.neg (Formula.disj p q) =>
      have : formulaSize (Formula.neg p) < formulaSize (Formula.neg (Formula.disj p q)) := by simp <;> omega
      have : formulaSize (Formula.neg q) < formulaSize (Formula.neg (Formula.disj p q)) := by simp <;> omega
      Formula.conj (pushNeg (Formula.neg p)) (pushNeg (Formula.neg q))
  | Formula.neg (Formula.impl p q) =>
      have : formulaSize p < formulaSize (Formula.neg (Formula.impl p q)) := by simp <;> omega
      have : formulaSize (Formula.neg q) < formulaSize (Formula.neg (Formula.impl p q)) := by simp <;> omega
      Formula.conj (pushNeg p) (pushNeg (Formula.neg q))
  | Formula.neg (Formula.univ n x p) =>
      have : formulaSize (Formula.neg p) < formulaSize (Formula.neg (Formula.univ n x p)) := by simp <;> omega
      Formula.exist n x (pushNeg (Formula.neg p))
  | Formula.neg (Formula.exist n x p) =>
      have : formulaSize (Formula.neg p) < formulaSize (Formula.neg (Formula.exist n x p)) := by simp <;> omega
      Formula.univ n x (pushNeg (Formula.neg p))
  | Formula.impl p q =>
      have : formulaSize (Formula.neg p) < formulaSize (Formula.impl p q) := by simp <;> omega
      have : formulaSize q < formulaSize (Formula.impl p q) := by simp <;> omega
      Formula.disj (pushNeg (Formula.neg p)) (pushNeg q)
  | Formula.univ n x p =>
      have : formulaSize p < formulaSize (Formula.univ n x p) := by simp <;> omega
      Formula.univ n x (pushNeg p)
  | Formula.exist n x p =>
      have : formulaSize p < formulaSize (Formula.exist n x p) := by simp <;> omega
      Formula.exist n x (pushNeg p)
  | Formula.comp n x p =>
      have : formulaSize p < formulaSize (Formula.comp n x p) := by simp <;> omega
      Formula.comp n x (pushNeg p)
  | Formula.conj p q =>
      have : formulaSize p < formulaSize (Formula.conj p q) := by simp <;> omega
      have : formulaSize q < formulaSize (Formula.conj p q) := by simp <;> omega
      Formula.conj (pushNeg p) (pushNeg q)
  | Formula.disj p q =>
      have : formulaSize p < formulaSize (Formula.disj p q) := by simp <;> omega
      have : formulaSize q < formulaSize (Formula.disj p q) := by simp <;> omega
      Formula.disj (pushNeg p) (pushNeg q)
  | Formula.neg p => Formula.neg p
  | p => p
termination_by f => formulaSize f
decreasing_by
  all_goals assumption

def distributeAnd : Formula → Formula → Formula
  | Formula.disj p1 p2, q =>
      have : formulaSize p1 + formulaSize q < formulaSize (Formula.disj p1 p2) + formulaSize q := by rw [size_disj]; omega
      have : formulaSize p2 + formulaSize q < formulaSize (Formula.disj p1 p2) + formulaSize q := by rw [size_disj]; omega
      Formula.disj (distributeAnd p1 q) (distributeAnd p2 q)
  | p, Formula.disj q1 q2 =>
      have : formulaSize p + formulaSize q1 < formulaSize p + formulaSize (Formula.disj q1 q2) := by rw [size_disj]; omega
      have : formulaSize p + formulaSize q2 < formulaSize p + formulaSize (Formula.disj q1 q2) := by rw [size_disj]; omega
      Formula.disj (distributeAnd p q1) (distributeAnd p q2)
  | p, q => Formula.conj p q
termination_by p q => formulaSize p + formulaSize q
decreasing_by
  all_goals assumption

def toDNFForm : Formula → Formula
  | Formula.conj p q => distributeAnd (toDNFForm p) (toDNFForm q)
  | Formula.disj p q => Formula.disj (toDNFForm p) (toDNFForm q)
  | Formula.univ n x p => Formula.univ n x (toDNFForm p)
  | Formula.exist n x p => Formula.exist n x (toDNFForm p)
  | Formula.comp n x p => Formula.comp n x (toDNFForm p)
  | p => p

--------------------------------------------------------------------------------
-- 9. UNIFIED NFI / NFP SUBSYSTEM CLASSIFICATION & DIAGNOSTICS
--------------------------------------------------------------------------------

/--
Unified subsystem classifier matching `monist-core::GraphArena::classify_subsystems`.
Given a `StratificationWitness` and optional target base variable (defaulting to
the maximum weight among free variables in each scope, or all variables if none
are free), returns `(isNFP, isNFI)`.
-/
def classifySubsystems (w : StratificationWitness) (baseVar : Option Var := none) : Bool × Bool :=
  let checkScope (l : List (Var × Int)) : Bool × Bool :=
    match l with
    | [] => (true, true)
    | _ =>
      let baseW : Int :=
        match baseVar with
        | some bv => lookupVarWeight l bv
        | none =>
            let freeWeights := l.filterMap (fun (v, wt) =>
              match v with
              | Var.bound _ | Var.stCanBound _ _ => none
              | _ => some wt)
            let pool := if freeWeights.isEmpty then l.map (·.2) else freeWeights
            match pool with
            | [] => 0
            | hd :: tl => tl.foldl (fun acc x => if x > acc then x else acc) hd
      let isNFI := l.all (fun (_, wt) => wt <= baseW + 1)
      let isNFP := l.all (fun (v, wt) =>
        match v with
        | Var.bound _ | Var.stCanBound _ _ => wt <= baseW
        | _ => wt <= baseW + 1)
      (isNFP, isNFI)
  w.foldl (fun (accNFP, accNFI) (_, l) =>
    let (nfp, nfi) := checkScope l
    (accNFP && nfp, accNFI && nfi)
  ) (true, true)

def satisfiesNFI (w : StratificationWitness) (baseVar : Option Var := some (Var.bound 0)) : Bool :=
  (classifySubsystems w baseVar).2

def satisfiesNFP (w : StratificationWitness) (baseVar : Option Var := some (Var.bound 0)) : Bool :=
  (classifySubsystems w baseVar).1

def scopedVarToString (sv : ScopedVar) : String :=
  let (v, scope) := sv
  let vStr := match v with
    | Var.free s => s
    | Var.bound n => s!"_{n}"
    | Var.constOcc c i => s!"{c}#{i}"
    | Var.stCanFree x i => s!"{x}#{i}"
    | Var.stCanBound k i => s!"_{k}#{i}"
  s!"{vStr}@{scope}"

def cycleToPairs (c : List ScopedVar) : List (ScopedVar × ScopedVar) :=
  let rec go (lst : List ScopedVar) : List (ScopedVar × ScopedVar) :=
    match lst with
    | [] => []
    | [_] => []
    | x :: y :: rest => (x, y) :: go (y :: rest)
  match c with
  | [] => []
  | [x] => [(x, x)]
  | lst => go lst

def findWeight (src dst : ScopedVar) (edges : List Edge) : Int :=
  let candidateEdges := edges.filter (fun e => e.src == src && e.dst == dst)
  let edge := candidateEdges.foldl (fun minOpt e =>
    match minOpt with
    | none => some e
    | some min_e => if e.weight < min_e.weight then some e else some min_e
  ) (none : Option Edge)
  match edge with
  | some e => e.weight
  | none => 0

def formatDetailedCycle (c : List ScopedVar) (edges : List Edge) : String :=
  let pairs := cycleToPairs c
  let pathStrings := pairs.map (fun (src, dst) =>
    let w := findWeight src dst edges
    if w == 1 then s!"{scopedVarToString src} ∈ {scopedVarToString dst} (+1)"
    else if w == 0 then s!"{scopedVarToString src} = {scopedVarToString dst} (0)"
    else s!"{scopedVarToString dst} ∈ {scopedVarToString src} ({w})"
  )
  let pathStr := String.intercalate " → " pathStrings
  if pairs.length > 0 then
    let startVar := match c with | x :: _ => x | [] => (Var.bound 0, 0)
    let totalWeight := pairs.foldl (fun acc (s, d) => acc + findWeight s d edges) 0
    let req := s!"l({scopedVarToString startVar}) ≤ l({scopedVarToString startVar}) + {totalWeight}"
    s!"Contradiction Path: {pathStr}\n  Requires {req}"
  else
    pathStr

def phi_N : Formula :=
  Formula.univ 1 "s" (
    Formula.mem (Var.bound 1) (Var.bound 0)
  )

def nfMain : IO Unit := do
  IO.println "Running NFI vs NFP Diagnostics"
  match checkStrat phi_N with
  | some w =>
      IO.println "Stratification Successful (General Weak Stratification)."
      IO.println s!"Witness: {reprStr w}"
      let baseWeight := lookupVarWeight (lookupScope w 1) (Var.bound 1)
      IO.println s!"Base Element (n) Weight: {baseWeight}"
      let (nfpPass, nfiPass) := classifySubsystems w (some (Var.bound 1))
      IO.println s!"NFI (Impredicative) Check: {if nfiPass then "PASS" else "FAIL"}"
      IO.println s!"NFP (Predicative) Check: {if nfpPass then "PASS" else "FAIL"}"
      if nfiPass && not nfpPass then
        IO.println "Diagnostic SUCCESS: Natural numbers successfully route in NFI but are rejected in NFP!"
      else
        IO.println "Diagnostic FAILED to distinguish NFI and NFP correctly."
  | none =>
      IO.println "Stratification Failed entirely."
