import UntypedComb.Core
import UntypedComb.Topological
import UntypedComb.CombLib.Booleans
import NfValidate

namespace UntypedComb

/-- Checks whether free variable `v` occurs inside a combinator term. -/
def containsVar (v : String) : Comb → Bool
  | Comb.var s => s == v
  | Comb.app a b => containsVar v a || containsVar v b
  | Comb.t_inject inner => containsVar v inner
  | Comb.lazy_thunk _ inner => containsVar v inner
  | _ => false

/--
Schönfinkel SKI bracket abstraction (`λv. body`), eliminating variable `v`
without variable capture (mirrors `monist-comb::ir::Comb::abstract_var`).
-/
def abstractVar (v : String) : Comb → Comb
  | Comb.var s =>
      if s == v then Comb.I else Comb.app Comb.K (Comb.var s)
  | Comb.app left right =>
      if !containsVar v left && !containsVar v right then
        Comb.app Comb.K (Comb.app left right)
      else if !containsVar v left then
        match right with
        | Comb.var s => if s == v then left else Comb.app (Comb.app Comb.S (Comb.app Comb.K left)) (abstractVar v right)
        | _ => Comb.app (Comb.app Comb.S (Comb.app Comb.K left)) (abstractVar v right)
      else
        Comb.app (Comb.app Comb.S (abstractVar v left)) (abstractVar v right)
  | Comb.t_inject inner =>
      if containsVar v inner then
        Comb.t_inject (abstractVar v inner)
      else
        Comb.app Comb.K (Comb.t_inject inner)
  | Comb.lazy_thunk k inner =>
      if containsVar v inner then
        Comb.lazy_thunk k (abstractVar v inner)
      else
        Comb.app Comb.K (Comb.lazy_thunk k inner)
  | other => Comb.app Comb.K other

def translateVarWithEnv (env : List String) : Var → Comb
  | Var.free s => Comb.var s
  | Var.bound n =>
      match env[n]? with
      | some key => Comb.var key
      | none => Comb.var s!"_{n}"
  | Var.constOcc c i => Comb.var s!"{c}#{i}"
  | Var.stCanFree x i => Comb.var s!"{x}#{i}"
  | Var.stCanBound k i => Comb.var s!"_{k}#{i}"

def translateVar : Var → Comb :=
  translateVarWithEnv []

def trueComb : Comb := Booleans.tru
def falseComb : Comb := Booleans.fls
def notComb : Comb := Booleans.not
def andComb : Comb := Booleans.and
def orComb : Comb := Booleans.or

def eqComb : Comb := Comb.terminal "EQ"
def memComb : Comb := Comb.terminal "MEM"
def ltComb : Comb := Comb.terminal "LT"
def qpairComb : Comb := Comb.terminal "QPAIR"
def qproj1Comb : Comb := Comb.terminal "QPROJ1"
def qproj2Comb : Comb := Comb.terminal "QPROJ2"
def implComb : Comb := Comb.terminal "IMPL"
def forallComb : Comb := Comb.terminal "FORALL"
def existsComb : Comb := Comb.terminal "EXISTS"

def translateAtomicWithEnv (env : List String) : Atomic → Comb
  | Atomic.eq x y => Comb.app (Comb.app eqComb (translateVarWithEnv env x)) (translateVarWithEnv env y)
  | Atomic.mem x y => Comb.app (Comb.app memComb (translateVarWithEnv env x)) (translateVarWithEnv env y)
  | Atomic.lt x y => Comb.app (Comb.app ltComb (translateVarWithEnv env x)) (translateVarWithEnv env y)
  | Atomic.qpair p x y => Comb.app (Comb.app (Comb.app qpairComb (translateVarWithEnv env p)) (translateVarWithEnv env x)) (translateVarWithEnv env y)
  | Atomic.qproj1 z p => Comb.app (Comb.app qproj1Comb (translateVarWithEnv env z)) (translateVarWithEnv env p)
  | Atomic.qproj2 z p => Comb.app (Comb.app qproj2Comb (translateVarWithEnv env z)) (translateVarWithEnv env p)
  | Atomic.app z u v => Comb.app (Comb.app (Comb.app (Comb.terminal "APP") (translateVarWithEnv env z)) (translateVarWithEnv env u)) (translateVarWithEnv env v)
  | Atomic.lam z x t => Comb.app (Comb.app (Comb.app (Comb.terminal "LAM") (translateVarWithEnv env z)) (translateVarWithEnv env x)) (translateVarWithEnv env t)

def translateAtomic : Atomic → Comb :=
  translateAtomicWithEnv []

private def translateFormulaAux (env : List String) (thunkFuel : Option Nat) : Formula → Comb
  | Formula.atom a => translateAtomicWithEnv env a
  | Formula.neg f => Comb.app notComb (translateFormulaAux env thunkFuel f)
  | Formula.conj f1 f2 => Comb.app (Comb.app andComb (translateFormulaAux env thunkFuel f1)) (translateFormulaAux env thunkFuel f2)
  | Formula.disj f1 f2 => Comb.app (Comb.app orComb (translateFormulaAux env thunkFuel f1)) (translateFormulaAux env thunkFuel f2)
  | Formula.impl f1 f2 => Comb.app (Comb.app implComb (translateFormulaAux env thunkFuel f1)) (translateFormulaAux env thunkFuel f2)
  | Formula.univ _ s f =>
      let key := s!"__b_{env.length}_{s}"
      let body := abstractVar key (translateFormulaAux (key :: env) thunkFuel f)
      let wrapped := match thunkFuel with | some k => Comb.lazy_thunk k body | none => body
      Comb.app forallComb wrapped
  | Formula.exist _ s f =>
      let key := s!"__b_{env.length}_{s}"
      let body := abstractVar key (translateFormulaAux (key :: env) thunkFuel f)
      let wrapped := match thunkFuel with | some k => Comb.lazy_thunk k body | none => body
      Comb.app existsComb wrapped
  | Formula.comp _ s f =>
      let key := s!"__b_{env.length}_{s}"
      let body := abstractVar key (translateFormulaAux (key :: env) thunkFuel f)
      match thunkFuel with | some k => Comb.lazy_thunk k body | none => body

/-- Compiles a formula into variable-free SKI combinators via genuine bracket abstraction. -/
def translateFormula (f : Formula) : Comb :=
  translateFormulaAux [] none f

/--
Compiles a formula into SKI combinators wrapping quantified/comprehension bodies in
fuel-bounded Okasaki suspensions (`Comb.lazy_thunk kLimit`, parity with `monist-comb`'s `Comb::Susp`).
-/
def compileWithThunks (f : Formula) (kLimit : Nat) : Comb :=
  translateFormulaAux [] (some kLimit) f

/-- Extracts genuine integer weights from a certified `StratificationWitness`. -/
def getWeightFromWitness (w : StratificationWitness) (scope : Nat) (v : Var) : Int :=
  lookupVarWeight (lookupScope w scope) v

/-- Dynamic distance map backed by a live `NfValidate` Bellman-Ford stratification witness. -/
def buildDynamicDistanceMap (w : StratificationWitness) (scope : Nat) : Comb → Option Int
  | Comb.var s =>
      if s.startsWith "_" then
        match (s.drop 1).toString.toNat? with
        | some n => some (getWeightFromWitness w scope (Var.bound n))
        | none => some (getWeightFromWitness w scope (Var.free s))
      else
        some (getWeightFromWitness w scope (Var.free s))
  | Comb.t_inject c =>
      match buildDynamicDistanceMap w scope c with
      | some w_c => some (w_c + 1)
      | none => none
  | Comb.lazy_thunk _ c =>
      buildDynamicDistanceMap w scope c
  | Comb.app f x =>
      match buildDynamicDistanceMap w scope f, buildDynamicDistanceMap w scope x with
      | some wf, some _ => some wf
      | some wf, none => some wf
      | none, some wx => some wx
      | none, none => none
  | _ => some 0

def compileAndTWeaken (f : Formula) (w : StratificationWitness) (scope : Nat) : Comb :=
  let c := translateFormula f
  let distMap := buildDynamicDistanceMap w scope
  algorithmicTWeaking c distMap

end UntypedComb
