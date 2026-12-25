import Init.Data.List.Basic
import NfValidate

/-!
# ParseStrat.Parser: Unified Canonical Parser (1-to-1 Parity with `monist-parser`)

Implements the exact same lexer, precedence, associativity, De Bruijn binding,
monotonic scope allocation, set comprehension/literal desugaring, built-in
`QPair`/`QProj1`/`QProj2` predicates, `subset`/`⊆` desugaring, macro expansion,
and strict EOF/error checking as `crates/monist-parser`.
-/

namespace ParseStrat.Parser

inductive Token where
  | var : String → Token
  | lt : Token
  | eq : Token
  | mem : Token
  | subset : Token
  | neg : Token
  | conj : Token
  | disj : Token
  | impl : Token
  | iff : Token
  | lparen : Token
  | rparen : Token
  | lbrace : Token
  | rbrace : Token
  | bar : Token
  | dot : Token
  | comma : Token
  | forall_tok : Token
  | exists_tok : Token
  deriving Repr, BEq, Inhabited

private def isIdentStart (c : Char) : Bool :=
  c.isAlpha || c == '_'

private def isIdentCont (c : Char) : Bool :=
  c.isAlphanum || c == '_'

def tokenizeChecked (s : String) (maxBytes : Nat := 50000) (maxTokens : Nat := 10000) :
    Except String (List Token) :=
  if s.utf8ByteSize > maxBytes then
    Except.error s!"Budget exceeded: Input Too Large ({s.utf8ByteSize} > {maxBytes} bytes)"
  else
    let rec go (fuel : Nat) (cs : List Char) (acc : List Token) (count : Nat) : Except String (List Token) :=
      match fuel with
      | 0 => Except.error "Budget exceeded: Lexer iteration bound reached"
      | fuel' + 1 =>
      if count > maxTokens then
        Except.error s!"Budget exceeded: Token Limit Exceeded (> {maxTokens} tokens)"
      else
        match cs with
        | [] => Except.ok acc.reverse
        | ' ' :: rest | '\t' :: rest | '\n' :: rest | '\r' :: rest => go fuel' rest acc count
        | '<' :: '-' :: '>' :: rest => go fuel' rest (Token.iff :: acc) (count + 1)
        | '-' :: '>' :: rest => go fuel' rest (Token.impl :: acc) (count + 1)
        | '/' :: '\\' :: rest => go fuel' rest (Token.conj :: acc) (count + 1)
        | '\\' :: '/' :: rest => go fuel' rest (Token.disj :: acc) (count + 1)
        | '(' :: rest => go fuel' rest (Token.lparen :: acc) (count + 1)
        | ')' :: rest => go fuel' rest (Token.rparen :: acc) (count + 1)
        | '{' :: rest => go fuel' rest (Token.lbrace :: acc) (count + 1)
        | '}' :: rest => go fuel' rest (Token.rbrace :: acc) (count + 1)
        | '|' :: rest => go fuel' rest (Token.bar :: acc) (count + 1)
        | '.' :: rest => go fuel' rest (Token.dot :: acc) (count + 1)
        | ',' :: rest => go fuel' rest (Token.comma :: acc) (count + 1)
        | '=' :: rest => go fuel' rest (Token.eq :: acc) (count + 1)
        | '<' :: rest => go fuel' rest (Token.lt :: acc) (count + 1)
        | '~' :: rest | '¬' :: rest => go fuel' rest (Token.neg :: acc) (count + 1)
        | '∀' :: rest => go fuel' rest (Token.forall_tok :: acc) (count + 1)
        | '∃' :: rest => go fuel' rest (Token.exists_tok :: acc) (count + 1)
        | '∧' :: rest | '&' :: rest => go fuel' rest (Token.conj :: acc) (count + 1)
        | '∨' :: rest => go fuel' rest (Token.disj :: acc) (count + 1)
        | '→' :: rest => go fuel' rest (Token.impl :: acc) (count + 1)
        | '↔' :: rest => go fuel' rest (Token.iff :: acc) (count + 1)
        | '∈' :: rest => go fuel' rest (Token.mem :: acc) (count + 1)
        | '⊆' :: rest => go fuel' rest (Token.subset :: acc) (count + 1)
        | c :: rest =>
            if isIdentStart c then
              let (varTail, rest') := rest.span isIdentCont
              let v := String.ofList (c :: varTail)
              let tok :=
                if v == "forall" then Token.forall_tok
                else if v == "exists" then Token.exists_tok
                else if v == "in" || v == "e" then Token.mem
                else Token.var v
              go fuel' rest' (tok :: acc) (count + 1)
            else
              Except.error s!"Syntax error: Unexpected character '{c}'"
    let chars := s.toList
    go (chars.length + 1) chars [] 0

structure ParseState where
  tokens : Array Token
  cursor : Nat := 0
  boundVars : List String := [] -- head is most recent binder (Bound 0)
  nextScopeId : Nat := 1
  nextSynthId : Nat := 0
  depth : Nat := 0
  maxDepth : Nat := 500
  nodeCount : Nat := 0
  maxNodes : Nat := 20000
  macros : List (String × List String × Formula) := []

abbrev ParseM := StateT ParseState (Except String)

private def curTok : ParseM (Option Token) := do
  let st ← get
  return st.tokens[st.cursor]?

private def peekTok (offset : Nat) : ParseM (Option Token) := do
  let st ← get
  return st.tokens[st.cursor + offset]?

private def advanceTok : ParseM Unit := do
  modify fun st => { st with cursor := st.cursor + 1 }

private def matchTok (t : Token) : ParseM Bool := do
  if (← curTok) == some t then
    advanceTok
    return true
  else
    return false

private def expectTok (t : Token) (ctx : String) : ParseM Unit := do
  if ← matchTok t then
    return ()
  else
    let got ← curTok
    throw s!"Syntax error: Expected {reprStr t} {ctx}, found {reprStr got}"

private def enterDepth : ParseM Unit := do
  let st ← get
  let nd := st.depth + 1
  if nd > st.maxDepth then
    throw s!"Budget exceeded: Nesting Limit Exceeded (> {st.maxDepth})"
  set { st with depth := nd }

private def leaveDepth : ParseM Unit := do
  modify fun st => { st with depth := st.depth - 1 }

private def allocNode (f : Formula) : ParseM Formula := do
  let st ← get
  let nc := st.nodeCount + 1
  if nc > st.maxNodes then
    throw s!"Budget exceeded: AST Node Limit Exceeded (> {st.maxNodes})"
  set { st with nodeCount := nc }
  return f

private def freshScope : ParseM Nat := do
  let st ← get
  set { st with nextScopeId := st.nextScopeId + 1 }
  return st.nextScopeId

private def freshSynth (prefixName : String) : ParseM Var := do
  let st ← get
  set { st with nextSynthId := st.nextSynthId + 1 }
  return Var.free s!"{prefixName}_{st.nextSynthId}"

private def resolveVar (name : String) : ParseM Var := do
  let st ← get
  match st.boundVars.findIdx? (fun v => v == name) with
  | some idx => return Var.bound idx
  | none => return Var.free name

private def shiftBoundVar (v : Var) (delta : Nat) : Var :=
  match v with
  | Var.bound k => Var.bound (k + delta)
  | Var.stCanBound k i => Var.stCanBound (k + delta) i
  | other => other

private def expandMacroAux (params : List String) (args : List Var) (binderDepth : Nat) :
    Formula → ParseM Formula
  | Formula.atom a =>
      let mapV : Var → Var
        | Var.free s =>
            match params.zip args |>.find? (fun (k, _) => k == s) with
            | some (_, v') => shiftBoundVar v' binderDepth
            | none => Var.free s
        | v => v
      let a' := match a with
        | Atomic.lt x y => Atomic.lt (mapV x) (mapV y)
        | Atomic.eq x y => Atomic.eq (mapV x) (mapV y)
        | Atomic.mem x y => Atomic.mem (mapV x) (mapV y)
        | Atomic.qpair p x y => Atomic.qpair (mapV p) (mapV x) (mapV y)
        | Atomic.qproj1 z p => Atomic.qproj1 (mapV z) (mapV p)
        | Atomic.qproj2 z p => Atomic.qproj2 (mapV z) (mapV p)
        | Atomic.app z u v => Atomic.app (mapV z) (mapV u) (mapV v)
        | Atomic.lam z x t => Atomic.lam (mapV z) (mapV x) (mapV t)
      allocNode (Formula.atom a')
  | Formula.neg p => do
      let p' ← expandMacroAux params args binderDepth p
      allocNode (Formula.neg p')
  | Formula.conj p q => do
      let p' ← expandMacroAux params args binderDepth p
      let q' ← expandMacroAux params args binderDepth q
      allocNode (Formula.conj p' q')
  | Formula.disj p q => do
      let p' ← expandMacroAux params args binderDepth p
      let q' ← expandMacroAux params args binderDepth q
      allocNode (Formula.disj p' q')
  | Formula.impl p q => do
      let p' ← expandMacroAux params args binderDepth p
      let q' ← expandMacroAux params args binderDepth q
      allocNode (Formula.impl p' q')
  | Formula.univ _ x p => do
      let s ← freshScope
      let p' ← expandMacroAux params args (binderDepth + 1) p
      allocNode (Formula.univ s x p')
  | Formula.exist _ x p => do
      let s ← freshScope
      let p' ← expandMacroAux params args (binderDepth + 1) p
      allocNode (Formula.exist s x p')
  | Formula.comp _ x p => do
      let s ← freshScope
      let p' ← expandMacroAux params args (binderDepth + 1) p
      allocNode (Formula.comp s x p')

structure ParsedTerm where
  var : Var
  guard : Option Formula

private def combineGuards : Option Formula → Option Formula → ParseM (Option Formula)
  | none, none => return none
  | some a, none => return some a
  | none, some b => return some b
  | some a, some b => return some (← allocNode (Formula.conj a b))

private def wrapGuard (g : Option Formula) (body : Formula) : ParseM Formula :=
  match g with
  | none => return body
  | some fg => allocNode (Formula.conj fg body)

private def isRelTok : Option Token → Bool
  | some Token.eq | some Token.mem | some Token.lt | some Token.subset => true
  | some (Token.var s) => s == "subset"
  | _ => false

mutual
partial def parseIff : ParseM Formula := do
  let left ← parseImpl
  if ← matchTok Token.iff then
    enterDepth
    let right ← parseIff
    leaveDepth
    let lr ← allocNode (Formula.impl left right)
    let rl ← allocNode (Formula.impl right left)
    allocNode (Formula.conj lr rl)
  else
    return left

partial def parseImpl : ParseM Formula := do
  let left ← parseOr
  if ← matchTok Token.impl then
    enterDepth
    let right ← parseImpl
    leaveDepth
    allocNode (Formula.impl left right)
  else
    return left

partial def parseOr : ParseM Formula := do
  let mut left ← parseAnd
  while ← matchTok Token.disj do
    let right ← parseAnd
    left ← allocNode (Formula.disj left right)
  return left

partial def parseAnd : ParseM Formula := do
  let mut left ← parseUnary
  while ← matchTok Token.conj do
    let right ← parseUnary
    left ← allocNode (Formula.conj left right)
  return left

partial def parseUnary : ParseM Formula := do
  if ← matchTok Token.neg then
    enterDepth
    let inner ← parseUnary
    leaveDepth
    allocNode (Formula.neg inner)
  else if ← matchTok Token.forall_tok then
    parseQuantifier false
  else if ← matchTok Token.exists_tok then
    parseQuantifier true
  else
    parsePrimary

partial def parseQuantifier (isExist : Bool) : ParseM Formula := do
  let mut vars : List String := []
  let mut done := false
  while !done do
    match ← curTok with
    | some (Token.var v) =>
        vars := vars ++ [v]
        advanceTok
    | _ => done := true
  if vars.isEmpty then
    throw s!"Syntax error: Expected identifier after {if isExist then "exists" else "forall"}"
  if !(← matchTok Token.dot) then
    let _ ← matchTok Token.comma
  enterDepth
  let mut scopes : List Nat := []
  for v in vars do
    let s ← freshScope
    scopes := scopes ++ [s]
    modify fun st => { st with boundVars := v :: st.boundVars }
  let mut inner ← parseIff
  for (v, s) in (vars.zip scopes).reverse do
    modify fun st => { st with boundVars := st.boundVars.tail }
    inner ← allocNode (if isExist then Formula.exist s v inner else Formula.univ s v inner)
  leaveDepth
  return inner

partial def parseTerm : ParseM ParsedTerm := do
  match ← curTok with
  | some (Token.var name) =>
      advanceTok
      return { var := ← resolveVar name, guard := none }
  | some Token.lbrace => parseBraceTerm
  | other => throw s!"Syntax error: Expected term, found {reprStr other}"

partial def parseBraceTerm : ParseM ParsedTerm := do
  expectTok Token.lbrace "to start set expression"
  enterDepth
  let isComp ← do
    match (← curTok), (← peekTok 1) with
    | some (Token.var _), some Token.bar => pure true
    | _, _ => pure false
  if isComp then
    let var ← match ← curTok with
      | some (Token.var v) => pure v
      | _ => throw "Syntax error: Expected identifier in comprehension"
    advanceTok -- var
    advanceTok -- bar
    let scopeId ← freshScope
    modify fun st => { st with boundVars := var :: st.boundVars }
    let body ← parseIff
    modify fun st => { st with boundVars := st.boundVars.tail }
    expectTok Token.rbrace "to close set comprehension"
    leaveDepth
    let witness ← freshSynth "__comp"
    let compMem ← allocNode (Formula.atom (Atomic.mem (Var.bound 0) witness))
    let linkedBody ← allocNode (Formula.conj compMem body)
    let compNode ← allocNode (Formula.comp scopeId var linkedBody)
    return { var := witness, guard := some compNode }
  else
    let setVar ← freshSynth "__set"
    let mut guard : Option Formula := none
    if !(← matchTok Token.rbrace) then
      let mut more := true
      while more do
        let elem ← parseTerm
        guard ← combineGuards guard elem.guard
        let memNode ← allocNode (Formula.atom (Atomic.mem elem.var setVar))
        guard ← combineGuards guard (some memNode)
        more ← matchTok Token.comma
      expectTok Token.rbrace "to close set literal"
    leaveDepth
    return { var := setVar, guard := guard }

partial def parseRelationWithLhs (lhs : ParsedTerm) : ParseM Formula := do
  let rel ← curTok
  advanceTok
  let rhs ← parseTerm
  let g ← combineGuards lhs.guard rhs.guard
  let body ← match rel with
    | some Token.eq => allocNode (Formula.atom (Atomic.eq lhs.var rhs.var))
    | some Token.mem => allocNode (Formula.atom (Atomic.mem lhs.var rhs.var))
    | some Token.lt => allocNode (Formula.atom (Atomic.lt lhs.var rhs.var))
    | some Token.subset | some (Token.var "subset") => do
        let scopeId ← freshScope
        let v1 := shiftBoundVar lhs.var 1
        let v2 := shiftBoundVar rhs.var 1
        let lhsMem ← allocNode (Formula.atom (Atomic.mem (Var.bound 0) v1))
        let rhsMem ← allocNode (Formula.atom (Atomic.mem (Var.bound 0) v2))
        let imp ← allocNode (Formula.impl lhsMem rhsMem)
        allocNode (Formula.univ scopeId "__sub" imp)
    | _ => throw "Syntax error: Expected relation operator"
  wrapGuard g body

partial def parsePrimary : ParseM Formula := do
  if ← matchTok Token.lparen then
    enterDepth
    let inner ← parseIff
    expectTok Token.rparen "to close parenthesized formula"
    leaveDepth
    return inner

  if (← curTok) == some Token.lbrace then
    let term ← parseBraceTerm
    if isRelTok (← curTok) then
      return ← parseRelationWithLhs term
    else
      match term.guard with
      | some g => return g
      | none => return ← allocNode (Formula.atom (Atomic.eq term.var term.var))

  let name ← match ← curTok with
    | some (Token.var n) =>
        advanceTok
        pure n
    | other => throw s!"Syntax error: Expected identifier, '(', or '\{', found {reprStr other}"

  if ← matchTok Token.lparen then
    enterDepth
    let mut args : List ParsedTerm := []
    if (← curTok) != some Token.rparen then
      args := args ++ [← parseTerm]
      while ← matchTok Token.comma do
        args := args ++ [← parseTerm]
    expectTok Token.rparen "to close argument list"
    leaveDepth

    let mut argGuard : Option Formula := none
    let mut argVars : List Var := []
    for a in args do
      argGuard ← combineGuards argGuard a.guard
      argVars := argVars ++ [a.var]

    if name == "QPair" && argVars.length == 3 then
      let atom ← allocNode (Formula.atom (Atomic.qpair argVars[0]! argVars[1]! argVars[2]!))
      return ← wrapGuard argGuard atom
    if name == "QProj1" && argVars.length == 2 then
      let atom ← allocNode (Formula.atom (Atomic.qproj1 argVars[0]! argVars[1]!))
      return ← wrapGuard argGuard atom
    if name == "QProj2" && argVars.length == 2 then
      let atom ← allocNode (Formula.atom (Atomic.qproj2 argVars[0]! argVars[1]!))
      return ← wrapGuard argGuard atom

    let st ← get
    match st.macros.find? (fun (k, _, _) => k == name) with
    | some (_, params, body) =>
        if params.length == argVars.length then
          let expanded ← expandMacroAux params argVars 0 body
          return ← wrapGuard argGuard expanded
        else
          throw s!"Syntax error: Macro '{name}' expects {params.length} argument(s), got {argVars.length}"
    | none => throw s!"Syntax error: Unknown macro or predicate '{name}'"

  let lhs : ParsedTerm := { var := ← resolveVar name, guard := none }
  if isRelTok (← curTok) then
    parseRelationWithLhs lhs
  else
    allocNode (Formula.atom (Atomic.eq lhs.var lhs.var))
end

def parseFormulaChecked (s : String) (macros : List (String × List String × Formula) := [])
    (maxNodes : Nat := 20000) :
    Except String Formula := do
  let toks ← tokenizeChecked s
  if toks.isEmpty then
    throw "Syntax error: Empty formula"
  let initState : ParseState := { tokens := toks.toArray, macros := macros, maxNodes := maxNodes }
  let (f, finalState) ← parseIff.run initState
  if finalState.cursor < finalState.tokens.size then
    throw s!"Syntax error: Unexpected trailing token {reprStr finalState.tokens[finalState.cursor]!}"
  return f

def parseFormula (s : String) (macros : List (String × List String × Formula) := []) :
    Option Formula :=
  match parseFormulaChecked s macros with
  | Except.ok f => some f
  | Except.error _ => none

end ParseStrat.Parser
