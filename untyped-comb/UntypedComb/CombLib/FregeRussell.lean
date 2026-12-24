import UntypedComb.Core
import UntypedComb.Translation
import UntypedComb.CombLib.Booleans
import UntypedComb.CombLib.Lists

/-!
# Frege-Russell Numerals in Untyped Combinatory Logic

Models finite sets as Church-encoded lists and Frege-Russell cardinals `Num_k`
as predicates recognizing lists of cardinality `k`, constructed via genuine SKI
bracket abstraction (`UntypedComb.abstractVar`):
- `Num0 = isNil` (set of all 0-element sets)
- `fregeSucc = λn s. and (not (isNil s)) (n (tail s))`
- `Num1 = fregeSucc Num0` (set of all 1-element sets)
- `Num2 = fregeSucc Num1` (set of all 2-element sets)
-/

namespace UntypedComb.CombLib.FregeRussell

open Comb
open UntypedComb
open UntypedComb.Booleans
open UntypedComb.CombLib.Lists

/-- Frege-Russell numeral 0: recognizes empty lists (`λs. isNil s`). -/
def Num0 : Comb :=
  UntypedComb.CombLib.Lists.isNil

/--
Frege-Russell successor combinator:
`fregeSucc = λn s. and (not (isNil s)) (n (tail s))`
Recognizes sets of size `k + 1` given a recognizer `n` for sets of size `k`.
-/
def fregeSucc : Comb :=
  let s := Comb.var "s"
  let n := Comb.var "n"
  let body := app (app and (app not (app isNil s))) (app n (app tail s))
  abstractVar "n" (abstractVar "s" body)

/-- Frege-Russell numeral 1: recognizes singleton sets (`λs. and (not (isNil s)) (isNil (tail s))`). -/
def Num1 : Comb :=
  let s := Comb.var "s"
  let body := app (app and (app not (app isNil s))) (app isNil (app tail s))
  abstractVar "s" body

/-- Frege-Russell numeral 2: recognizes 2-element sets (`fregeSucc Num1`). -/
def Num2 : Comb :=
  app fregeSucc Num1

end UntypedComb.CombLib.FregeRussell
