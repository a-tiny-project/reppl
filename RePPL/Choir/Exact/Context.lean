module

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Surface.Derived.Bool

@[expose] public section

namespace RePPL.Choir.Exact.Context

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type

def tuple : Ty → List Ty → Ty
  | last, [] => last
  | last, earlier :: rest => .product (tuple earlier rest) last

def spread {target : Ctx} :
    (first : Ty) →
      (rest : List Ty) →
      Val target (tuple first rest) →
      Substitution (first :: rest) target
  | _, [], value =>
      fun
        | .head => value
  | first, earlier :: rest, value =>
      let pair : Val target (.product (tuple earlier rest) first) := value
      fun
        | .head => ch% pair.2
        | .tail bound => spread earlier rest (ch% pair.1) bound

def uncurry {first result : Ty} {rest : List Ty} (program : Code (first :: rest) .prob result) :
    Code [tuple first rest] .prob result :=
  program.subst
    (spread first rest (ch% tupleValue ⊢ tupleValue : Val [tuple first rest] (tuple first rest)))

def closed {result : Ty} (program : Code [] .prob result) : Code [.unit] .prob result :=
  program.rename (Renaming.weaken .unit)

end RePPL.Choir.Exact.Context
