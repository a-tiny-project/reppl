module

public import RePPL.Ch.Surface.Derived
public meta import RePPL.Ch.Surface.Derived

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Surface.Derived.List

open Syntax.Core Syntax.Type Expand

def reverseFn {c : Ctx} {α : Ty} : Val c (.arrow (.list α) (.list α)) :=
  ch% fun values =>
    (foldr (fun value rest after => rest (value :: after)) (fun after => after) values :
      List α → List α) []

ch def reverseList {α : Ty} (values : List α) ⊢ List α :=
  (reverseFn (α := α)) values

def collectM {context : Ctx} {item result : Ty} {grade : Grade}
    (items : Val context (.list item))
    (step : Code (item :: .list result :: context) grade result) :
    Code context grade (.list result) := by
  cases grade <;> exact ch% do
    let mut reversed : List result := []
    for part in items do
      let value ← step reversed part
      reversed := value :: reversed
    return (reverseList (α := result)) reversed

macro_rules
  | `(ch_value_notation% collect $_:term in $_:term do $_:doSeq) =>
    Lean.Macro.throwError "`collect` is a computation. Bind its results with `let ys ← collect x in xs do …`."
  | `(ch_code_notation% collect $pattern:term in $items:term do $body:doSeq) =>
    `(RePPL.Ch.Surface.Derived.List.collectM $items fun _ $pattern:term => do $body:doSeq)

end RePPL.Ch.Surface.Derived.List
