module

public import RePPL.Ch.Syntax.Binding.PartialRenaming

@[expose] public section

/-! # Appended contexts

A context `L ++ Δ` has a front `L` and a back `Δ`. Its variables come from one
or the other:

* `inFront` and `inBack L` place a front or a back variable in `L ++ Δ`;
* `splitVar L` says which side a variable of `L ++ Δ` is on;
* `dropFront L` and `dropBack L` are the partial renamings that keep one side,
  and `underFront` and `underFrontPartial` rename the back with the front kept;
* `back L` is the back of an environment of `L ++ Δ`, and `get_inBack` reads
  a back variable there.

`dropFront` undoes `inBack` and forgets `inFront` (`dropFront_inBack`,
`dropFront_inFront`, `inBack_of_dropFront`), which is what a strengthening
that drops the front needs.
-/

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Binding.Append

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type

variable {Δ : Ctx}

/-- A variable of the front, in the appended context. -/
def inFront : {L : Ctx} → {ty : Ty} → Var L ty → Var (L ++ Δ) ty
  | _, _, .head => .head
  | _, _, .tail boundVar => .tail (inFront boundVar)

/-- A variable of the back, in the appended context. -/
def inBack : (L : Ctx) → Renaming Δ (L ++ Δ)
  | [], _, boundVar => boundVar
  | _ :: L, _, boundVar => .tail (inBack L boundVar)

/-- A variable of an appended context, in its front or its back. -/
def splitVar : (L : Ctx) → {ty : Ty} → Var (L ++ Δ) ty → Var L ty ⊕ Var Δ ty
  | [], _, boundVar => .inr boundVar
  | _ :: _, _, .head => .inl .head
  | _ :: L, _, .tail boundVar => (splitVar L boundVar).map .tail id

/-- The back of an appended context, where a variable is one. -/
def dropFront : (L : Ctx) → PartialRenaming (L ++ Δ) Δ
  | [], _, boundVar => some boundVar
  | _ :: _, _, .head => none
  | _ :: L, _, .tail boundVar => dropFront L boundVar

/-- The front of an appended context, where a variable is one. -/
def dropBack : (L : Ctx) → PartialRenaming (L ++ Δ) L
  | [], _, _ => none
  | _ :: _, _, .head => some .head
  | _ :: L, _, .tail boundVar => (dropBack L boundVar).map .tail

/-- A renaming of the back of an appended context, the front kept. -/
def underFront {Δ' : Ctx} (rename : Renaming Δ Δ') : (L : Ctx) → Renaming (L ++ Δ) (L ++ Δ')
  | [], _, boundVar => rename boundVar
  | _ :: _, _, .head => .head
  | _ :: L, _, .tail boundVar => .tail (underFront rename L boundVar)

/-- A partial renaming of the back of an appended context, the front kept. -/
def underFrontPartial {Δ' : Ctx} (rename : PartialRenaming Δ Δ') :
    (L : Ctx) → PartialRenaming (L ++ Δ) (L ++ Δ')
  | [], _, boundVar => rename boundVar
  | _ :: _, _, .head => some .head
  | _ :: L, _, .tail boundVar => (underFrontPartial rename L boundVar).map .tail

theorem dropFront_inFront : {L : Ctx} → {ty : Ty} → (boundVar : Var L ty) →
    dropFront (Δ := Δ) L (inFront boundVar) = none
  | _, _, .head => rfl
  | _, _, .tail boundVar => dropFront_inFront boundVar

theorem dropFront_inBack : (L : Ctx) → {ty : Ty} → (boundVar : Var Δ ty) →
    dropFront L (inBack L boundVar) = some boundVar
  | [], _, _ => rfl
  | _ :: L, _, boundVar => dropFront_inBack L boundVar

theorem inBack_of_dropFront : (L : Ctx) → {ty : Ty} → (boundVar : Var (L ++ Δ) ty) →
    (image : Var Δ ty) → dropFront L boundVar = some image → inBack L image = boundVar
  | [], _, boundVar, image, found => by cases found; rfl
  | _ :: _, _, .head, _, found => by cases found
  | _ :: L, _, .tail boundVar, image, found =>
      congrArg Var.tail (inBack_of_dropFront L boundVar image found)

/-- The back of an environment of an appended context. -/
def back (base : Base) : (L : Ctx) → Env base (L ++ Δ) → Env base Δ
  | [] => fun environment => environment
  | head :: L => fun (environment : head.denote base × Env base (L ++ Δ)) => back base L environment.2

theorem get_inBack (base : Base) : (L : Ctx) → {ty : Ty} → (boundVar : Var Δ ty) →
    (environment : Env base (L ++ Δ)) →
      (inBack L boundVar).get base environment = boundVar.get base (back base L environment)
  | [], _, _, _ => rfl
  | _ :: L, _, boundVar, (_, environment) => get_inBack base L boundVar environment

end RePPL.Ch.Syntax.Binding.Append
