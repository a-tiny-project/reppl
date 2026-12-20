module

public import RePPL.Ch.Syntax.Core
public import RePPL.Ch.Syntax.Type.Effect

@[expose] public section

set_option autoImplicit false

/-!
# Effects at a declaration's layers and algebras

A fold's results are a list of types, one per sort, and a latent for each is a
`Latents`. A layer of a declaration holds each constructor's field and its
children's results, so given a latent for each result it has one: the field
carries none (`Latent.fill .pure`), and each child carries its sort's
(`Fields.layerLatent`). An algebra whose arrows do not read takes each sort's
layer to its result (`Fields.algebraLatent`).

Store passing maps each latent to the type its values have once the store is
threaded (`Latent.passing`). It maps a layer's latent to the layer over the
results' passed types, and an algebra's to the algebra over them
(`Fields.passing_algebraLatent`), so a fold over passed results has a passed
algebra.
-/

namespace RePPL.Ch.Syntax.Type

/-- A latent for each type of a list. -/
@[reducible] def Latents : List Ty → Type
  | [] => Unit
  | ty :: rest => Latent Effect ty × Latents rest

namespace Latents

/-- The latent at a position, `()` past the end, where the type is `unit`. -/
def get : {results : List Ty} → Latents results → (sort : Nat) → Latent Effect (results.getD sort .unit)
  | [], _, _ => ()
  | _ :: _, latents, 0 => latents.1
  | _ :: _, latents, sort + 1 => get latents.2 sort

/-- Each type of the list once store passing threads `store`. -/
def passing (store : Ty) : {results : List Ty} → Latents results → List Ty
  | [], _ => []
  | _ :: _, latents => Latent.passing store latents.1 :: passing store latents.2

theorem passing_getD (store : Ty) : {results : List Ty} → (latents : Latents results) → (sort : Nat) →
    (passing store latents).getD sort .unit = Latent.passing store (latents.get sort)
  | [], _, _ => rfl
  | _ :: _, _, 0 => rfl
  | _ :: _, latents, sort + 1 => passing_getD store latents.2 sort

/-- Whether no result reads. -/
def stable : {results : List Ty} → Latents results → Bool
  | [], _ => true
  | _ :: _, latents => latents.1.stable && stable latents.2

theorem stable_get : {results : List Ty} → (latents : Latents results) → stable latents = true →
    (sort : Nat) → (latents.get sort).stable = true
  | [], _, _, _ => rfl
  | _ :: _, _, holds, 0 => by
      simp only [stable, Bool.and_eq_true] at holds
      exact holds.1
  | _ :: _, latents, holds, sort + 1 => by
      simp only [stable, Bool.and_eq_true] at holds
      exact stable_get latents.2 holds.2 sort

end Latents

variable (child : Nat → Ty) (childLatent : (sort : Nat) → Latent Effect (child sort))

/-- A constructor's children, each at its sort's latent. -/
def Ty.childrenLatent : (head : Nat) → (rest : List Nat) → Latent Effect (Ty.children child head rest)
  | head, [] => childLatent head
  | head, next :: rest => (childLatent head, Ty.childrenLatent next rest)

/-- A constructor's part: its field carries no effect, its children their sorts'. -/
def Ty.partLatent : (kids : List Nat) → (field : Ty) → Latent Effect (Ty.part child kids field)
  | [], field => Latent.fill .pure field
  | head :: rest, field => (Latent.fill .pure field, Ty.childrenLatent child childLatent head rest)

/-- A sort's layer as the sum of its constructors' parts. -/
def FieldList.layerLatent : {ctors : List (List Nat)} → (list : FieldList ctors) →
    Latent Effect (Ty.sumOf (list.parts child))
  | _, .nil => ()
  | kids :: _, .cons field .nil => Ty.partLatent child childLatent kids field
  | kids :: _ :: _, .cons field (.cons next rest) =>
      (Ty.partLatent child childLatent kids field, FieldList.layerLatent (.cons next rest))

/-- A declaration's layer at a sort. -/
def Fields.layerLatent {children : Children} (fields : Fields children) (sort : Nat) :
    Latent Effect (fields.layerOver child sort) :=
  FieldList.layerLatent child childLatent (fields.at sort)

/-- An algebra whose arrows do not read, each from its sort's layer to its
sort's result. -/
def Fields.algebraLatent :
    {children : Children} → (fields : Fields children) → (result : Nat → Ty) →
      (resultLatent : (sort : Nat) → Latent Effect (result sort)) →
      Latent Effect (Fields.algebraOver child fields result)
  | _, .nil, _, _ => ()
  | _, .cons head .nil, _, resultLatent =>
      (.pure, FieldList.layerLatent child childLatent head, resultLatent 0)
  | _, .cons head (.cons next rest), result, resultLatent =>
      ((.pure, FieldList.layerLatent child childLatent head, resultLatent 0),
        Fields.algebraLatent (.cons next rest) (fun sort => result (sort + 1))
          (fun sort => resultLatent (sort + 1)))

variable (store : Ty)

theorem Ty.passing_childrenLatent : (head : Nat) → (rest : List Nat) →
    Latent.passing store (Ty.childrenLatent child childLatent head rest) =
      Ty.children (fun sort => Latent.passing store (childLatent sort)) head rest
  | _, [] => rfl
  | head, next :: rest => by
      change Ty.product (Latent.passing store (childLatent head))
        (Latent.passing store (Ty.childrenLatent child childLatent next rest)) = _
      rw [Ty.passing_childrenLatent next rest]

theorem Ty.passing_partLatent : (kids : List Nat) → (field : Ty) →
    Latent.passing store (Ty.partLatent child childLatent kids field) =
      Ty.part (fun sort => Latent.passing store (childLatent sort)) kids field
  | [], field => Latent.passing_fill_pure store field
  | head :: rest, field => by
      change Ty.product (Latent.passing store (Latent.fill .pure field))
        (Latent.passing store (Ty.childrenLatent child childLatent head rest)) = _
      rw [Latent.passing_fill_pure, Ty.passing_childrenLatent]

theorem FieldList.passing_layerLatent : {ctors : List (List Nat)} → (list : FieldList ctors) →
    Latent.passing store (FieldList.layerLatent child childLatent list) =
      Ty.sumOf (list.parts fun sort => Latent.passing store (childLatent sort))
  | _, .nil => rfl
  | kids :: _, .cons field .nil => Ty.passing_partLatent child childLatent store kids field
  | kids :: _ :: _, .cons field (.cons next rest) => by
      change Ty.sum (Latent.passing store (Ty.partLatent child childLatent kids field))
        (Latent.passing store (FieldList.layerLatent child childLatent (.cons next rest))) = _
      rw [Ty.passing_partLatent, FieldList.passing_layerLatent (.cons next rest)]

theorem Fields.passing_layerLatent {children : Children} (fields : Fields children) (sort : Nat) :
    Latent.passing store (Fields.layerLatent child childLatent fields sort) =
      fields.layerOver (fun sort => Latent.passing store (childLatent sort)) sort :=
  FieldList.passing_layerLatent child childLatent store (fields.at sort)

theorem Fields.passing_algebraLatent :
    {children : Children} → (fields : Fields children) → (result : Nat → Ty) →
      (resultLatent : (sort : Nat) → Latent Effect (result sort)) →
      Latent.passing store (Fields.algebraLatent child childLatent fields result resultLatent) =
        Fields.algebraOver (fun sort => Latent.passing store (childLatent sort)) fields
          (fun sort => Latent.passing store (resultLatent sort))
  | _, .nil, _, _ => rfl
  | _, .cons head .nil, _, resultLatent => by
      change Ty.arrow (Latent.passing store (FieldList.layerLatent child childLatent head))
        (Latent.passing store (resultLatent 0)) = _
      rw [FieldList.passing_layerLatent]
  | _, .cons head (.cons next rest), result, resultLatent => by
      change Ty.product (Ty.arrow (Latent.passing store (FieldList.layerLatent child childLatent head))
          (Latent.passing store (resultLatent 0)))
        (Latent.passing store (Fields.algebraLatent child childLatent (.cons next rest)
          (fun sort => result (sort + 1)) (fun sort => resultLatent (sort + 1)))) = _
      rw [FieldList.passing_layerLatent, Fields.passing_algebraLatent (.cons next rest)]
      rfl

/-- A fold's algebra over results at latents, its arrows not reading, as a
latent of the algebra's type. -/
def Ty.algebraLatent {children : Children} (fields : Fields children) {results : List Ty}
    (latents : Latents results) : Latent Effect (Ty.algebra fields results) :=
  Fields.algebraLatent (fun sort => results.getD sort .unit) latents.get fields
    (fun sort => results.getD sort .unit) latents.get

/-- Store passing takes a fold's algebra over results to the algebra over the
results' passed types. -/
theorem Ty.passing_algebraLatent {children : Children} (fields : Fields children) {results : List Ty}
    (latents : Latents results) :
    Latent.passing store (Ty.algebraLatent fields latents) =
      Ty.algebra fields (latents.passing store) := by
  unfold Ty.algebraLatent Ty.algebra
  rw [Fields.passing_algebraLatent]
  have same : (fun sort => Latent.passing store (latents.get sort)) =
      fun sort => (latents.passing store).getD sort .unit :=
    funext fun sort => (Latents.passing_getD store latents sort).symm
  rw [same]

end RePPL.Ch.Syntax.Type
