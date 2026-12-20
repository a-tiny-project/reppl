module

public import RePPL.Ch.Meaning.Declared.Generate.Semantic
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Declared.Generate.Depth

open Probability Probability.QuasiBorel Meaning.Space.Data Meaning.Space Meaning.Space.Types

variable {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children)

noncomputable def kidsWithin (fuel : Nat) :
    (first : Nat) →
      (rest : List Nat) →
      (space (Syntax.Type.Ty.children (.data children fields) first rest)).Carrier →
      Prop
  | _, [], value => Tree.depth value ≤ fuel
  | _, next :: rest, value => Tree.depth value.1 ≤ fuel ∧ kidsWithin fuel next rest value.2

noncomputable def partWithin (fuel : Nat) (field : Syntax.Type.Ty) :
    (kids : List Nat) →
      (space (Syntax.Type.Ty.part (.data children fields) kids field)).Carrier →
      Prop
  | [], _ => True
  | first :: rest, value => kidsWithin fields fuel first rest value.2

noncomputable def layerWithin (fuel : Nat) :
    {ctors : List (List Nat)} →
      (list : Syntax.Type.FieldList ctors) →
      (space (Syntax.Type.Ty.sumOf (list.parts (.data children fields)))).Carrier →
      Prop
  | _, .nil, _ => True
  | kids :: _, .cons field .nil, value => partWithin fields fuel field kids value
  | kids :: _, .cons field (.cons next rest), value =>
      match value with
      | .inl first => partWithin fields fuel field kids first
      | .inr later => layerWithin fuel (.cons next rest) later

@[trust_claim] theorem kidsWithin_of_each (fuel : Nat) :
    (first : Nat) →
      (rest : List Nat) →
      (value : (space (Syntax.Type.Ty.children (.data children fields) first rest)).Carrier) →
      (∀ index,
        Tree.depth (Ty.childrenAtHom (.data children fields) first rest index value) ≤ fuel) →
      kidsWithin fields fuel first rest value
  | _, [], _, each => each ⟨0, Nat.succ_pos _⟩
  | _, next :: rest, value, each =>
      ⟨each ⟨0, Nat.succ_pos _⟩,
        kidsWithin_of_each fuel next rest value.2
          (fun index => each ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩)⟩

@[trust_claim] theorem partWithin_of_each (fuel : Nat) (field : Syntax.Type.Ty) :
    (kids : List Nat) →
      (value : (space (Syntax.Type.Ty.part (.data children fields) kids field)).Carrier) →
      (∀ index,
        Tree.depth ((Ty.openPartHom (.data children fields) kids field value).2 index) ≤ fuel) →
      partWithin fields fuel field kids value
  | [], _, _ => trivial
  | first :: rest, value, each => kidsWithin_of_each fields fuel first rest value.2 each

@[trust_claim] theorem layerWithin_of_each (fuel : Nat) :
    {ctors : List (List Nat)} →
      (list : Syntax.Type.FieldList ctors) →
      (value : (space (Syntax.Type.Ty.sumOf (list.parts (.data children fields)))).Carrier) →
      (∀ index,
        Tree.depth ((FieldList.openLayerHom (.data children fields) list value).2.2 index) ≤ fuel) →
      layerWithin fields fuel list value
  | _, .nil, _, _ => trivial
  | kids :: _, .cons field .nil, value, each => partWithin_of_each fields fuel field kids value each
  | kids :: laterKids :: _, .cons field (.cons next rest), value, each => by
      change Sum (space (Syntax.Type.Ty.part (.data children fields) kids field)).Carrier
        (space (Syntax.Type.Ty.sumOf ((Syntax.Type.FieldList.cons (children := laterKids) next rest).parts (.data children fields)))).Carrier at value
      cases value with
      | inl value => exact partWithin_of_each fields fuel field kids value each
      | inr value =>
          apply layerWithin_of_each fuel (.cons next rest) value
          exact each

@[trust_claim] theorem fieldsWithin_of_each (fuel : Nat) :
    {shape : Syntax.Type.Children} →
      (localFields : Syntax.Type.Fields shape) →
      (sort : Nat) →
      (value : (space (localFields.layerOver (.data children fields) sort)).Carrier) →
      (∀ index,
        Tree.depth
            ((Fields.openLayerHom (.data children fields) localFields sort value).2.2 index) ≤
          fuel) →
      layerWithin fields fuel (localFields.at sort) value
  | _, .nil, _, _, _ => trivial
  | _, .cons head _, 0, value, each => layerWithin_of_each fields fuel head value each
  | _, .cons _ tail, sort + 1, value, each => fieldsWithin_of_each fuel tail sort value each

@[trust_claim] theorem roll_shallow (fuel sort : Nat)
    (value : (space (fields.layerOver (.data children fields) sort)).Carrier)
    (shallow : Tree.depth (Data.roll fields sort value) ≤ fuel + 1) :
    layerWithin fields fuel (fields.at sort) value := by
  have each : ∀ index,
      Tree.depth ((Fields.openLayerHom (.data children fields) fields sort value).2.2 index) ≤
        fuel := by
    intro index
    have smaller := Tree.depth_child_lt
      (Fields.openLayerHom (.data children fields) fields sort value).1
      (Fields.openLayerHom (.data children fields) fields sort value).2.1
      (Fields.openLayerHom (.data children fields) fields sort value).2.2 index
    change Tree.depth (Tree.roll (signature := Syntax.Type.Children.signature children)
      (Field := fun sort ctor => (Fields.signatureFields fields sort ctor).Carrier)
      (Fields.openLayerHom (.data children fields) fields sort value)) ≤ fuel + 1 at shallow
    change Tree.depth (Tree.node
      (Fields.openLayerHom (.data children fields) fields sort value).1
      (Fields.openLayerHom (.data children fields) fields sort value).2.1
      (Fields.openLayerHom (.data children fields) fields sort value).2.2) ≤ fuel + 1 at shallow
    omega
  exact fieldsWithin_of_each fields fuel fields sort value each

end RePPL.Ch.Meaning.Declared.Generate.Depth
