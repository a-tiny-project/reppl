module

public import RePPL.Ch.Meaning.Space.Data
public import RePPL.Ch.Meaning.Space.Relation
meta import Trust.Claim

/-!
# Trees and raw evaluation

A layer's bridge to Probability's form, in the safe semantics and in the raw
evaluator, sends related layers to related layers: `FieldList.LayerLift` and
`Fields.LayerLift` say two opened layers have one constructor, related fields
and related children. So `Data.roll`, `Data.unroll` and `Data.fold` agree with
the raw evaluator's arms on related inputs.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.FirstOrder.Data

open Probability QuasiBorel QuasiBorel.Space

noncomputable section

/-- A constructor's children, read by position, relate where the nest does. -/
theorem Ty.childrenAt_related (child : Nat → Syntax.Type.Ty) :
    (head : Nat) →
      (rest : List Nat) →
      {value : (Space.Types.space (Syntax.Type.Ty.children child head rest)).Carrier} →
      {raw : (Syntax.Type.Ty.children child head rest).denote Carrier.Base.base} →
      Space.Relation.Related (Syntax.Type.Ty.children child head rest) value raw →
      (index : Fin (head :: rest).length) →
      Space.Relation.Related (child ((head :: rest).get index))
        (Space.Data.Ty.childrenAtHom child head rest index value)
        (Syntax.Type.Ty.childrenAt Carrier.Base.base child head rest raw index)
  | _, [], _, _, related, ⟨0, _⟩ => related
  | _, [], _, _, _, ⟨_ + 1, bound⟩ => absurd (Nat.lt_of_succ_lt_succ bound) (Nat.not_lt_zero _)
  | _, _ :: _, _, _, related, ⟨0, _⟩ => related.1
  | _, next :: rest, _, _, related, ⟨position + 1, bound⟩ =>
      Ty.childrenAt_related child next rest related.2 ⟨position, Nat.lt_of_succ_lt_succ bound⟩

/-- A constructor's children, nested, relate where they do by position. -/
theorem Ty.childrenOf_related (child : Nat → Syntax.Type.Ty) :
    (head : Nat) →
      (rest : List Nat) →
      {values : (index : Fin (head :: rest).length) →
        (Space.Types.space (child ((head :: rest).get index))).Carrier} →
      {raw : (index : Fin (head :: rest).length) →
        (child ((head :: rest).get index)).denote Carrier.Base.base} →
      (∀ index,
        Space.Relation.Related (child ((head :: rest).get index)) (values index) (raw index)) →
      Space.Relation.Related (Syntax.Type.Ty.children child head rest)
        (Space.Data.Ty.childrenOfHom child head rest values)
        (Syntax.Type.Ty.childrenOf Carrier.Base.base child head rest raw)
  | _, [], _, _, related => related ⟨0, Nat.succ_pos _⟩
  | _, next :: rest, _, _, related =>
      ⟨related ⟨0, Nat.succ_pos _⟩,
        Ty.childrenOf_related child next rest fun index =>
          related ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩⟩

/-- An opened part relates field by field and child by child. -/
theorem Ty.openPart_related (child : Nat → Syntax.Type.Ty) :
    (kids : List Nat) →
      (field : Syntax.Type.Ty) →
      {value : (Space.Types.space (Syntax.Type.Ty.part child kids field)).Carrier} →
      {raw : (Syntax.Type.Ty.part child kids field).denote Carrier.Base.base} →
      Space.Relation.Related (Syntax.Type.Ty.part child kids field) value raw →
      Space.Relation.Related field (Space.Data.Ty.openPartHom child kids field value).1
          (Syntax.Type.Ty.openPart Carrier.Base.base child kids field raw).1 ∧
        ∀ index,
          Space.Relation.Related (child (kids.get index))
            ((Space.Data.Ty.openPartHom child kids field value).2 index)
            ((Syntax.Type.Ty.openPart Carrier.Base.base child kids field raw).2 index)
  | [], _, _, _, related => ⟨related, fun index => index.elim0⟩
  | head :: rest, _, _, _, related => ⟨related.1, Ty.childrenAt_related child head rest related.2⟩

/-- A closed part relates where its field and children do. -/
theorem Ty.closePart_related (child : Nat → Syntax.Type.Ty) :
    (kids : List Nat) →
      (field : Syntax.Type.Ty) →
      {value : (Space.Types.space field).Carrier} →
      {image : field.denote Carrier.Base.base} →
      {values : (index : Fin kids.length) → (Space.Types.space (child (kids.get index))).Carrier} →
      {images : (index : Fin kids.length) → (child (kids.get index)).denote Carrier.Base.base} →
      Space.Relation.Related field value image →
      (∀ index, Space.Relation.Related _ (values index) (images index)) →
      Space.Relation.Related (Syntax.Type.Ty.part child kids field)
        (Space.Data.Ty.closePartHom child kids field (value, values))
        (Syntax.Type.Ty.closePart Carrier.Base.base child kids field (image, images))
  | [], _, _, _, _, _, fieldRelated, _ => fieldRelated
  | head :: rest, _, _, _, _, _, fieldRelated, related =>
      ⟨fieldRelated, Ty.childrenOf_related child head rest related⟩

/-- One sort's opened layers agree: one constructor, related field, related
children. -/
inductive FieldList.LayerLift (child : Nat → Syntax.Type.Ty) {ctors : List (List Nat)} (list : Syntax.Type.FieldList ctors) :
    (sigma (Space.Data.FieldList.layerFamily child list)).Carrier →
    (Σ ctor : Fin ctors.length, list.fieldDenote Carrier.Base.base ctor.val ×
      ((index : Fin (ctors.get ctor).length) →
        (child ((ctors.get ctor).get index)).denote Carrier.Base.base)) → Prop
  | mk (ctor : Fin ctors.length) {field : (Space.Types.FieldList.fieldSpace list ctor.val).Carrier}
      {image : list.fieldDenote Carrier.Base.base ctor.val}
      {kids : (index : Fin (ctors.get ctor).length) →
        (Space.Types.space (child ((ctors.get ctor).get index))).Carrier}
      {images : (index : Fin (ctors.get ctor).length) →
        (child ((ctors.get ctor).get index)).denote Carrier.Base.base} :
      Space.Relation.FieldList.fieldRelated list ctor.val field image →
      (∀ index, Space.Relation.Related (child ((ctors.get ctor).get index)) (kids index) (images index)) →
      LayerLift child list ⟨ctor, field, kids⟩ ⟨ctor, image, images⟩

/-- A later constructor's layer agrees as a layer of the whole sort. -/
theorem FieldList.shift_related (child : Nat → Syntax.Type.Ty) {kids other : List Nat}
    {others : List (List Nat)} (field : Syntax.Type.Ty)
    (next : Syntax.Type.FieldList (other :: others))
    {layer : (sigma (Space.Data.FieldList.layerFamily child next)).Carrier}
    {raw : Σ ctor : Fin (other :: others).length, next.fieldDenote Carrier.Base.base ctor.val ×
      ((index : Fin ((other :: others).get ctor).length) →
        (child (((other :: others).get ctor).get index)).denote Carrier.Base.base)}
    (lift : FieldList.LayerLift child next layer raw) :
    FieldList.LayerLift (ctors := kids :: other :: others) child (.cons field next)
      (Space.Data.FieldList.shiftHom child field next layer)
      ⟨⟨raw.1.val + 1, Nat.succ_lt_succ raw.1.isLt⟩, raw.2⟩ := by
  cases lift with
  | mk ctor fieldRelated related =>
      exact .mk (ctors := kids :: other :: others) (list := .cons field next)
        ⟨ctor.val + 1, Nat.succ_lt_succ ctor.isLt⟩ fieldRelated related

/-- Opening a sort's related sums gives agreeing layers. -/
theorem FieldList.openLayer_related (child : Nat → Syntax.Type.Ty) :
    {ctors : List (List Nat)} →
      (list : Syntax.Type.FieldList ctors) →
      {value : (Space.Types.space (Syntax.Type.Ty.sumOf (list.parts child))).Carrier} →
      {raw : (Syntax.Type.Ty.sumOf (list.parts child)).denote Carrier.Base.base} →
      Space.Relation.Related (Syntax.Type.Ty.sumOf (list.parts child)) value raw →
      FieldList.LayerLift child list (Space.Data.FieldList.openLayerHom child list value)
        (Syntax.Type.FieldList.openLayer Carrier.Base.base child list raw)
  | _, .nil, value, _, _ => value.1.elim0
  | kids :: _, .cons field .nil, _, _, related =>
      have opened := Ty.openPart_related child kids field related
      .mk (ctors := [kids]) (list := .cons field .nil) ⟨0, Nat.succ_pos _⟩ opened.1 opened.2
  | kids :: other :: others, .cons field (.cons next rest), value, raw, related => by
      revert value raw
      change ∀ (value : (Space.Types.space (Syntax.Type.Ty.part child kids field)).Carrier ⊕
          (Space.Types.space (Syntax.Type.Ty.sumOf ((Syntax.Type.FieldList.cons next rest).parts child))).Carrier)
        (raw : (Syntax.Type.Ty.part child kids field).denote Carrier.Base.base ⊕
          (Syntax.Type.Ty.sumOf ((Syntax.Type.FieldList.cons next rest).parts child)).denote Carrier.Base.base),
        Space.Relation.Related (.sum (Syntax.Type.Ty.part child kids field) (Syntax.Type.Ty.sumOf ((Syntax.Type.FieldList.cons next rest).parts child)))
          value raw → _
      rintro (part | later) (rawPart | rawLater) related
      · have opened := Ty.openPart_related child kids field related
        exact .mk (ctors := kids :: other :: others) (list := .cons field (.cons next rest))
          ⟨0, Nat.succ_pos _⟩ opened.1 opened.2
      · exact False.elim related
      · exact False.elim related
      · exact FieldList.shift_related child field (.cons next rest)
          (FieldList.openLayer_related child (.cons next rest) related)

/-- Closing agreeing layers gives a sort's related sums. -/
theorem FieldList.closeLayer_related (child : Nat → Syntax.Type.Ty) :
    {ctors : List (List Nat)} →
      (list : Syntax.Type.FieldList ctors) →
      {layer : (sigma (Space.Data.FieldList.layerFamily child list)).Carrier} →
      {raw : Σ ctor : Fin ctors.length, list.fieldDenote Carrier.Base.base ctor.val ×
        ((index : Fin (ctors.get ctor).length) →
          (child ((ctors.get ctor).get index)).denote Carrier.Base.base)} →
      FieldList.LayerLift child list layer raw →
      Space.Relation.Related (Syntax.Type.Ty.sumOf (list.parts child))
        (Space.Data.FieldList.closeLayerHom child list layer)
        (Syntax.Type.FieldList.closeLayer Carrier.Base.base child list raw)
  | _, .nil, _, _, .mk ctor _ _ => ctor.elim0
  | kids :: _, .cons field .nil, _, _, .mk ⟨0, _⟩ fieldRelated related =>
      Ty.closePart_related child kids field fieldRelated related
  | _, .cons _ .nil, _, _, .mk ⟨_ + 1, bound⟩ _ _ =>
      absurd (Nat.lt_of_succ_lt_succ bound) (Nat.not_lt_zero _)
  | kids :: _ :: _, .cons field (.cons _ _), _, _, .mk ⟨0, _⟩ fieldRelated related =>
      Ty.closePart_related child kids field fieldRelated related
  | _ :: _ :: _, .cons _ (.cons next rest), _, _, .mk ⟨ctor + 1, bound⟩ fieldRelated related =>
      FieldList.closeLayer_related child (.cons next rest)
        (.mk ⟨ctor, Nat.lt_of_succ_lt_succ bound⟩ fieldRelated related)

/-- A declaration's opened layers at a sort agree. -/
inductive Fields.LayerLift (child : Nat → Syntax.Type.Ty) {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children)
    (sort : Nat) :
    (treeLayer (Space.Data.Fields.signatureFields fields) (fun sort => Space.Types.space (child sort)) sort).Carrier →
    Probability.Tree.Layer (Syntax.Type.Children.signature children)
      (fun sort ctor => fields.fieldDenote Carrier.Base.base sort ctor.val)
      (fun sort => (child sort).denote Carrier.Base.base) sort → Prop
  | mk (ctor : (Syntax.Type.Children.signature children).Ctor sort)
      {field : (Space.Data.Fields.signatureFields fields sort ctor).Carrier}
      {image : fields.fieldDenote Carrier.Base.base sort ctor.val}
      {kids : (index : Fin ((Syntax.Type.Children.signature children).arity sort ctor)) →
        (Space.Types.space (child ((Syntax.Type.Children.signature children).childSort sort ctor index))).Carrier}
      {images : (index : Fin ((Syntax.Type.Children.signature children).arity sort ctor)) →
        (child ((Syntax.Type.Children.signature children).childSort sort ctor index)).denote Carrier.Base.base} :
      Space.Relation.Fields.fieldRelated fields sort ctor.val field image →
      (∀ index, Space.Relation.Related (child ((Syntax.Type.Children.signature children).childSort sort ctor index))
        (kids index) (images index)) →
      LayerLift child fields sort ⟨ctor, field, kids⟩ ⟨ctor, image, images⟩

/-- One sort's agreeing layers, read as the first sort's of a declaration. -/
theorem Fields.LayerLift.head (child : Nat → Syntax.Type.Ty) {kids : List (List Nat)}
    {others : Syntax.Type.Children} (head : Syntax.Type.FieldList kids)
    (tail : Syntax.Type.Fields others) :
    {layer : (sigma (Space.Data.FieldList.layerFamily child head)).Carrier} →
      {raw : Σ ctor : Fin kids.length, head.fieldDenote Carrier.Base.base ctor.val ×
        ((index : Fin (kids.get ctor).length) →
          (child ((kids.get ctor).get index)).denote Carrier.Base.base)} →
      FieldList.LayerLift child head layer raw →
      Fields.LayerLift child (.cons head tail) 0 layer raw
  | _, _, .mk ctor fieldRelated related =>
      .mk (fields := .cons head tail) (sort := 0) ctor fieldRelated related

/-- A declaration's agreeing layers at a sort, read one sort later in a longer one. -/
theorem Fields.LayerLift.tail (child : Nat → Syntax.Type.Ty) {kids : List (List Nat)}
    {others : Syntax.Type.Children} (head : Syntax.Type.FieldList kids)
    (tail : Syntax.Type.Fields others) (sort : Nat) :
    {layer : (treeLayer (Space.Data.Fields.signatureFields tail)
        (fun sort => Space.Types.space (child sort)) sort).Carrier} →
      {raw : Probability.Tree.Layer (Syntax.Type.Children.signature others)
        (fun sort ctor => tail.fieldDenote Carrier.Base.base sort ctor.val)
        (fun sort => (child sort).denote Carrier.Base.base) sort} →
      Fields.LayerLift child tail sort layer raw →
      Fields.LayerLift child (.cons head tail) (sort + 1) layer raw
  | _, _, .mk ctor fieldRelated related =>
      .mk (fields := .cons head tail) (sort := sort + 1) ctor fieldRelated related

/-- Opening a declaration's related layer at a sort gives an agreeing layer. -/
theorem Fields.openLayer_related (child : Nat → Syntax.Type.Ty) :
    {children : Syntax.Type.Children} →
      (fields : Syntax.Type.Fields children) →
      (sort : Nat) →
      {value : (Space.Types.space (fields.layerOver child sort)).Carrier} →
      {raw : (fields.layerOver child sort).denote Carrier.Base.base} →
      Space.Relation.Related (fields.layerOver child sort) value raw →
      Fields.LayerLift child fields sort (Space.Data.Fields.openLayerHom child fields sort value)
        (Syntax.Type.Fields.openLayer Carrier.Base.base child fields sort raw)
  | _, .nil, _, value, _, _ => value.1.elim0
  | _, .cons head _, 0, _, _, related =>
      Fields.LayerLift.head child head _ (FieldList.openLayer_related child head related)
  | _, .cons head tail, sort + 1, _, _, related =>
      Fields.LayerLift.tail child head tail sort (Fields.openLayer_related child tail sort related)

/-- Closing an agreeing layer gives a declaration's related layer at the sort. -/
theorem Fields.closeLayer_related (child : Nat → Syntax.Type.Ty) :
    {children : Syntax.Type.Children} →
      (fields : Syntax.Type.Fields children) →
      (sort : Nat) →
      {layer : (treeLayer (Space.Data.Fields.signatureFields fields)
        (fun sort => Space.Types.space (child sort)) sort).Carrier} →
      {raw : Probability.Tree.Layer (Syntax.Type.Children.signature children)
        (fun sort ctor => fields.fieldDenote Carrier.Base.base sort ctor.val)
        (fun sort => (child sort).denote Carrier.Base.base) sort} →
      Fields.LayerLift child fields sort layer raw →
      Space.Relation.Related (fields.layerOver child sort)
        (Space.Data.Fields.closeLayerHom child fields sort layer)
        (Syntax.Type.Fields.closeLayer Carrier.Base.base child fields sort raw)
  | _, .nil, _, _, _, .mk ctor _ _ => ctor.elim0
  | _, .cons head _, 0, _, _, .mk ctor fieldRelated kids =>
      FieldList.closeLayer_related child head (.mk ctor fieldRelated kids)
  | _, .cons _ tail, sort + 1, _, _, .mk ctor fieldRelated kids =>
      Fields.closeLayer_related child tail sort
        (.mk (fields := tail) (sort := sort) ctor fieldRelated kids)

/-- One sort's arrow of related algebras sends related layers to related results. -/
theorem Fields.algebraAt_related (child : Nat → Syntax.Type.Ty) :
    {children : Syntax.Type.Children} →
      (fields : Syntax.Type.Fields children) →
      (result : Nat → Syntax.Type.Ty) →
      {value : (Space.Types.space (Syntax.Type.Fields.algebraOver child fields result)).Carrier} →
      {raw : (Syntax.Type.Fields.algebraOver child fields result).denote Carrier.Base.base} →
      Space.Relation.Related (Syntax.Type.Fields.algebraOver child fields result) value raw →
      (sort : Nat) →
      {layer : (Space.Types.space (fields.layerOver child sort)).Carrier} →
      {rawLayer : (fields.layerOver child sort).denote Carrier.Base.base} →
      Space.Relation.Related (fields.layerOver child sort) layer rawLayer →
      Space.Relation.Related (result sort)
        (Space.Data.Fields.algebraAtHom child fields result sort value layer)
        (Syntax.Type.Fields.algebraAt Carrier.Base.base child fields result raw sort rawLayer)
  | _, .nil, _, _, _, _, _, layer, _, _ => layer.1.elim0
  | _, .cons _ .nil, _, _, _, related, 0, _, _, layerRelated => related _ _ layerRelated
  | _, .cons _ .nil, _, _, _, _, _ + 1, layer, _, _ => layer.1.elim0
  | _, .cons _ (.cons _ _), _, _, _, related, 0, _, _, layerRelated => related.1 _ _ layerRelated
  | _, .cons _ (.cons next rest), result, _, _, related, sort + 1, _, _, layerRelated =>
      Fields.algebraAt_related child (.cons next rest) (fun sort => result (sort + 1)) related.2
        sort layerRelated

/-- Rolling agreeing layers gives related trees. -/
theorem Fields.LayerLift.roll {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} {sort : Nat} :
    {layer : (treeLayer (Space.Data.Fields.signatureFields fields)
        (fun sort => Space.Types.space (.data children fields sort)) sort).Carrier} →
      {raw : Probability.Tree.Layer (Syntax.Type.Children.signature children)
        (fun sort ctor => fields.fieldDenote Carrier.Base.base sort ctor.val)
        (fun sort => (Syntax.Type.Ty.data children fields sort).denote Carrier.Base.base) sort} →
      Fields.LayerLift (.data children fields) fields sort layer raw →
      Space.Relation.Related (.data children fields sort) (Probability.Tree.roll layer)
        (Probability.Tree.roll raw)
  | _, _, .mk ctor fieldRelated kids => Probability.Tree.Lift.node ctor fieldRelated kids

/-- A roll of related layers relates to the raw roll. -/
@[trust_claim] theorem roll_related {children : Syntax.Type.Children}
    (fields : Syntax.Type.Fields children) (sort : Nat)
    {layer : (Space.Types.space (Syntax.Type.Ty.layer children fields sort)).Carrier}
    {raw : (Syntax.Type.Ty.layer children fields sort).denote Carrier.Base.base}
    (related : Space.Relation.Related (Syntax.Type.Ty.layer children fields sort) layer raw) :
    Space.Relation.Related (.data children fields sort) (Space.Data.roll fields sort layer)
      (Probability.Tree.roll (Syntax.Type.Fields.openLayer Carrier.Base.base _ fields sort raw)) :=
  Fields.LayerLift.roll (Fields.openLayer_related (.data children fields) fields sort related)

/-- An unroll of related trees relates to the raw unroll. -/
@[trust_claim] theorem unroll_related {children : Syntax.Type.Children}
    (fields : Syntax.Type.Fields children) (sort : Nat)
    {tree : (Space.Types.space (.data children fields sort)).Carrier}
    {raw : (Syntax.Type.Ty.data children fields sort).denote Carrier.Base.base}
    (related : Space.Relation.Related (.data children fields sort) tree raw) :
    Space.Relation.Related (Syntax.Type.Ty.layer children fields sort)
      (Space.Data.unroll fields sort tree)
      (Syntax.Type.Fields.closeLayer Carrier.Base.base _ fields sort
        (Probability.Tree.unroll raw)) := by
  change Probability.Tree.Lift _ tree raw at related
  cases related with
  | node ctor fieldRelated kids =>
      exact Fields.closeLayer_related _ fields sort (.mk ctor fieldRelated kids)

/-- A fold of related trees under related algebras relates to the raw fold. -/
@[trust_claim] theorem fold_related {children : Syntax.Type.Children}
    (fields : Syntax.Type.Fields children) (results : List Syntax.Type.Ty)
    {algebra : (Space.Types.space (Syntax.Type.Ty.algebra fields results)).Carrier}
    {rawAlgebra : (Syntax.Type.Ty.algebra fields results).denote Carrier.Base.base}
    (algebraRelated : Space.Relation.Related (Syntax.Type.Ty.algebra fields results) algebra
      rawAlgebra)
    {sort : Nat} {tree : (Space.Types.space (.data children fields sort)).Carrier}
    {raw : (Syntax.Type.Ty.data children fields sort).denote Carrier.Base.base}
    (related : Space.Relation.Related (.data children fields sort) tree raw) :
    Space.Relation.Related (results.getD sort .unit)
      (Space.Data.fold fields results sort (tree, algebra))
      (Probability.Tree.fold
        (fun sort layer =>
          Syntax.Type.Fields.algebraAt Carrier.Base.base _ fields _ rawAlgebra sort
            (Syntax.Type.Fields.closeLayer Carrier.Base.base _ fields sort layer))
        raw) := by
  change Probability.Tree.Lift _ tree raw at related
  induction related with
  | node ctor fieldRelated _ induction =>
      exact Fields.algebraAt_related _ fields _ algebraRelated _
        (Fields.closeLayer_related _ fields _ (.mk ctor fieldRelated induction))

end

end RePPL.Ch.Meaning.FirstOrder.Data
