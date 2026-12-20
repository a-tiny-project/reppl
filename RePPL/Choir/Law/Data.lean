module

public import RePPL.Choir.Semantics.Data
public import RePPL.Choir.Law.Agreement
public import RePPL.Ch.Meaning.FirstOrder.List

@[expose] public section

/-! Recursive data agrees with the space under any reading: opening and closing a
layer, rolling and unrolling, and applying an algebra's arrow preserve
`Agreement`. A fold's agreement depends on how the carrier sequences its
children's answers, so each reading proves it beside its evaluator. -/

set_option autoImplicit false

namespace RePPL.Choir.Law.Data

open RePPL.Ch RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type Probability.QuasiBorel

noncomputable section

variable {carrier : Dialect.Carrier} {reading : Reading carrier}

theorem childrenOpen_agrees (child : Nat → Ty) :
    (head : Nat) →
      (rest : List Nat) →
      {value : carrier.Value (Ty.children child head rest)} →
      {point : (Meaning.Space.Types.space (Ty.children child head rest)).Carrier} →
      Agreement reading (Ty.children child head rest) value point →
      (index : Fin (head :: rest).length) →
      Agreement reading (child ((head :: rest).get index))
        (Semantics.Data.childrenOpen child head rest value index)
        (Meaning.Space.Data.Ty.childrenAtHom child head rest index point)
  | _, [], _, _, related, ⟨0, _⟩ => related
  | _, [], _, _, _, ⟨_ + 1, bound⟩ => absurd (Nat.lt_of_succ_lt_succ bound) (Nat.not_lt_zero _)
  | _, _ :: _, _, _, related, ⟨0, _⟩ => related.1
  | _, next :: rest, _, _, related, ⟨position + 1, bound⟩ =>
      childrenOpen_agrees child next rest related.2 ⟨position, Nat.lt_of_succ_lt_succ bound⟩

theorem childrenClose_agrees (child : Nat → Ty) :
    (head : Nat) →
      (rest : List Nat) →
      {values : Semantics.Data.ChildValues carrier child (head :: rest)} →
      {points : (index : Fin (head :: rest).length) →
        (Meaning.Space.Types.space (child ((head :: rest).get index))).Carrier} →
      (∀ index, Agreement reading (child ((head :: rest).get index)) (values index) (points index)) →
      Agreement reading (Ty.children child head rest)
        (Semantics.Data.childrenClose child head rest values)
        (Meaning.Space.Data.Ty.childrenOfHom child head rest points)
  | _, [], _, _, related => related ⟨0, Nat.succ_pos _⟩
  | _, next :: rest, _, _, related =>
      ⟨related ⟨0, Nat.succ_pos _⟩,
        childrenClose_agrees child next rest fun index =>
          related ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩⟩

theorem partOpen_agrees (child : Nat → Ty) :
    (kids : List Nat) →
      (field : Ty) →
      {value : carrier.Value (Ty.part child kids field)} →
      {point : (Meaning.Space.Types.space (Ty.part child kids field)).Carrier} →
      Agreement reading (Ty.part child kids field) value point →
      Agreement reading field (Semantics.Data.partOpen child kids field value).1
          (Meaning.Space.Data.Ty.openPartHom child kids field point).1 ∧
        ∀ index,
          Agreement reading (child (kids.get index))
            ((Semantics.Data.partOpen child kids field value).2 index)
            ((Meaning.Space.Data.Ty.openPartHom child kids field point).2 index)
  | [], _, _, _, related => ⟨related, fun index => index.elim0⟩
  | head :: rest, _, _, _, related => ⟨related.1, childrenOpen_agrees child head rest related.2⟩

theorem partClose_agrees (child : Nat → Ty) :
    (kids : List Nat) →
      (field : Ty) →
      {value : carrier.Value field} →
      {point : (Meaning.Space.Types.space field).Carrier} →
      {values : Semantics.Data.ChildValues carrier child kids} →
      {points : (index : Fin kids.length) →
        (Meaning.Space.Types.space (child (kids.get index))).Carrier} →
      Agreement reading field value point →
      (∀ index, Agreement reading _ (values index) (points index)) →
      Agreement reading (Ty.part child kids field)
        (Semantics.Data.partClose child kids field (value, values))
        (Meaning.Space.Data.Ty.closePartHom child kids field (point, points))
  | [], _, _, _, _, _, fieldRelated, _ => fieldRelated
  | head :: rest, _, _, _, _, _, fieldRelated, related =>
      ⟨fieldRelated, childrenClose_agrees child head rest related⟩

inductive OpenedAgrees (reading : Reading carrier) (child : Nat → Ty) {ctors : List (List Nat)} (list : FieldList ctors) :
    Semantics.Data.Opened carrier child ctors list →
    (Space.sigma (Meaning.Space.Data.FieldList.layerFamily child list)).Carrier → Prop
  | mk (ctor : Fin ctors.length) {value : carrier.FieldListValue list ctor.val}
      {point : (Meaning.Space.Types.FieldList.fieldSpace list ctor.val).Carrier}
      {values : Semantics.Data.ChildValues carrier child (ctors.get ctor)}
      {points : (index : Fin (ctors.get ctor).length) →
        (Meaning.Space.Types.space (child ((ctors.get ctor).get index))).Carrier} :
      AgreementFieldList reading list ctor.val value point →
      (∀ index, Agreement reading (child ((ctors.get ctor).get index)) (values index) (points index)) →
      OpenedAgrees reading child list ⟨ctor, value, values⟩ ⟨ctor, point, points⟩

theorem sumShift_agrees (child : Nat → Ty) {kids other : List Nat} {others : List (List Nat)}
    (field : Ty) (next : FieldList (other :: others))
    {value : Semantics.Data.Opened carrier child (other :: others) next}
    {point : (Space.sigma (Meaning.Space.Data.FieldList.layerFamily child next)).Carrier}
    (related : OpenedAgrees reading child next value point) :
    OpenedAgrees reading (ctors := kids :: other :: others) child (.cons field next)
      (Semantics.Data.sumShift value)
      (Meaning.Space.Data.FieldList.shiftHom child field next point) := by
  cases related with
  | mk ctor fieldRelated related =>
      exact .mk (ctors := kids :: other :: others) (list := .cons field next)
        ⟨ctor.val + 1, Nat.succ_lt_succ ctor.isLt⟩ fieldRelated related

theorem sumOpen_agrees (child : Nat → Ty) {ctors : List (List Nat)} (list : FieldList ctors) :
    {value : carrier.Value (Ty.sumOf (list.parts child))} →
      {point : (Meaning.Space.Types.space (Ty.sumOf (list.parts child))).Carrier} →
      Agreement reading (Ty.sumOf (list.parts child)) value point →
      OpenedAgrees reading child list (Semantics.Data.sumOpen child list value)
        (Meaning.Space.Data.FieldList.openLayerHom child list point) := by
  refine TyFold.walkList (onTy := fun _ => True) (onFields := fun _ => True)
    (onList := fun list =>
      ∀ {value : carrier.Value (Ty.sumOf (list.parts child))}
        {point : (Meaning.Space.Types.space (Ty.sumOf (list.parts child))).Carrier},
        Agreement reading (Ty.sumOf (list.parts child)) value point →
          OpenedAgrees reading child list (Semantics.Data.sumOpen child list value)
            (Meaning.Space.Data.FieldList.openLayerHom child list point))
    ?_ list
  refine { unit := trivial
           bool := trivial
           atom := trivial
           nat := trivial
           real := fun _ => trivial
           index := fun _ => trivial
           product := fun _ _ _ _ => trivial
           sum := fun _ _ _ _ => trivial
           arrow := fun _ _ _ _ => trivial
           tensor := fun _ _ _ => trivial
           thunk := fun _ _ _ => trivial
           data := fun _ _ _ _ => trivial
           fieldsNil := trivial
           fieldsCons := fun _ _ _ _ => trivial
           listNil := ?_
           listCons := ?_ }
  · intro value _ _; exact value.1.elim0
  · intro kids others field tail _ tailIH
    cases others with
    | nil =>
        have empty := FieldList.eq_nil tail
        subst tail
        intro value point related
        have opened := partOpen_agrees child kids field related
        exact .mk (ctors := [kids]) (list := .cons field .nil) ⟨0, Nat.succ_pos _⟩ opened.1 opened.2
    | cons other others =>
        let next := tail.head
        let rest := tail.tail
        have same : tail = .cons next rest := (FieldList.cons_head_tail tail).symm
        rw [same] at tailIH ⊢
        change ∀ (value : carrier.Value (Ty.part child kids field) ⊕
            carrier.Value (Ty.sumOf ((FieldList.cons next rest).parts child)))
          (point : (Meaning.Space.Types.space (Ty.part child kids field)).Carrier ⊕
            (Meaning.Space.Types.space (Ty.sumOf ((FieldList.cons next rest).parts child))).Carrier),
          Agreement reading (.sum (Ty.part child kids field) (Ty.sumOf ((FieldList.cons next rest).parts child)))
            value point → _
        rintro (part | later) (semanticPart | semanticLater) related
        · have opened := partOpen_agrees child kids field related
          exact .mk (ctors := kids :: other :: others) (list := .cons field (.cons next rest))
            ⟨0, Nat.succ_pos _⟩ opened.1 opened.2
        · exact False.elim related
        · exact False.elim related
        · exact sumShift_agrees child field (.cons next rest) (tailIH related)

theorem sumClose_agrees (child : Nat → Ty) {ctors : List (List Nat)} (list : FieldList ctors) :
    {value : Semantics.Data.Opened carrier child ctors list} →
      {point : (Space.sigma (Meaning.Space.Data.FieldList.layerFamily child list)).Carrier} →
      OpenedAgrees reading child list value point →
      Agreement reading (Ty.sumOf (list.parts child)) (Semantics.Data.sumClose child list value)
        (Meaning.Space.Data.FieldList.closeLayerHom child list point) := by
  refine TyFold.walkList (onTy := fun _ => True) (onFields := fun _ => True)
    (onList := fun {ctors} list =>
      ∀ {value : Semantics.Data.Opened carrier child ctors list}
        {point : (Space.sigma (Meaning.Space.Data.FieldList.layerFamily child list)).Carrier},
        OpenedAgrees reading child list value point →
          Agreement reading (Ty.sumOf (list.parts child)) (Semantics.Data.sumClose child list value)
            (Meaning.Space.Data.FieldList.closeLayerHom child list point))
    ?_ list
  refine { unit := trivial
           bool := trivial
           atom := trivial
           nat := trivial
           real := fun _ => trivial
           index := fun _ => trivial
           product := fun _ _ _ _ => trivial
           sum := fun _ _ _ _ => trivial
           arrow := fun _ _ _ _ => trivial
           tensor := fun _ _ _ => trivial
           thunk := fun _ _ _ => trivial
           data := fun _ _ _ _ => trivial
           fieldsNil := trivial
           fieldsCons := fun _ _ _ _ => trivial
           listNil := ?_
           listCons := ?_ }
  · intro value point related
    cases related with
    | mk ctor _ _ => exact ctor.elim0
  · intro kids others field tail _ tailIH
    cases others with
    | nil =>
        have empty := FieldList.eq_nil tail
        subst tail
        intro value point related
        cases related with
        | mk ctor fieldRelated related =>
            rcases ctor with ⟨position, bound⟩
            cases position with
            | zero => exact partClose_agrees child kids field fieldRelated related
            | succ position => exact absurd (Nat.lt_of_succ_lt_succ bound) (Nat.not_lt_zero _)
    | cons other others =>
        let next := tail.head
        let rest := tail.tail
        have same : tail = .cons next rest := (FieldList.cons_head_tail tail).symm
        rw [same] at tailIH ⊢
        intro value point related
        cases related with
        | mk ctor fieldRelated related =>
            rcases ctor with ⟨position, bound⟩
            cases position with
            | zero => exact partClose_agrees child kids field fieldRelated related
            | succ position =>
                exact tailIH (.mk ⟨position, Nat.lt_of_succ_lt_succ bound⟩ fieldRelated related)

inductive LayerAgrees (reading : Reading carrier) (child : Nat → Ty) {children : Children} (fields : Fields children)
    (sort : Nat) : Semantics.Data.DataLayer carrier fields (fun sort => carrier.Value (child sort)) sort →
    (Space.treeLayer (Meaning.Space.Data.Fields.signatureFields fields)
      (fun sort => Meaning.Space.Types.space (child sort)) sort).Carrier → Prop
  | mk (ctor : (Children.signature children).Ctor sort)
      {value : carrier.FieldsValue fields sort ctor.val}
      {point : (Meaning.Space.Data.Fields.signatureFields fields sort ctor).Carrier}
      {values : (index : Fin ((Children.signature children).arity sort ctor)) →
        carrier.Value (child ((Children.signature children).childSort sort ctor index))}
      {points : (index : Fin ((Children.signature children).arity sort ctor)) →
        (Meaning.Space.Types.space (child ((Children.signature children).childSort sort ctor index))).Carrier} :
      AgreementFields reading fields sort ctor.val value point →
      (∀ index, Agreement reading (child ((Children.signature children).childSort sort ctor index))
        (values index) (points index)) →
      LayerAgrees reading child fields sort ⟨ctor, value, values⟩ ⟨ctor, point, points⟩

theorem LayerAgrees.head (child : Nat → Ty) {kids : List (List Nat)} {others : Children}
    (head : FieldList kids) (tail : Fields others) :
    {value : Semantics.Data.Opened carrier child kids head} →
      {point : (Space.sigma (Meaning.Space.Data.FieldList.layerFamily child head)).Carrier} →
      OpenedAgrees reading child head value point →
      LayerAgrees reading child (.cons head tail) 0 (Semantics.Data.openedLayer value) point
  | _, _, .mk ctor fieldRelated related =>
      .mk (fields := .cons head tail) (sort := 0) ctor fieldRelated related

theorem LayerAgrees.tail (child : Nat → Ty) {kids : List (List Nat)} {others : Children}
    (head : FieldList kids) (tail : Fields others) (sort : Nat) :
    {value : Semantics.Data.DataLayer carrier tail (fun sort => carrier.Value (child sort)) sort} →
      {point : (Space.treeLayer (Meaning.Space.Data.Fields.signatureFields tail)
        (fun sort => Meaning.Space.Types.space (child sort)) sort).Carrier} →
      LayerAgrees reading child tail sort value point →
      LayerAgrees reading child (.cons head tail) (sort + 1) value point
  | _, _, .mk ctor fieldRelated related =>
      .mk (fields := .cons head tail) (sort := sort + 1) ctor fieldRelated related

theorem layerOpen_agrees (child : Nat → Ty) :
    {children : Children} →
      (fields : Fields children) →
      (sort : Nat) →
      {value : carrier.Value (fields.layerOver child sort)} →
      {point : (Meaning.Space.Types.space (fields.layerOver child sort)).Carrier} →
      Agreement reading (fields.layerOver child sort) value point →
      LayerAgrees reading child fields sort (Semantics.Data.layerOpen fields child sort value)
        (Meaning.Space.Data.Fields.openLayerHom child fields sort point) := by
  intro children fields
  refine TyFold.walkFields (onTy := fun _ => True) (onList := fun _ => True)
    (onFields := fun fields =>
      (sort : Nat) →
        {value : carrier.Value (fields.layerOver child sort)} →
        {point : (Meaning.Space.Types.space (fields.layerOver child sort)).Carrier} →
        Agreement reading (fields.layerOver child sort) value point →
        LayerAgrees reading child fields sort (Semantics.Data.layerOpen fields child sort value)
          (Meaning.Space.Data.Fields.openLayerHom child fields sort point))
    ?_ fields
  refine { unit := trivial
           bool := trivial
           atom := trivial
           nat := trivial
           real := fun _ => trivial
           index := fun _ => trivial
           product := fun _ _ _ _ => trivial
           sum := fun _ _ _ _ => trivial
           arrow := fun _ _ _ _ => trivial
           tensor := fun _ _ _ => trivial
           thunk := fun _ _ _ => trivial
           data := fun _ _ _ _ => trivial
           fieldsNil := ?_
           fieldsCons := ?_
           listNil := trivial
           listCons := fun _ _ _ _ => trivial }
  · intro sort value _ _; exact value.1.elim0
  · intro ctors rest head tail _ tailIH sort
    cases sort with
    | zero =>
        intro value point related; exact LayerAgrees.head child head tail
          (sumOpen_agrees child head related)
    | succ sort =>
        intro value point related; exact LayerAgrees.tail child head tail sort (tailIH sort related)

theorem layerClose_agrees (child : Nat → Ty) :
    {children : Children} →
      (fields : Fields children) →
      (sort : Nat) →
      {value : Semantics.Data.DataLayer carrier fields (fun sort => carrier.Value (child sort)) sort} →
      {point : (Space.treeLayer (Meaning.Space.Data.Fields.signatureFields fields)
        (fun sort => Meaning.Space.Types.space (child sort)) sort).Carrier} →
      LayerAgrees reading child fields sort value point →
      Agreement reading (fields.layerOver child sort)
        (Semantics.Data.layerClose fields child sort value)
        (Meaning.Space.Data.Fields.closeLayerHom child fields sort point) := by
  intro children fields
  refine TyFold.walkFields (onTy := fun _ => True) (onList := fun _ => True)
    (onFields := fun fields =>
      (sort : Nat) →
        {value : Semantics.Data.DataLayer carrier fields (fun sort => carrier.Value (child sort)) sort} →
        {point : (Space.treeLayer (Meaning.Space.Data.Fields.signatureFields fields)
          (fun sort => Meaning.Space.Types.space (child sort)) sort).Carrier} →
        LayerAgrees reading child fields sort value point →
        Agreement reading (fields.layerOver child sort)
          (Semantics.Data.layerClose fields child sort value)
          (Meaning.Space.Data.Fields.closeLayerHom child fields sort point))
    ?_ fields
  refine { unit := trivial
           bool := trivial
           atom := trivial
           nat := trivial
           real := fun _ => trivial
           index := fun _ => trivial
           product := fun _ _ _ _ => trivial
           sum := fun _ _ _ _ => trivial
           arrow := fun _ _ _ _ => trivial
           tensor := fun _ _ _ => trivial
           thunk := fun _ _ _ => trivial
           data := fun _ _ _ _ => trivial
           fieldsNil := ?_
           fieldsCons := ?_
           listNil := trivial
           listCons := fun _ _ _ _ => trivial }
  · intro sort value point related
    cases related with
    | mk ctor _ _ => exact ctor.elim0
  · intro ctors rest head tail _ tailIH sort value point related
    cases sort with
    | zero =>
        cases related with
        | mk ctor fieldRelated kids => exact sumClose_agrees child head (.mk ctor fieldRelated kids)
    | succ sort =>
        cases related with
        | mk ctor fieldRelated kids =>
            exact tailIH sort (.mk (fields := tail) (sort := sort) ctor fieldRelated kids)

theorem LayerAgrees.roll {children : Children} {fields : Fields children} {sort : Nat} :
    {value : Semantics.Data.DataLayer carrier fields
        (fun sort => carrier.Value (.data children fields sort)) sort} →
      {point : (Space.treeLayer (Meaning.Space.Data.Fields.signatureFields fields)
        (fun sort => Meaning.Space.Types.space (.data children fields sort)) sort).Carrier} →
      LayerAgrees reading (.data children fields) fields sort value point →
      Agreement reading (.data children fields sort) (Probability.Tree.roll value)
        (Probability.Tree.roll point)
  | _, _, .mk ctor fieldRelated kids => Probability.Tree.Lift.node ctor fieldRelated kids

theorem rollData_agrees {children : Children} (fields : Fields children) (sort : Nat)
    {value : carrier.Value (Ty.layer children fields sort)}
    {point : (Meaning.Space.Types.space (Ty.layer children fields sort)).Carrier}
    (related : Agreement reading (Ty.layer children fields sort) value point) :
    Agreement reading (.data children fields sort) (Semantics.Data.rollData fields sort value)
      (Meaning.Space.Data.roll fields sort point) :=
  LayerAgrees.roll (layerOpen_agrees (.data children fields) fields sort related)

theorem unrollData_agrees {children : Children} (fields : Fields children) (sort : Nat)
    {value : carrier.Value (.data children fields sort)}
    {point : (Meaning.Space.Types.space (.data children fields sort)).Carrier}
    (related : Agreement reading (.data children fields sort) value point) :
    Agreement reading (Ty.layer children fields sort) (Semantics.Data.unrollData fields sort value)
      (Meaning.Space.Data.unroll fields sort point) := by
  change Probability.Tree.Lift _ value point at related
  cases related with
  | node ctor fieldRelated kids =>
      exact layerClose_agrees _ fields sort (.mk ctor fieldRelated kids)

/-- A shape's positions agree with the encoded list wherever the reading takes
the unit and each index to itself. -/
theorem positionsData_agrees (shape : Shape) (unit : reading.atomic .unit () ())
    (each : ∀ index : Shape.Index shape, reading.atomic (.index shape) index index) :
    ∀ items : List (Shape.Index shape),
      Agreement reading (.list (.index shape))
        (Semantics.Data.positionsData carrier shape items)
        (Meaning.FirstOrder.List.encode (element := .index shape) items)
  | [] => by
      rw [← Meaning.FirstOrder.List.roll_nil]
      exact rollData_agrees (Ty.list.fields (.index shape)) 0 (value := Sum.inl ())
        (point := Sum.inl ()) unit
  | head :: rest => by
      rw [← Meaning.FirstOrder.List.roll_cons]
      exact rollData_agrees (Ty.list.fields (.index shape)) 0
        (value := Sum.inr (head, Semantics.Data.positionsData carrier shape rest))
        (point := Sum.inr (head, Meaning.FirstOrder.List.encode (element := .index shape) rest))
        ⟨each head, positionsData_agrees shape unit each rest⟩

theorem algebraArrow_agrees (child : Nat → Ty) :
    {children : Children} →
      (fields : Fields children) →
      (result : Nat → Ty) →
      {value : carrier.Value (fields.algebraOver child result)} →
      {point : (Meaning.Space.Types.space (fields.algebraOver child result)).Carrier} →
      Agreement reading (fields.algebraOver child result) value point →
      (sort : Nat) →
      {layer : carrier.Value (fields.layerOver child sort)} →
      {semanticLayer : (Meaning.Space.Types.space (fields.layerOver child sort)).Carrier} →
      Agreement reading (fields.layerOver child sort) layer semanticLayer →
      {answer : carrier.effect (carrier.Value (result sort))} →
      Semantics.Data.algebraArrow child fields result value sort layer = some answer →
      reading.answer (Agreement reading (result sort)) answer
        (Meaning.Space.Data.Fields.algebraAtHom child fields result sort point semanticLayer) := by
  intro children fields
  refine TyFold.walkFields (onTy := fun _ => True) (onList := fun _ => True)
    (onFields := fun fields =>
      (result : Nat → Ty) →
        {value : carrier.Value (fields.algebraOver child result)} →
        {point : (Meaning.Space.Types.space (fields.algebraOver child result)).Carrier} →
        Agreement reading (fields.algebraOver child result) value point →
        (sort : Nat) →
        {layer : carrier.Value (fields.layerOver child sort)} →
        {semanticLayer : (Meaning.Space.Types.space (fields.layerOver child sort)).Carrier} →
        Agreement reading (fields.layerOver child sort) layer semanticLayer →
        {answer : carrier.effect (carrier.Value (result sort))} →
        Semantics.Data.algebraArrow child fields result value sort layer = some answer →
        reading.answer (Agreement reading (result sort)) answer
          (Meaning.Space.Data.Fields.algebraAtHom child fields result sort point semanticLayer))
    ?_ fields
  refine { unit := trivial
           bool := trivial
           atom := trivial
           nat := trivial
           real := fun _ => trivial
           index := fun _ => trivial
           product := fun _ _ _ _ => trivial
           sum := fun _ _ _ _ => trivial
           arrow := fun _ _ _ _ => trivial
           tensor := fun _ _ _ => trivial
           thunk := fun _ _ _ => trivial
           data := fun _ _ _ _ => trivial
           fieldsNil := ?_
           fieldsCons := ?_
           listNil := trivial
           listCons := fun _ _ _ _ => trivial }
  · intro result value point related sort layer semanticLayer layerRelated answer ran
    exact layer.1.elim0
  · intro ctors others head tail _ tailIH
    cases others with
    | nil =>
        have empty := Fields.eq_nil tail
        subst tail
        intro result value point related sort
        cases sort with
        | zero =>
            intro layer semanticLayer layerRelated answer ran
            exact related _ _ layerRelated _ ran
        | succ sort => intro layer _ _ _ _; exact layer.1.elim0
    | cons other others =>
        let next := tail.head
        let rest := tail.tail
        have same : tail = .cons next rest := (Fields.cons_head_tail tail).symm
        rw [same] at tailIH ⊢
        intro result value point related sort
        cases sort with
        | zero =>
            intro layer semanticLayer layerRelated answer ran
            exact related.1 _ _ layerRelated _ ran
        | succ sort =>
            intro layer semanticLayer layerRelated answer ran
            exact tailIH (fun sort => result (sort + 1)) related.2 sort layerRelated ran

end

end RePPL.Choir.Law.Data
