module

public import RePPL.Ch.Meaning.Space.Types
meta import Trust.Claim

/-!
# Trees of a declaration

A declaration's trees are Probability's, and a layer of one is a right-nested sum
of right-nested products. `Fields.openLayerHom` and `Fields.closeLayerHom` carry
a layer between the two, in one recursion over the declaration, so the three
operations and their laws are Probability's with the bridge composed on.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Space.Data

open Probability QuasiBorel QuasiBorel.Space

noncomputable section

/-- The empty sum has no points, so a morphism leaves it to anywhere. -/
def Ty.emptyHom {target : Space Types.randomSource} :
    Hom (Types.space (Syntax.Type.Ty.sumOf [])) target where
  toFun := fun value => value.1.elim0
  map_random := fun {random} _ => (random Real.Construction.Dedekind.zero).1.elim0

/-- The spaces of a constructor's children, by position. -/
@[reducible] def Ty.childSpaces (child : Nat → Syntax.Type.Ty) (kids : List Nat) :
    Fin kids.length → Space Types.randomSource :=
  fun index => Types.space (child (kids.get index))

/-- A constructor's children, right-nested, read by position. -/
def Ty.childrenAtHom (child : Nat → Syntax.Type.Ty) :
    (head : Nat) →
      (rest : List Nat) →
      (index : Fin (head :: rest).length) →
      Hom (Types.space (Syntax.Type.Ty.children child head rest))
        (Ty.childSpaces child (head :: rest) index)
  | _, [], ⟨0, _⟩ => Hom.identity _
  | _, [], ⟨_ + 1, bound⟩ => absurd (Nat.lt_of_succ_lt_succ bound) (Nat.not_lt_zero _)
  | _, _ :: _, ⟨0, _⟩ => first _ _
  | _, next :: rest, ⟨position + 1, bound⟩ =>
      Hom.comp (Ty.childrenAtHom child next rest ⟨position, Nat.lt_of_succ_lt_succ bound⟩)
        (second _ _)

/-- A constructor's children by position, right-nested. -/
def Ty.childrenOfHom (child : Nat → Syntax.Type.Ty) :
    (head : Nat) →
      (rest : List Nat) →
      Hom (pi (Ty.childSpaces child (head :: rest)))
        (Types.space (Syntax.Type.Ty.children child head rest))
  | head, [] => project (Ty.childSpaces child [head]) ⟨0, Nat.succ_pos _⟩
  | head, next :: rest =>
      pair (project (Ty.childSpaces child (head :: next :: rest)) ⟨0, Nat.succ_pos _⟩)
        (Hom.comp (Ty.childrenOfHom child next rest)
          (tuple fun index =>
            project (Ty.childSpaces child (head :: next :: rest))
              ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩))

/-- One constructor's part of a layer, as its field and its children by position. -/
def Ty.openPartHom (child : Nat → Syntax.Type.Ty) :
    (kids : List Nat) →
      (field : Syntax.Type.Ty) →
      Hom (Types.space (Syntax.Type.Ty.part child kids field))
        (product (Types.space field) (pi (Ty.childSpaces child kids)))
  | [], _ => pair (Hom.identity _) (tuple fun index => index.elim0)
  | head :: rest, _ => productMap (Hom.identity _) (tuple (Ty.childrenAtHom child head rest))

/-- A constructor's field and its children by position, as its part of a layer. -/
def Ty.closePartHom (child : Nat → Syntax.Type.Ty) :
    (kids : List Nat) →
      (field : Syntax.Type.Ty) →
      Hom (product (Types.space field) (pi (Ty.childSpaces child kids)))
        (Types.space (Syntax.Type.Ty.part child kids field))
  | [], _ => first _ _
  | head :: rest, _ => productMap (Hom.identity _) (Ty.childrenOfHom child head rest)

/-- One sort's layer at each constructor, in Probability's form. -/
@[reducible] def FieldList.layerFamily (child : Nat → Syntax.Type.Ty) {ctors : List (List Nat)}
    (list : Syntax.Type.FieldList ctors) : Fin ctors.length → Space Types.randomSource :=
  fun ctor =>
    product (Types.FieldList.fieldSpace list ctor.val) (pi (Ty.childSpaces child (ctors.get ctor)))

/-- A layer of a sort's later constructors, as a layer of the whole sort. -/
def FieldList.shiftHom (child : Nat → Syntax.Type.Ty) {kids other : List Nat}
    {others : List (List Nat)} (field : Syntax.Type.Ty)
    (next : Syntax.Type.FieldList (other :: others)) :
    Hom (sigma (FieldList.layerFamily child next))
      (sigma (FieldList.layerFamily (ctors := kids :: other :: others) child (.cons field next))) :=
  sigmaCopair (spaces := FieldList.layerFamily child next) fun
    | ⟨ctor, bound⟩ =>
        sigmaMk (FieldList.layerFamily (ctors := kids :: other :: others) child (.cons field next))
          ⟨ctor + 1, Nat.succ_lt_succ bound⟩

/-- One sort's layer, as Probability's. -/
def FieldList.openLayerHom (child : Nat → Syntax.Type.Ty) :
    {ctors : List (List Nat)} →
      (list : Syntax.Type.FieldList ctors) →
      Hom (Types.space (Syntax.Type.Ty.sumOf (list.parts child)))
        (sigma (FieldList.layerFamily child list))
  | _, .nil => Ty.emptyHom
  | kids :: _, .cons field .nil =>
      Hom.comp (sigmaMk (FieldList.layerFamily child (.cons field .nil)) ⟨0, Nat.succ_pos _⟩)
        (Ty.openPartHom child kids field)
  | kids :: other :: others, .cons field (.cons next rest) =>
      copair
        (Hom.comp
          (sigmaMk
            (FieldList.layerFamily (ctors := kids :: other :: others) child
              (.cons field (.cons next rest)))
            ⟨0, Nat.succ_pos _⟩)
          (Ty.openPartHom child kids field))
        (Hom.comp (FieldList.shiftHom child field (.cons next rest))
          (FieldList.openLayerHom child (.cons next rest)))

/-- Probability's layer of one sort, as the sort's right-nested sum. -/
def FieldList.closeLayerHom (child : Nat → Syntax.Type.Ty) :
    {ctors : List (List Nat)} →
      (list : Syntax.Type.FieldList ctors) →
      Hom (sigma (FieldList.layerFamily child list))
        (Types.space (Syntax.Type.Ty.sumOf (list.parts child)))
  | _, .nil => sigmaCopair (spaces := FieldList.layerFamily child .nil) fun ctor => ctor.elim0
  | kids :: _, .cons field .nil =>
      sigmaCopair (spaces := FieldList.layerFamily child (.cons field .nil)) fun ctor =>
        match ctor with
        | ⟨0, _⟩ => Ty.closePartHom child kids field
        | ⟨_ + 1, bound⟩ => absurd (Nat.lt_of_succ_lt_succ bound) (Nat.not_lt_zero _)
  | kids :: _ :: _, .cons field (.cons next rest) =>
      sigmaCopair (spaces := FieldList.layerFamily child (.cons field (.cons next rest)))
        fun ctor =>
          match ctor with
          | ⟨0, _⟩ => Hom.comp (inl _ _) (Ty.closePartHom child kids field)
          | ⟨ctor + 1, bound⟩ =>
              Hom.comp (inr _ _)
                (Hom.comp (FieldList.closeLayerHom child (.cons next rest))
                  (sigmaMk (FieldList.layerFamily child (.cons next rest))
                    ⟨ctor, Nat.lt_of_succ_lt_succ bound⟩))

/-- Probability's field spaces of a declaration. -/
@[reducible] def Fields.signatureFields {children : Syntax.Type.Children}
    (fields : Syntax.Type.Fields children) :
    ∀ sort, (Syntax.Type.Children.signature children).Ctor sort → Space Types.randomSource :=
  fun sort ctor => Types.Fields.fieldSpace fields sort ctor.val

/-- A declaration's layer at a sort, as Probability's layer. -/
def Fields.openLayerHom (child : Nat → Syntax.Type.Ty) :
    {children : Syntax.Type.Children} →
      (fields : Syntax.Type.Fields children) →
      (sort : Nat) →
      Hom (Types.space (fields.layerOver child sort))
        (treeLayer (Fields.signatureFields fields) (fun sort => Types.space (child sort)) sort)
  | _, .nil, _ => Ty.emptyHom
  | _, .cons head _, 0 => FieldList.openLayerHom child head
  | _, .cons _ tail, sort + 1 => Fields.openLayerHom child tail sort

/-- Probability's layer at a sort, as a declaration's. -/
def Fields.closeLayerHom (child : Nat → Syntax.Type.Ty) :
    {children : Syntax.Type.Children} →
      (fields : Syntax.Type.Fields children) →
      (sort : Nat) →
      Hom (treeLayer (Fields.signatureFields fields) (fun sort => Types.space (child sort)) sort)
        (Types.space (fields.layerOver child sort))
  | _, .nil, _ => FieldList.closeLayerHom child .nil
  | _, .cons head _, 0 => FieldList.closeLayerHom child head
  | _, .cons _ tail, sort + 1 => Fields.closeLayerHom child tail sort

/-- One sort's arrow of an algebra. A sort past the last has an empty layer. -/
def Fields.algebraAtHom (child : Nat → Syntax.Type.Ty) :
    {children : Syntax.Type.Children} →
      (fields : Syntax.Type.Fields children) →
      (result : Nat → Syntax.Type.Ty) →
      (sort : Nat) →
      Hom (Types.space (Syntax.Type.Fields.algebraOver child fields result))
        (exponential (Types.space (fields.layerOver child sort)) (Types.space (result sort)))
  | _, .nil, _, _ => curry (Hom.comp Ty.emptyHom (second _ _))
  | _, .cons _ .nil, _, 0 => Hom.identity _
  | _, .cons _ .nil, _, _ + 1 => curry (Hom.comp Ty.emptyHom (second _ _))
  | _, .cons _ (.cons _ _), _, 0 => first _ _
  | _, .cons _ (.cons next rest), result, sort + 1 =>
      Hom.comp (Fields.algebraAtHom child (.cons next rest) (fun sort => result (sort + 1)) sort)
        (second _ _)

/-- Build a tree from one layer of a declaration. -/
def roll {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children) (sort : Nat) :
    Hom (Types.space (Syntax.Type.Ty.layer children fields sort))
      (Types.space (.data children fields sort)) :=
  Hom.comp (treeRoll (Fields.signatureFields fields) sort)
    (Fields.openLayerHom (.data children fields) fields sort)

/-- The root layer of a tree. -/
def unroll {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children) (sort : Nat) :
    Hom (Types.space (.data children fields sort))
      (Types.space (Syntax.Type.Ty.layer children fields sort)) :=
  Hom.comp (Fields.closeLayerHom (.data children fields) fields sort)
    (treeUnroll (Fields.signatureFields fields) sort)

/-- One sort's step of a fold: read the sort's arrow from the algebra and apply
it to the layer of results. -/
def step {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children)
    (results : List Syntax.Type.Ty) (sort : Nat) :
    Hom
      (product
        (treeLayer (Fields.signatureFields fields)
          (fun sort => Types.space (results.getD sort .unit)) sort)
        (Types.space (Syntax.Type.Ty.algebra fields results)))
      (Types.space (results.getD sort .unit)) :=
  Hom.comp (evaluate _ _)
    (pair
      (Hom.comp
        (Fields.algebraAtHom (fun child => results.getD child .unit) fields
          (fun sort => results.getD sort .unit) sort)
        (second _ _))
      (Hom.comp (Fields.closeLayerHom (fun child => results.getD child .unit) fields sort)
        (first _ _)))

/-- The catamorphism of a declaration's trees under an algebra. -/
def fold {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children)
    (results : List Syntax.Type.Ty) (sort : Nat) :
    Hom
      (product (Types.space (.data children fields sort))
        (Types.space (Syntax.Type.Ty.algebra fields results)))
      (Types.space (results.getD sort .unit)) :=
  treeFold (Fields.signatureFields fields)
    (result := fun sort => Types.space (results.getD sort .unit))
    (parameter := Types.space (Syntax.Type.Ty.algebra fields results)) (Data.step fields results)
    sort

/-- The catamorphism of a declaration's trees into any sort-indexed family of
spaces, under an algebra on Probability's layers that shares a parameter. -/
def foldHom {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children)
    {result : Nat → Space Types.randomSource} {parameter : Space Types.randomSource}
    (algebra : ∀ sort,
      Hom (product (treeLayer (Fields.signatureFields fields) result sort) parameter) (result sort))
    (sort : Nat) :
    Hom (product (Types.space (.data children fields sort)) parameter) (result sort) :=
  treeFold (Fields.signatureFields fields) algebra sort

@[trust_claim] theorem foldHom_apply {children : Syntax.Type.Children}
    (fields : Syntax.Type.Fields children) {result : Nat → Space Types.randomSource}
    {parameter : Space Types.randomSource}
    (algebra : ∀ sort,
      Hom (product (treeLayer (Fields.signatureFields fields) result sort) parameter) (result sort))
    {sort : Nat} (tree : (Types.space (.data children fields sort)).Carrier)
    (captured : parameter.Carrier) :
    Data.foldHom fields algebra sort (tree, captured) =
      Tree.fold (Field := fun sort ctor => (Fields.signatureFields fields sort ctor).Carrier)
        (fun sort layer => algebra sort (layer, captured)) tree :=
  rfl

/-! ### The bridge is an isomorphism -/

theorem Ty.childrenOf_childrenAt (child : Nat → Syntax.Type.Ty) :
    (head : Nat) →
      (rest : List Nat) →
      (value : (Types.space (Syntax.Type.Ty.children child head rest)).Carrier) →
      Ty.childrenOfHom child head rest (tuple (Ty.childrenAtHom child head rest) value) = value
  | _, [], _ => rfl
  | _, next :: rest, value => Prod.ext rfl (Ty.childrenOf_childrenAt child next rest value.2)

theorem Ty.childrenAt_childrenOf (child : Nat → Syntax.Type.Ty) :
    (head : Nat) →
      (rest : List Nat) →
      (values : (pi fun index : Fin (head :: rest).length =>
        Types.space (child ((head :: rest).get index))).Carrier) →
      (index : Fin (head :: rest).length) →
      Ty.childrenAtHom child head rest index (Ty.childrenOfHom child head rest values) =
        values index
  | _, [], _, ⟨0, _⟩ => rfl
  | _, [], _, ⟨_ + 1, bound⟩ => absurd (Nat.lt_of_succ_lt_succ bound) (Nat.not_lt_zero _)
  | _, _ :: _, _, ⟨0, _⟩ => rfl
  | _, next :: rest, values, ⟨position + 1, bound⟩ =>
      Ty.childrenAt_childrenOf child next rest
        (fun index => values ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩)
        ⟨position, Nat.lt_of_succ_lt_succ bound⟩

theorem Ty.closePart_openPart (child : Nat → Syntax.Type.Ty) :
    (kids : List Nat) →
      (field : Syntax.Type.Ty) →
      (value : (Types.space (Syntax.Type.Ty.part child kids field)).Carrier) →
      Ty.closePartHom child kids field (Ty.openPartHom child kids field value) = value
  | [], _, _ => rfl
  | head :: rest, _, value => Prod.ext rfl (Ty.childrenOf_childrenAt child head rest value.2)

theorem Ty.openPart_closePart (child : Nat → Syntax.Type.Ty) :
    (kids : List Nat) →
      (field : Syntax.Type.Ty) →
      (opened : (product (Types.space field)
        (pi fun index : Fin kids.length => Types.space (child (kids.get index)))).Carrier) →
      Ty.openPartHom child kids field (Ty.closePartHom child kids field opened) = opened
  | [], _, _ => Prod.ext rfl (funext fun index => index.elim0)
  | head :: rest, _, opened =>
      Prod.ext rfl (funext (Ty.childrenAt_childrenOf child head rest opened.2))

theorem FieldList.openLayer_closeLayer (child : Nat → Syntax.Type.Ty) :
    {ctors : List (List Nat)} →
      (list : Syntax.Type.FieldList ctors) →
      (layer : (sigma (FieldList.layerFamily child list)).Carrier) →
      FieldList.openLayerHom child list (FieldList.closeLayerHom child list layer) = layer
  | _, .nil, ⟨ctor, _⟩ => ctor.elim0
  | kids :: _, .cons field .nil, ⟨⟨0, _⟩, opened⟩ =>
      congrArg (Sigma.mk _) (Ty.openPart_closePart child kids field opened)
  | _, .cons _ .nil, ⟨⟨_ + 1, bound⟩, _⟩ =>
      absurd (Nat.lt_of_succ_lt_succ bound) (Nat.not_lt_zero _)
  | kids :: _ :: _, .cons field (.cons _ _), ⟨⟨0, _⟩, opened⟩ =>
      congrArg (Sigma.mk _) (Ty.openPart_closePart child kids field opened)
  | _ :: _ :: _, .cons field (.cons next rest), ⟨⟨ctor + 1, bound⟩, opened⟩ =>
      congrArg (fun layer => FieldList.shiftHom child field (.cons next rest) layer)
        (FieldList.openLayer_closeLayer child (.cons next rest)
          ⟨⟨ctor, Nat.lt_of_succ_lt_succ bound⟩, opened⟩)

theorem FieldList.closeLayer_openLayer (child : Nat → Syntax.Type.Ty) :
    {ctors : List (List Nat)} →
      (list : Syntax.Type.FieldList ctors) →
      (value : (Types.space (Syntax.Type.Ty.sumOf (list.parts child))).Carrier) →
      FieldList.closeLayerHom child list (FieldList.openLayerHom child list value) = value
  | _, .nil, value => value.1.elim0
  | kids :: _, .cons field .nil, value => Ty.closePart_openPart child kids field value
  | kids :: other :: others, .cons field (.cons next rest), value => by
      revert value
      change ∀ value : (Types.space (Syntax.Type.Ty.part child kids field)).Carrier ⊕
        (Types.space (Syntax.Type.Ty.sumOf ((Syntax.Type.FieldList.cons next rest).parts child))).Carrier, _ = value
      rintro (part | later)
      · exact congrArg Sum.inl (Ty.closePart_openPart child kids field part)
      · have shifted : ∀ layer : (sigma (FieldList.layerFamily (ctors := other :: others) child
              (.cons next rest))).Carrier,
            FieldList.closeLayerHom (ctors := kids :: other :: others) child
                (.cons field (.cons next rest))
                (FieldList.shiftHom child field (.cons next rest) layer) =
              Sum.inr (FieldList.closeLayerHom (ctors := other :: others) child (.cons next rest)
                layer) := by
          rintro ⟨⟨_, _⟩, _⟩
          rfl
        exact (shifted _).trans
          (congrArg Sum.inr (FieldList.closeLayer_openLayer child (.cons next rest) later))

theorem Fields.openLayer_closeLayer (child : Nat → Syntax.Type.Ty) :
    {children : Syntax.Type.Children} →
      (fields : Syntax.Type.Fields children) →
      (sort : Nat) →
      (layer : (treeLayer (Fields.signatureFields fields) (fun sort => Types.space (child sort))
        sort).Carrier) →
      Fields.openLayerHom child fields sort (Fields.closeLayerHom child fields sort layer) = layer
  | _, .nil, _, ⟨ctor, _⟩ => ctor.elim0
  | _, .cons head _, 0, layer => FieldList.openLayer_closeLayer child head layer
  | _, .cons _ tail, sort + 1, layer => Fields.openLayer_closeLayer child tail sort layer

theorem Fields.closeLayer_openLayer (child : Nat → Syntax.Type.Ty) :
    {children : Syntax.Type.Children} →
      (fields : Syntax.Type.Fields children) →
      (sort : Nat) →
      (value : (Types.space (fields.layerOver child sort)).Carrier) →
      Fields.closeLayerHom child fields sort (Fields.openLayerHom child fields sort value) = value
  | _, .nil, _, value => value.1.elim0
  | _, .cons head _, 0, value => FieldList.closeLayer_openLayer child head value
  | _, .cons _ tail, sort + 1, value => Fields.closeLayer_openLayer child tail sort value

/-! ### Laws -/

/-- Unrolling a rolled layer gives the layer back. -/
theorem unroll_roll {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children)
    (sort : Nat) : Hom.comp (Data.unroll fields sort) (Data.roll fields sort) = Hom.identity _ :=
  Hom.ext fun layer => by
    have back := congrArg
      (fun morphism : Hom _ _ =>
        morphism (Fields.openLayerHom (.data children fields) fields sort layer))
      (treeUnroll_treeRoll (Fields.signatureFields fields) sort)
    exact (congrArg (Fields.closeLayerHom (.data children fields) fields sort) back).trans
      (Fields.closeLayer_openLayer _ fields sort layer)

/-- Rolling a tree's root layer gives the tree back. -/
theorem roll_unroll {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children)
    (sort : Nat) : Hom.comp (Data.roll fields sort) (Data.unroll fields sort) = Hom.identity _ :=
  Hom.ext fun tree => by
    have opened := Fields.openLayer_closeLayer (.data children fields) fields sort
      (treeUnroll (Fields.signatureFields fields) sort tree)
    exact (congrArg (treeRoll (Fields.signatureFields fields) sort) opened).trans (congrArg
      (fun morphism : Hom _ _ => morphism tree)
      (treeRoll_treeUnroll (Fields.signatureFields fields) sort))

/-- A sort-indexed morphism with a shared parameter, applied to every child of a
declaration's layer. -/
def layerMap {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children)
    {source target : Nat → Syntax.Type.Ty} {parameter : Space Types.randomSource}
    (morphism : ∀ sort,
      Hom (product (Types.space (source sort)) parameter) (Types.space (target sort)))
    (sort : Nat) :
    Hom (product (Types.space (fields.layerOver source sort)) parameter)
      (Types.space (fields.layerOver target sort)) :=
  Hom.comp (Fields.closeLayerHom target fields sort)
    (Hom.comp (treeLayerMap (Fields.signatureFields fields) morphism sort)
      (productMap (Fields.openLayerHom source fields sort) (Hom.identity parameter)))

/-- The fold is the only family of morphisms that answers a rolled layer as the
algebra does. -/
theorem fold_unique {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children)
    (results : List Syntax.Type.Ty)
    (function : ∀ sort,
      Hom
        (product (Types.space (.data children fields sort))
          (Types.space (Syntax.Type.Ty.algebra fields results)))
        (Types.space (results.getD sort .unit)))
    (equation : ∀ sort,
      Hom.comp (function sort) (productMap (Data.roll fields sort) (Hom.identity _)) =
        Hom.comp (evaluate _ _)
          (pair
            (Hom.comp
              (Fields.algebraAtHom (fun child => results.getD child .unit) fields
                (fun sort => results.getD sort .unit) sort)
              (second _ _))
            (Data.layerMap fields (source := .data children fields)
              (target := fun child => results.getD child .unit) function sort)))
    (sort : Nat) : function sort = Data.fold fields results sort := Hom.ext fun input => by
  obtain ⟨tree, captured⟩ := input
  refine Probability.Tree.fold_unique
    (Field := fun sort ctor => (Fields.signatureFields fields sort ctor).Carrier)
    (fun sort layer => Data.step fields results sort (layer, captured))
    (fun sort tree => function sort (tree, captured)) (fun sort layer => ?_) tree
  have opened := Fields.openLayer_closeLayer (.data children fields) fields sort layer
  have answer := congrArg
    (fun morphism : Hom _ _ =>
      morphism (Fields.closeLayerHom (.data children fields) fields sort layer, captured))
    (equation sort)
  refine Eq.trans ?_ (answer.trans ?_)
  · exact congrArg
      (fun layer => function sort (treeRoll (Fields.signatureFields fields) sort layer, captured))
      opened.symm
  · exact congrArg
      (fun layer =>
        Data.step fields results sort
          (treeLayerMap (Fields.signatureFields fields) function sort (layer, captured), captured))
      opened

/-- Trees are built from layers, so a property of a layer's children passes to
the rolled layer. -/
theorem induction {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children)
    {motive : ∀ sort, (Types.space (.data children fields sort)).Carrier → Prop}
    (step : ∀ sort (layer : (Types.space (Syntax.Type.Ty.layer children fields sort)).Carrier),
      (∀ index,
          motive _ ((Fields.openLayerHom (.data children fields) fields sort layer).2.2 index)) →
        motive sort (Data.roll fields sort layer))
    {sort : Nat} (tree : (Types.space (.data children fields sort)).Carrier) :
    motive sort tree := by
  change Tree (Syntax.Type.Children.signature children) _ sort at tree
  induction tree with
  | @node sort ctor field kids induction =>
      have opened :=
        Fields.openLayer_closeLayer (.data children fields) fields sort ⟨ctor, field, kids⟩
      have rolled :=
        step sort (Fields.closeLayerHom (.data children fields) fields sort ⟨ctor, field, kids⟩)
          (by rw [opened]; exact induction)
      have same : Data.roll fields sort
            (Fields.closeLayerHom (.data children fields) fields sort ⟨ctor, field, kids⟩) =
          Tree.node ctor field kids :=
        congrArg (treeRoll (Fields.signatureFields fields) sort) opened
      exact same ▸ rolled

end

end RePPL.Ch.Meaning.Space.Data
