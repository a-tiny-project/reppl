module

public import Probability.QuasiBorel.Tree
public import Probability.Tree.Map

set_option autoImplicit false

/-!
# Quasi-Borel maps of a tree's fields

A morphism at every field space, sharing a parameter with the tree, acts on
random trees node by node, so the field map of their underlying functions is a
morphism out of the tree and the parameter (`treeMapAt`), the strength of the
tree functor. At the terminal parameter it is a morphism between tree spaces
(`treeMap`). That map preserves identities and composition, and an inverse
pair of field morphisms gives an inverse pair of tree morphisms.
-/

namespace Probability.QuasiBorel

public section

universe u v w x s c

variable {Ω : Type u} {source : Source Ω} {Sorts : Type s} {signature : Signature.{s, c} Sorts}

namespace Space

/-- Apply a morphism that shares a parameter with one tree to every field of
it. -/
@[expose] def treeMapOf {fields : ∀ sort, signature.Ctor sort → Space.{u, v} source}
    {images : ∀ sort, signature.Ctor sort → Space.{u, w} source} {parameter : Space source}
    (morphism : ∀ sort ctor, Hom (product (fields sort ctor) parameter) (images sort ctor))
    {sort : Sorts} (value : (tree fields sort).Carrier) : Hom parameter (tree images sort) where
  toFun := fun captured =>
    Tree.mapFields (fun sort ctor field => morphism sort ctor (field, captured)) value
  map_random := by
    induction value with
    | node ctor field _ induction =>
        intro random accepted
        exact .node ctor ((morphism _ ctor).map_random ⟨(fields _ ctor).constant field, accepted⟩)
          fun index => induction index accepted

/-- The tree morphism that applies a morphism sharing a parameter with the tree
to every field. -/
@[expose] def treeMapAt {fields : ∀ sort, signature.Ctor sort → Space.{u, v} source}
    {images : ∀ sort, signature.Ctor sort → Space.{u, w} source} {parameter : Space source}
    (morphism : ∀ sort ctor, Hom (product (fields sort ctor) parameter) (images sort ctor))
    (sort : Sorts) : Hom (product (tree fields sort) parameter) (tree images sort) :=
  uncurry {
    toFun := treeMapOf morphism
    map_random := by
      intro random accepted
      induction accepted with
      | node ctor field _ induction =>
          intro randomPair valid
          exact .node ctor
            ((morphism _ ctor).map_random ⟨(fields _ ctor).reparam valid.1 field, valid.2⟩)
            fun index => induction index valid
      | @reparam sort mapping random measurable _ induction =>
          exact (exponential parameter (tree images sort)).reparam
            (random := fun seed => treeMapOf morphism (random seed)) measurable induction
      | @piecewise sort _ _ measurable _ induction =>
          exact (exponential parameter (tree images sort)).piecewise measurable induction }

@[simp] theorem treeMapAt_apply {fields : ∀ sort, signature.Ctor sort → Space.{u, v} source}
    {images : ∀ sort, signature.Ctor sort → Space.{u, w} source} {parameter : Space source}
    (morphism : ∀ sort ctor, Hom (product (fields sort ctor) parameter) (images sort ctor))
    {sort : Sorts} (value : (tree fields sort).Carrier) (captured : parameter.Carrier) :
    treeMapAt morphism sort (value, captured) =
      Tree.mapFields (fun sort ctor field => morphism sort ctor (field, captured)) value :=
  rfl

/-- The tree morphism that applies a morphism to every field: the strength at
the terminal parameter. -/
@[expose] def treeMap {fields : ∀ sort, signature.Ctor sort → Space.{u, v} source}
    {images : ∀ sort, signature.Ctor sort → Space.{u, w} source}
    (morphism : ∀ sort ctor, Hom (fields sort ctor) (images sort ctor)) (sort : Sorts) :
    Hom (tree fields sort) (tree images sort) :=
  Hom.comp
    (treeMapAt (fun sort ctor => Hom.comp (morphism sort ctor) (first _ (terminal source))) sort)
    (pair (Hom.identity _) (terminate _))

@[simp] theorem treeMap_apply {fields : ∀ sort, signature.Ctor sort → Space.{u, v} source}
    {images : ∀ sort, signature.Ctor sort → Space.{u, w} source}
    (morphism : ∀ sort ctor, Hom (fields sort ctor) (images sort ctor)) {sort : Sorts}
    (value : (tree fields sort).Carrier) :
    treeMap morphism sort value = Tree.mapFields (fun sort ctor => (morphism sort ctor).toFun) value :=
  rfl

theorem treeMap_identity (fields : ∀ sort, signature.Ctor sort → Space.{u, v} source) (sort : Sorts) :
    treeMap (fun sort ctor => Hom.identity (fields sort ctor)) sort = Hom.identity _ :=
  Hom.ext fun tree => Tree.mapFields_identity tree

theorem treeMap_comp {fields : ∀ sort, signature.Ctor sort → Space.{u, v} source}
    {images : ∀ sort, signature.Ctor sort → Space.{u, w} source}
    {finals : ∀ sort, signature.Ctor sort → Space.{u, x} source}
    (first : ∀ sort ctor, Hom (fields sort ctor) (images sort ctor))
    (second : ∀ sort ctor, Hom (images sort ctor) (finals sort ctor)) (sort : Sorts) :
    Hom.comp (treeMap second sort) (treeMap first sort) =
      treeMap (fun sort ctor => Hom.comp (second sort ctor) (first sort ctor)) sort :=
  Hom.ext fun tree => Tree.mapFields_mapFields _ _ tree

/-- Field morphisms inverse at every position give inverse tree morphisms. -/
theorem treeMap_inverse {fields : ∀ sort, signature.Ctor sort → Space.{u, v} source}
    {images : ∀ sort, signature.Ctor sort → Space.{u, w} source}
    {forward : ∀ sort ctor, Hom (fields sort ctor) (images sort ctor)}
    {inverse : ∀ sort ctor, Hom (images sort ctor) (fields sort ctor)}
    (inverted : ∀ sort ctor, Hom.comp (inverse sort ctor) (forward sort ctor) = Hom.identity _)
    (sort : Sorts) : Hom.comp (treeMap inverse sort) (treeMap forward sort) = Hom.identity _ :=
  Hom.ext fun tree => Tree.mapFields_inverse (forward := fun sort ctor => (forward sort ctor).toFun)
    (inverse := fun sort ctor => (inverse sort ctor).toFun)
    (fun sort ctor field => congrArg (fun morphism => Hom.toFun morphism field) (inverted sort ctor)) tree

end Space

end

end Probability.QuasiBorel
