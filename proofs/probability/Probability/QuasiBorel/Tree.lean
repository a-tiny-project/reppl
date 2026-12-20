module

public import Probability.Tree
public import Probability.QuasiBorel.Sum
public import Probability.QuasiBorel.Pi
public import Probability.QuasiBorel.CartesianClosed
public import Probability.Measure.Space.Sigma

set_option autoImplicit false

/-!
# Quasi-Borel finite trees

Random trees of each sort are built node by node, from a correlated field and
correlated children at their sorts, and closed under reparameterization and
countable gluing, as random lists are. Roll and unroll are inverse morphisms
against one layer of the signature functor at every sort, and a fold with an
algebra morphism at every sort is a morphism that satisfies the fold equation.
A random tree also yields, at any constructor of its sort, the random field
and children of its nodes with that constructor (`TreeRandom.slice`).
-/

namespace Probability.QuasiBorel

public section

universe u v w s c

variable {Ω : Type u} {source : Source Ω} {Sorts : Type s} {signature : Signature.{s, c} Sorts}

/-- Finite tree random elements of one sort. A node combines a random field
with random children, all correlated through the shared seed. -/
inductive TreeRandom (fields : ∀ sort, signature.Ctor sort → Space.{u, v} source) :
    (sort : Sorts) → (Ω → Tree signature (fun sort ctor => (fields sort ctor).Carrier) sort) → Prop where
  | node {sort : Sorts} (ctor : signature.Ctor sort) {field : Ω → (fields sort ctor).Carrier}
      {children : (index : Fin (signature.arity sort ctor)) →
        Ω → Tree signature (fun sort ctor => (fields sort ctor).Carrier) (signature.childSort sort ctor index)} :
      (fields sort ctor).Random field →
      (∀ index, TreeRandom fields (signature.childSort sort ctor index) (children index)) →
      TreeRandom fields sort (fun seed => .node ctor (field seed) (fun index => children index seed))
  | reparam {sort parameter random} : source.Measurable parameter →
      TreeRandom fields sort random → TreeRandom fields sort (fun seed => random (parameter seed))
  | piecewise {sort} {partition : Ω → Nat}
      {branches : Nat → Ω → Tree signature (fun sort ctor => (fields sort ctor).Carrier) sort} :
      source.Partition partition → (∀ index, TreeRandom fields sort (branches index)) →
      TreeRandom fields sort (fun seed => branches (partition seed) seed)

namespace Space

/-- The trees of one sort over quasi-Borel fields. -/
@[expose] def tree (fields : ∀ sort, signature.Ctor sort → Space.{u, v} source) (sort : Sorts) :
    Space.{u, max s c v} source where
  Carrier := Tree signature (fun sort ctor => (fields sort ctor).Carrier) sort
  Random := TreeRandom fields sort
  constant := by
    intro tree
    induction tree with
    | node ctor field _ induction => exact .node ctor ((fields _ ctor).constant field) induction
  reparam := TreeRandom.reparam
  piecewise := TreeRandom.piecewise

/-- One layer of the signature functor at a sort, over spaces of children at
every sort. -/
@[expose, reducible] def treeLayer (fields : ∀ sort, signature.Ctor sort → Space.{u, v} source)
    (children : Sorts → Space.{u, w} source) (sort : Sorts) : Space source :=
  sigma fun ctor : signature.Ctor sort =>
    product (fields sort ctor)
      (pi fun index : Fin (signature.arity sort ctor) => children (signature.childSort sort ctor index))

@[expose] def treeRoll (fields : ∀ sort, signature.Ctor sort → Space.{u, v} source) (sort : Sorts) :
    Hom (treeLayer fields (tree fields) sort) (tree fields sort) where
  toFun := Tree.roll (Field := fun sort ctor => (fields sort ctor).Carrier)
  map_random := by
    intro random accepted
    induction accepted with
    | mk ctor accepted => exact .node ctor accepted.1 accepted.2
    | reparam measurable _ induction => exact .reparam measurable induction
    | piecewise measurable _ induction => exact .piecewise measurable induction

@[expose] def treeUnroll (fields : ∀ sort, signature.Ctor sort → Space.{u, v} source) (sort : Sorts) :
    Hom (tree fields sort) (treeLayer fields (tree fields) sort) where
  toFun := Tree.unroll (Field := fun sort ctor => (fields sort ctor).Carrier)
  map_random := by
    intro random accepted
    induction accepted with
    | node ctor field children => exact SigmaRandom.mk _ (by exact ⟨field, children⟩)
    | reparam measurable _ induction => exact SigmaRandom.reparam measurable induction
    | piecewise measurable _ induction => exact SigmaRandom.piecewise measurable induction

theorem treeUnroll_treeRoll (fields : ∀ sort, signature.Ctor sort → Space.{u, v} source) (sort : Sorts) :
    Hom.comp (treeUnroll fields sort) (treeRoll fields sort) = Hom.identity _ :=
  Hom.ext fun layer => Tree.unroll_roll (Field := fun sort ctor => (fields sort ctor).Carrier) layer

theorem treeRoll_treeUnroll (fields : ∀ sort, signature.Ctor sort → Space.{u, v} source) (sort : Sorts) :
    Hom.comp (treeRoll fields sort) (treeUnroll fields sort) = Hom.identity _ :=
  Hom.ext fun tree => Tree.roll_unroll (Field := fun sort ctor => (fields sort ctor).Carrier) tree

/-- Apply a sort-indexed morphism with a shared parameter to every child of one
layer. -/
@[expose] def treeLayerMapAt (fields : ∀ sort, signature.Ctor sort → Space.{u, v} source)
    {children images : Sorts → Space source} {parameter : Space source}
    (morphism : ∀ sort, Hom (product (children sort) parameter) (images sort)) {sort : Sorts}
    (layer : Tree.Layer signature (fun sort ctor => (fields sort ctor).Carrier) (fun sort => (children sort).Carrier)
      sort) :
    Hom parameter (treeLayer fields images sort) where
  toFun := fun captured => layer.map fun sort child => morphism sort (child, captured)
  map_random := fun accepted => SigmaRandom.mk layer.1 ⟨(fields sort layer.1).constant layer.2.1,
    fun index => (morphism _).map_random ⟨(children _).constant (layer.2.2 index), accepted⟩⟩

/-- The functor's action on a sort-indexed morphism that shares a parameter
with the layer. -/
@[expose] def treeLayerMap (fields : ∀ sort, signature.Ctor sort → Space.{u, v} source)
    {children images : Sorts → Space source} {parameter : Space source}
    (morphism : ∀ sort, Hom (product (children sort) parameter) (images sort)) (sort : Sorts) :
    Hom (product (treeLayer fields children sort) parameter) (treeLayer fields images sort) :=
  uncurry {
    toFun := treeLayerMapAt fields morphism
    map_random := by
      intro random accepted
      induction accepted with
      | mk ctor accepted =>
          intro randomPair valid
          exact SigmaRandom.mk ctor ⟨(fields sort ctor).reparam valid.1 accepted.1,
            fun index => (morphism _).map_random ⟨(children _).reparam valid.1 (accepted.2 index), valid.2⟩⟩
      | @reparam mapping random measurable _ induction =>
          exact (exponential parameter (treeLayer fields images sort)).reparam
            (random := fun seed => treeLayerMapAt fields morphism (random seed)) measurable induction
      | piecewise measurable _ induction =>
          exact (exponential parameter (treeLayer fields images sort)).piecewise measurable induction }

/-- Fold one tree into a morphism out of the algebra's shared parameter. -/
@[expose] def treeFoldAt (fields : ∀ sort, signature.Ctor sort → Space.{u, v} source)
    {result : Sorts → Space source} {parameter : Space source}
    (algebra : ∀ sort, Hom (product (treeLayer fields result sort) parameter) (result sort)) {sort : Sorts}
    (tree : (tree fields sort).Carrier) : Hom parameter (result sort) where
  toFun := fun captured =>
    Tree.fold (Field := fun sort ctor => (fields sort ctor).Carrier)
      (fun sort layer => algebra sort (layer, captured)) tree
  map_random := by
    induction tree with
    | node ctor field _ induction =>
        intro random accepted
        exact (algebra _).map_random ⟨SigmaRandom.mk _
          (by exact ⟨(fields _ ctor).constant field, fun index => induction index accepted⟩), accepted⟩

/-- Fold a tree of one sort with a sort-indexed algebra that may share
parameters with it. -/
@[expose] def treeFold (fields : ∀ sort, signature.Ctor sort → Space.{u, v} source)
    {result : Sorts → Space source} {parameter : Space source}
    (algebra : ∀ sort, Hom (product (treeLayer fields result sort) parameter) (result sort)) (sort : Sorts) :
    Hom (product (tree fields sort) parameter) (result sort) :=
  uncurry {
    toFun := treeFoldAt fields algebra
    map_random := by
      intro random accepted
      induction accepted with
      | node ctor field _ induction =>
          intro randomPair valid
          exact (algebra _).map_random ⟨SigmaRandom.mk _
            (by exact ⟨(fields _ ctor).reparam valid.1 field, fun index => induction index valid⟩), valid.2⟩
      | @reparam sort mapping random measurable _ induction =>
          exact (exponential parameter (result sort)).reparam
            (random := fun seed => treeFoldAt fields algebra (random seed)) measurable induction
      | @piecewise sort _ _ measurable _ induction =>
          exact (exponential parameter (result sort)).piecewise measurable induction }

@[simp] theorem treeFold_apply (fields : ∀ sort, signature.Ctor sort → Space.{u, v} source)
    {result : Sorts → Space source} {parameter : Space source}
    (algebra : ∀ sort, Hom (product (treeLayer fields result sort) parameter) (result sort)) {sort : Sorts}
    (tree : (tree fields sort).Carrier) (captured : parameter.Carrier) :
    treeFold fields algebra sort (tree, captured) =
      Tree.fold (Field := fun sort ctor => (fields sort ctor).Carrier)
        (fun sort layer => algebra sort (layer, captured)) tree :=
  rfl

/-- Folding a rolled layer applies the algebra to the layer's folded children. -/
theorem treeFold_treeRoll (fields : ∀ sort, signature.Ctor sort → Space.{u, v} source)
    {result : Sorts → Space source} {parameter : Space source}
    (algebra : ∀ sort, Hom (product (treeLayer fields result sort) parameter) (result sort)) (sort : Sorts) :
    Hom.comp (treeFold fields algebra sort) (productMap (treeRoll fields sort) (Hom.identity parameter)) =
      Hom.comp (algebra sort) (pair (treeLayerMap fields (treeFold fields algebra) sort) (second _ _)) :=
  Hom.ext fun input => Tree.fold_roll (Field := fun sort ctor => (fields sort ctor).Carrier)
    (fun sort layer => algebra sort (layer, input.2)) input.1

end Space

/-- A random tree yields, at one constructor of its sort, the random field and
children of its nodes with that constructor, and a random default where the
root has another constructor. Any measurable reparameterization may come first;
the induction needs it, because a reparameterized branch's default is not a
reparameterization of anything. -/
theorem TreeRandom.slice {fields : ∀ sort, signature.Ctor sort → Space.{u, v} source} {sort : Sorts}
    {random : Ω → Tree signature (fun sort ctor => (fields sort ctor).Carrier) sort}
    (accepted : TreeRandom fields sort random) :
    ∀ [DecidableEq (signature.Ctor sort)] (ctor : signature.Ctor sort) {parameter : Ω → Ω},
      source.Measurable parameter →
      ∀ {default : Ω → (fields sort ctor).Carrier × ((index : Fin (signature.arity sort ctor)) →
          Tree signature (fun sort ctor => (fields sort ctor).Carrier) (signature.childSort sort ctor index))},
        (Space.product (fields sort ctor)
          (Space.pi fun index => Space.tree fields (signature.childSort sort ctor index))).Random default →
        (Space.product (fields sort ctor)
          (Space.pi fun index => Space.tree fields (signature.childSort sort ctor index))).Random
            fun seed => Probability.Measure.sigmaSlice ctor (default seed) (Tree.unroll (random (parameter seed))) := by
  induction accepted with
  | @node sort other field children fieldRandom childrenRandom _ =>
      intro _ ctor parameter measurable default defaultRandom
      by_cases same : other = ctor
      · subst same
        have equal : (fun seed => Probability.Measure.sigmaSlice other (default seed)
            (Tree.unroll (Tree.node other (field (parameter seed)) fun index => children index (parameter seed)))) =
            fun seed => (field (parameter seed), fun index => children index (parameter seed)) := by
          funext seed
          simp [Probability.Measure.sigmaSlice, Tree.unroll]
        rw [equal]
        exact ⟨(fields _ other).reparam measurable fieldRandom,
          fun index => TreeRandom.reparam measurable (childrenRandom index)⟩
      · have equal : (fun seed => Probability.Measure.sigmaSlice ctor (default seed)
            (Tree.unroll (Tree.node other (field (parameter seed)) fun index => children index (parameter seed)))) =
            default := by
          funext seed
          simp [Probability.Measure.sigmaSlice, Tree.unroll, same]
        rw [equal]
        exact defaultRandom
  | @reparam sort inner random innerMeasurable _ induction =>
      intro decide ctor parameter measurable default defaultRandom
      exact @induction decide ctor _ (source.comp measurable innerMeasurable) default defaultRandom
  | @piecewise sort partition branches partitionMeasurable _ induction =>
      intro decide ctor parameter measurable default defaultRandom
      exact (Space.product (fields sort ctor)
        (Space.pi fun index => Space.tree fields (signature.childSort sort ctor index))).piecewise
          (partition := fun seed => partition (parameter seed))
          (branches := fun block seed =>
            Probability.Measure.sigmaSlice ctor (default seed) (Tree.unroll (branches block (parameter seed))))
          (source.partition_reparam partitionMeasurable measurable)
          fun block => @induction block decide ctor _ measurable default defaultRandom

end

end Probability.QuasiBorel
