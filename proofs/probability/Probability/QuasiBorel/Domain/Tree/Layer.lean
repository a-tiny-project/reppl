module

public import Probability.QuasiBorel.Domain.Sum
public import Probability.QuasiBorel.Domain.Tree

/-!
# Tree layers, roll, unroll and fold

One layer of the signature functor at a sort is the same-tag coproduct, over the
sort's constructors, of the field and the children (`treeLayer`). Roll copairs
the node maps, and unroll is its inverse; unroll preserves suprema because roll
does. The functor's action on a morphism that shares a parameter is a copairing
in the parameter's context. The fold of a tree with a continuous algebra is
continuous jointly in the tree and the parameter: a chain keeps its first
stage's skeleton, so induction on that stage reduces each supremum to the
algebra's continuity at one constructor. It is the only morphism that satisfies
the fold equation. No countability and no point of any field is assumed.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Predomain

public section

universe u v w x y s c

open Probability.Domain

variable {Ω : Type u} {source : Source Ω} {Sorts : Type s} {signature : Signature.{s, c} Sorts}
  {Field : ∀ sort, signature.Ctor sort → Predomain.{u, v} source}

/-- One layer of the signature functor at a sort: the same-tag coproduct over
the sort's constructors of the field and the children. -/
@[expose, reducible] def treeLayer (Field : ∀ sort, signature.Ctor sort → Predomain.{u, v} source)
    (children : Sorts → Predomain.{u, w} source) (sort : Sorts) : Predomain.{u, max c v w} source :=
  sigma fun ctor : signature.Ctor sort =>
    product (Field sort ctor)
      (pi fun index : Fin (signature.arity sort ctor) => children (signature.childSort sort ctor index))

/-- The layer's space is the quasi-Borel layer. -/
theorem treeLayer_space (Field : ∀ sort, signature.Ctor sort → Predomain.{u, v} source)
    (children : Sorts → Predomain.{u, w} source) (sort : Sorts) :
    (treeLayer Field children sort).space =
      QuasiBorel.Space.treeLayer (fun sort ctor => (Field sort ctor).space)
        (fun sort => (children sort).space) sort :=
  rfl

/-- The layer's order is the same-tag order of the field and children orders. -/
theorem treeLayer_order (Field : ∀ sort, signature.Ctor sort → Predomain.{u, v} source)
    (children : Sorts → Predomain.{u, w} source) (sort : Sorts) :
    (treeLayer Field children sort).order =
      CPO.sigma fun ctor : signature.Ctor sort =>
        (Field sort ctor).order.product
          (CPO.pi fun index : Fin (signature.arity sort ctor) =>
            (children (signature.childSort sort ctor index)).order) :=
  rfl

variable (Field) in
/-- One node, from a constructor's field and children. -/
@[expose] noncomputable def treeNode {sort : Sorts} (ctor : signature.Ctor sort) :
    Hom (product (Field sort ctor)
        (pi fun index : Fin (signature.arity sort ctor) => treePredomain Field (signature.childSort sort ctor index)))
      (treePredomain Field sort) :=
  ⟨{ toFun := fun input => Tree.node ctor input.1 input.2,
     map_random := fun accepted => TreeRandom.node ctor accepted.1 accepted.2 },
    { monotone := fun below => TreeBelow.node ctor below.1 below.2
      preserves := fun chain increasing =>
        (tree_sup_node ctor (fun stage => (chain stage).1) (fun stage => (chain stage).2)
          (fun first second le => (increasing first second le).1)
          (fun index first second le => (increasing first second le).2 index) _).symm }⟩

theorem treeNode_apply {sort : Sorts} (ctor : signature.Ctor sort)
    (input : (Field sort ctor).space.Carrier × ((index : Fin (signature.arity sort ctor)) →
      Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) (signature.childSort sort ctor index))) :
    treeNode Field ctor input = Tree.node ctor input.1 input.2 :=
  rfl

variable (Field) in
/-- Roll copairs the node maps over the sort's constructors. -/
@[expose] noncomputable def treeRoll (sort : Sorts) :
    Hom (treeLayer Field (treePredomain Field) sort) (treePredomain Field sort) :=
  sigmaCopair fun ctor => treeNode Field ctor

theorem treeRoll_val (sort : Sorts) :
    (treeRoll Field sort).val = QuasiBorel.Space.treeRoll (fun sort ctor => (Field sort ctor).space) sort :=
  QuasiBorel.Hom.ext fun _ => rfl

/-- Unrolling keeps the order: a tree above a node is a node with the same
constructor and larger field and children. -/
theorem treeUnroll_monotone {sort : Sorts}
    {left right : Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) sort}
    (below : TreeBelow Field left right) :
    (treeLayer Field (treePredomain Field) sort).order.le (Tree.unroll left) (Tree.unroll right) := by
  cases below with
  | node _ fieldBelow childrenBelow => exact ⟨rfl, fieldBelow, childrenBelow⟩

variable (Field) in
/-- Unroll. It preserves suprema because roll does and the two are inverse. -/
@[expose] noncomputable def treeUnroll (sort : Sorts) :
    Hom (treePredomain Field sort) (treeLayer Field (treePredomain Field) sort) :=
  ⟨QuasiBorel.Space.treeUnroll (fun sort ctor => (Field sort ctor).space) sort,
    { monotone := treeUnroll_monotone
      preserves := by
        intro chain increasing
        have unrolled : (treeLayer Field (treePredomain Field) sort).order.Chain
            fun stage => Tree.unroll (chain stage) :=
          fun first second le => treeUnroll_monotone (increasing first second le)
        have rolled := (treeRoll Field sort).property.preserves _ unrolled
        have equal : (treePredomain Field sort).order.sup chain increasing =
            (treePredomain Field sort).order.sup (fun stage => treeRoll Field sort (Tree.unroll (chain stage)))
              fun first second le => (treeRoll Field sort).property.monotone (unrolled first second le) := by
          congr 1
          exact funext fun stage => (Tree.roll_unroll (chain stage)).symm
        show Tree.unroll ((treePredomain Field sort).order.sup chain increasing) = _
        rw [equal, ← rolled]
        rfl }⟩

theorem treeUnroll_apply {sort : Sorts}
    (tree : Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) sort) :
    treeUnroll Field sort tree = Tree.unroll tree :=
  rfl

theorem treeUnroll_val (sort : Sorts) :
    (treeUnroll Field sort).val = QuasiBorel.Space.treeUnroll (fun sort ctor => (Field sort ctor).space) sort :=
  rfl

theorem treeUnroll_treeRoll (sort : Sorts) :
    Hom.comp (treeUnroll Field sort) (treeRoll Field sort) = Hom.identity _ :=
  Hom.ext fun _ => rfl

theorem treeRoll_treeUnroll (sort : Sorts) :
    Hom.comp (treeRoll Field sort) (treeUnroll Field sort) = Hom.identity _ :=
  Hom.ext fun tree => Tree.roll_unroll tree

section LayerMap

variable {children : Sorts → Predomain.{u, w} source} {images : Sorts → Predomain.{u, y} source}
  {parameter : Predomain.{u, x} source}

variable (Field) in
/-- The functor's action on a sort-indexed morphism that shares a parameter
with the layer: at each constructor keep the field and map every child with the
parameter, copaired in the parameter's context. -/
@[expose] def treeLayerMap (morphism : ∀ sort, Hom (product (children sort) parameter) (images sort))
    (sort : Sorts) :
    Hom (product (treeLayer Field children sort) parameter) (treeLayer Field images sort) :=
  Hom.comp
    (sigmaCopairWith fun ctor => Hom.comp (sigmaMk _ ctor)
      (pair (Hom.comp (first _ _) (second _ _))
        (tuple fun index => Hom.comp (morphism _)
          (pair (Hom.comp (project _ index) (Hom.comp (second _ _) (second _ _))) (first _ _)))))
    (pair (second _ _) (first _ _))

theorem treeLayerMap_apply (morphism : ∀ sort, Hom (product (children sort) parameter) (images sort))
    (sort : Sorts)
    (layer : Tree.Layer signature (fun sort ctor => (Field sort ctor).space.Carrier)
      (fun sort => (children sort).space.Carrier) sort) (captured : parameter.space.Carrier) :
    treeLayerMap Field morphism sort (layer, captured) =
      Tree.Layer.map (fun sort child => morphism sort (child, captured)) layer :=
  rfl

theorem treeLayerMap_val (morphism : ∀ sort, Hom (product (children sort) parameter) (images sort))
    (sort : Sorts) :
    (treeLayerMap Field morphism sort).val =
      QuasiBorel.Space.treeLayerMap (fun sort ctor => (Field sort ctor).space)
        (fun sort => (morphism sort).val) sort :=
  QuasiBorel.Hom.ext fun _ => rfl

end LayerMap

section Fold

variable {result : Sorts → Predomain.{u, y} source} {parameter : Predomain.{u, x} source}

/-- The fold is monotone in the tree and the parameter. -/
theorem treeFold_monotone
    (algebra : ∀ sort, Hom (product (treeLayer Field result sort) parameter) (result sort))
    {captured captured' : parameter.space.Carrier} (capturedBelow : parameter.order.le captured captured')
    {sort : Sorts} {left right : Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) sort}
    (below : TreeBelow Field left right) :
    (result sort).order.le
      (Tree.fold (Field := fun sort ctor => (Field sort ctor).space.Carrier)
        (fun sort layer => algebra sort (layer, captured)) left)
      (Tree.fold (Field := fun sort ctor => (Field sort ctor).space.Carrier)
        (fun sort layer => algebra sort (layer, captured')) right) := by
  induction below with
  | node ctor fieldBelow _ induction =>
      exact (algebra _).property.monotone ⟨⟨rfl, fieldBelow, induction⟩, capturedBelow⟩

/-- The fold of a supremum of nodes with one constructor, given that the
children's folds preserve suprema. -/
theorem treeFold_sup_node
    (algebra : ∀ sort, Hom (product (treeLayer Field result sort) parameter) (result sort))
    {sort : Sorts} (ctor : signature.Ctor sort) (field : Nat → (Field sort ctor).space.Carrier)
    (children : Nat → (index : Fin (signature.arity sort ctor)) →
      Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) (signature.childSort sort ctor index))
    (fieldChain : (Field sort ctor).order.Chain field)
    (childChain : ∀ index, (treeOrder Field _).Chain fun stage => children stage index)
    (increasing : (treeOrder Field sort).Chain fun stage => .node ctor (field stage) (children stage))
    (captured : Nat → parameter.space.Carrier) (capturedChain : parameter.order.Chain captured)
    (childFolds : ∀ index (folded : (result _).order.Chain fun stage =>
        Tree.fold (Field := fun sort ctor => (Field sort ctor).space.Carrier)
          (fun sort layer => algebra sort (layer, captured stage)) (children stage index)),
      Tree.fold (Field := fun sort ctor => (Field sort ctor).space.Carrier)
          (fun sort layer => algebra sort (layer, parameter.order.sup captured capturedChain))
          ((treeOrder Field _).sup (fun stage => children stage index) (childChain index)) =
        (result _).order.sup _ folded)
    (folded : (result sort).order.Chain fun stage =>
      Tree.fold (Field := fun sort ctor => (Field sort ctor).space.Carrier)
        (fun sort layer => algebra sort (layer, captured stage)) (.node ctor (field stage) (children stage))) :
    Tree.fold (Field := fun sort ctor => (Field sort ctor).space.Carrier)
        (fun sort layer => algebra sort (layer, parameter.order.sup captured capturedChain))
        ((treeOrder Field sort).sup (fun stage => .node ctor (field stage) (children stage)) increasing) =
      (result sort).order.sup _ folded := by
  have childFolded : ∀ index, (result _).order.Chain fun stage =>
      Tree.fold (Field := fun sort ctor => (Field sort ctor).space.Carrier)
        (fun sort layer => algebra sort (layer, captured stage)) (children stage index) :=
    fun index first second le => treeFold_monotone algebra (capturedChain first second le)
      (childChain index first second le)
  have layers : (product (treeLayer Field result sort) parameter).order.Chain fun stage =>
      ((⟨ctor, field stage, fun index => Tree.fold (Field := fun sort ctor => (Field sort ctor).space.Carrier)
          (fun sort layer => algebra sort (layer, captured stage)) (children stage index)⟩ :
        (treeLayer Field result sort).space.Carrier), captured stage) :=
    fun first second le => ⟨⟨rfl, fieldChain first second le, fun index => childFolded index first second le⟩,
      capturedChain first second le⟩
  rw [tree_sup_node ctor field children fieldChain childChain increasing]
  show algebra sort (⟨ctor, (Field sort ctor).order.sup field fieldChain, fun index =>
      Tree.fold (Field := fun sort ctor => (Field sort ctor).space.Carrier)
        (fun sort layer => algebra sort (layer, parameter.order.sup captured capturedChain))
        ((treeOrder Field _).sup (fun stage => children stage index) (childChain index))⟩,
      parameter.order.sup captured capturedChain) = _
  simp only [childFolds _ (childFolded _)]
  refine Eq.trans ?_ ((algebra sort).property.preserves _ layers)
  exact congrArg (fun layer => algebra sort (layer, parameter.order.sup captured capturedChain))
    (CPO.sigma_sup_mk (fun ctor => (product (Field sort ctor)
        (pi fun index : Fin (signature.arity sort ctor) => result (signature.childSort sort ctor index))).order) ctor
      (fun stage => (field stage, fun index => Tree.fold (Field := fun sort ctor => (Field sort ctor).space.Carrier)
        (fun sort layer => algebra sort (layer, captured stage)) (children stage index)))
      (fun first second le => ⟨fieldChain first second le, fun index => childFolded index first second le⟩)
      fun first second le => (layers first second le).1).symm

/-- The fold preserves suprema of chains above a first stage, by induction on
the first stage. -/
theorem treeFold_sup
    (algebra : ∀ sort, Hom (product (treeLayer Field result sort) parameter) (result sort))
    {sort : Sorts} (start : Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) sort) :
    ∀ (chain : Nat → Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) sort)
      (increasing : (treeOrder Field sort).Chain chain), chain 0 = start →
    ∀ (captured : Nat → parameter.space.Carrier) (capturedChain : parameter.order.Chain captured)
      (folded : (result sort).order.Chain fun stage =>
        Tree.fold (Field := fun sort ctor => (Field sort ctor).space.Carrier)
          (fun sort layer => algebra sort (layer, captured stage)) (chain stage)),
      Tree.fold (Field := fun sort ctor => (Field sort ctor).space.Carrier)
          (fun sort layer => algebra sort (layer, parameter.order.sup captured capturedChain))
          ((treeOrder Field sort).sup chain increasing) =
        (result sort).order.sup _ folded := by
  induction start with
  | @node sort ctor field children induction =>
      intro chain increasing started captured capturedChain folded
      let slice := fun stage => treeSlice ctor (field, children) (chain stage)
      have nodes : chain = fun stage => .node ctor (slice stage).1 (slice stage).2 :=
        funext fun stage => (started ▸ increasing 0 stage (Nat.zero_le stage)).eq_node _
      have along : ∀ (other : Nat → Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) sort)
          (same : chain = other) (increasing' : (treeOrder Field sort).Chain other)
          (folded' : (result sort).order.Chain fun stage =>
            Tree.fold (Field := fun sort ctor => (Field sort ctor).space.Carrier)
              (fun sort layer => algebra sort (layer, captured stage)) (other stage)),
          Tree.fold (Field := fun sort ctor => (Field sort ctor).space.Carrier)
              (fun sort layer => algebra sort (layer, parameter.order.sup captured capturedChain))
              ((treeOrder Field sort).sup other increasing') = (result sort).order.sup _ folded' →
          Tree.fold (Field := fun sort ctor => (Field sort ctor).space.Carrier)
              (fun sort layer => algebra sort (layer, parameter.order.sup captured capturedChain))
              ((treeOrder Field sort).sup chain increasing) = (result sort).order.sup _ folded := by
        intro other same _ _ equal
        subst same
        exact equal
      have nodeChain : (treeOrder Field sort).Chain fun stage => .node ctor (slice stage).1 (slice stage).2 :=
        nodes ▸ increasing
      have below : ∀ first second, first ≤ second →
          TreeBelow Field (Tree.node ctor (slice first).1 (slice first).2)
            (Tree.node ctor (slice second).1 (slice second).2) :=
        fun first second le => nodeChain first second le
      refine along _ nodes nodeChain (fun first second le =>
        treeFold_monotone algebra (capturedChain first second le) (nodeChain first second le)) ?_
      refine treeFold_sup_node algebra ctor (fun stage => (slice stage).1) (fun stage => (slice stage).2)
        (fun first second le => (below first second le).node_inv.1)
        (fun index first second le => (below first second le).node_inv.2 index) nodeChain captured capturedChain
        (fun index childFolded => induction index _ _ ?_ captured capturedChain childFolded) _
      show (treeSlice ctor (field, children) (chain 0)).2 index = children index
      rw [started, treeSlice_node]

variable (Field) in
/-- The fold of a tree of one sort with a sort-indexed algebra that shares a
parameter with it. It is continuous jointly in the tree and the parameter. -/
@[expose] noncomputable def treeFold
    (algebra : ∀ sort, Hom (product (treeLayer Field result sort) parameter) (result sort)) (sort : Sorts) :
    Hom (product (treePredomain Field sort) parameter) (result sort) :=
  ⟨QuasiBorel.Space.treeFold (fun sort ctor => (Field sort ctor).space)
      (result := fun sort => (result sort).space) (parameter := parameter.space)
      (fun sort => (algebra sort).val) sort,
    { monotone := fun below => treeFold_monotone algebra below.2 below.1
      preserves := fun chain increasing =>
        treeFold_sup algebra (chain 0).1 (fun stage => (chain stage).1)
          (fun first second le => (increasing first second le).1) rfl (fun stage => (chain stage).2)
          (fun first second le => (increasing first second le).2) _ }⟩

@[simp] theorem treeFold_apply
    (algebra : ∀ sort, Hom (product (treeLayer Field result sort) parameter) (result sort)) {sort : Sorts}
    (tree : Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) sort)
    (captured : parameter.space.Carrier) :
    treeFold Field algebra sort (tree, captured) =
      Tree.fold (Field := fun sort ctor => (Field sort ctor).space.Carrier)
        (fun sort layer => algebra sort (layer, captured)) tree :=
  rfl

theorem treeFold_val
    (algebra : ∀ sort, Hom (product (treeLayer Field result sort) parameter) (result sort)) (sort : Sorts) :
    (treeFold Field algebra sort).val =
      QuasiBorel.Space.treeFold (fun sort ctor => (Field sort ctor).space)
        (result := fun sort => (result sort).space) (parameter := parameter.space)
        (fun sort => (algebra sort).val) sort :=
  rfl

/-- Folding a rolled layer applies the algebra to the layer's folded children. -/
theorem treeFold_treeRoll
    (algebra : ∀ sort, Hom (product (treeLayer Field result sort) parameter) (result sort)) (sort : Sorts) :
    Hom.comp (treeFold Field algebra sort) (pair (Hom.comp (treeRoll Field sort) (first _ _)) (second _ _)) =
      Hom.comp (algebra sort) (pair (treeLayerMap Field (treeFold Field algebra) sort) (second _ _)) :=
  Hom.ext fun input => Tree.fold_roll (Field := fun sort ctor => (Field sort ctor).space.Carrier)
    (fun sort layer => algebra sort (layer, input.2)) input.1

/-- The fold is the only sort-indexed morphism that satisfies the fold
equation. -/
theorem treeFold_unique
    (algebra : ∀ sort, Hom (product (treeLayer Field result sort) parameter) (result sort))
    (function : ∀ sort, Hom (product (treePredomain Field sort) parameter) (result sort))
    (equation : ∀ sort,
      Hom.comp (function sort) (pair (Hom.comp (treeRoll Field sort) (first _ _)) (second _ _)) =
        Hom.comp (algebra sort) (pair (treeLayerMap Field function sort) (second _ _)))
    (sort : Sorts) : function sort = treeFold Field algebra sort :=
  Hom.ext fun input => Tree.fold_unique (Field := fun sort ctor => (Field sort ctor).space.Carrier)
    (fun sort layer => algebra sort (layer, input.2)) (fun sort tree => function sort (tree, input.2))
    (fun sort layer => congrArg
      (fun morphism : Hom (product (treeLayer Field (treePredomain Field) sort) parameter) (result sort) =>
        morphism (layer, input.2)) (equation sort)) input.1

end Fold

end

end Probability.QuasiBorel.Domain.Predomain
