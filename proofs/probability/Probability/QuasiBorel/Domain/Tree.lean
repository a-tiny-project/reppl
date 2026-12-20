module

public import Probability.QuasiBorel.Domain.Space
public import Probability.QuasiBorel.Tree

/-!
# Tree predomains

Finite trees of each sort over predomain fields compare when they have one
skeleton and their fields compare node by node (`TreeBelow`). A chain keeps the
skeleton of its first stage, and its supremum is that skeleton with the
fieldwise suprema (`tree_sup_node`). The random elements are the quasi-Borel
random trees, over any random source.

Random suprema follow by induction on the first stage's random tree, with the
reparameterization that carries it into the chain quantified in the induction.
At a node, every stage slices at the node's constructor into a random field
and random children (`TreeRandom.slice`), with the first stage as the default.
At a gluing, each piece's chain is glued along the same partition: the chain on
the piece, and the piece's own constant first stage elsewhere. No point of any
field or tree is chosen, so empty fields and empty sorts stay empty.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Predomain

public section

universe u v s c

open Probability.Domain

variable {Ω : Type u} {source : Source Ω} {Sorts : Type s} {signature : Signature.{s, c} Sorts}

/-- Two trees of one skeleton whose fields compare at every node. -/
inductive TreeBelow (Field : ∀ sort, signature.Ctor sort → Predomain.{u, v} source) :
    {sort : Sorts} → Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) sort →
      Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) sort → Prop where
  | node {sort : Sorts} (ctor : signature.Ctor sort) {field field' : (Field sort ctor).space.Carrier}
      {children children' : (index : Fin (signature.arity sort ctor)) →
        Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) (signature.childSort sort ctor index)} :
      (Field sort ctor).order.le field field' → (∀ index, TreeBelow Field (children index) (children' index)) →
      TreeBelow Field (.node ctor field children) (.node ctor field' children')

variable {Field : ∀ sort, signature.Ctor sort → Predomain.{u, v} source}

namespace TreeBelow

theorem refl {sort : Sorts} (tree : Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) sort) :
    TreeBelow Field tree tree := by
  induction tree with
  | node ctor field _ induction => exact .node ctor ((Field _ ctor).order.refl field) induction

theorem trans {sort : Sorts} {first second : Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) sort}
    (below : TreeBelow Field first second) :
    ∀ {third}, TreeBelow Field second third → TreeBelow Field first third := by
  induction below with
  | node ctor fieldBelow _ induction =>
      intro third above
      cases above with
      | node _ fieldAbove childrenAbove =>
          exact .node ctor ((Field _ ctor).order.trans fieldBelow fieldAbove)
            fun index => induction index (childrenAbove index)

theorem antisymm {sort : Sorts} {left right : Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) sort}
    (below : TreeBelow Field left right) : TreeBelow Field right left → left = right := by
  induction below with
  | node ctor fieldBelow _ induction =>
      intro above
      cases above with
      | node _ fieldAbove childrenAbove =>
          rw [(Field _ ctor).order.antisymm fieldBelow fieldAbove,
            funext fun index => induction index (childrenAbove index)]

theorem node_inv {sort : Sorts} {ctor : signature.Ctor sort} {field field' : (Field sort ctor).space.Carrier}
    {children children' : (index : Fin (signature.arity sort ctor)) →
      Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) (signature.childSort sort ctor index)}
    (below : TreeBelow Field (.node ctor field children) (.node ctor field' children')) :
    (Field sort ctor).order.le field field' ∧ ∀ index, TreeBelow Field (children index) (children' index) := by
  cases below with
  | node _ fieldBelow childrenBelow => exact ⟨fieldBelow, childrenBelow⟩

end TreeBelow

/-- The field and children of a node with the given constructor, or the
default at a node with another. -/
@[expose] noncomputable def treeSlice {sort : Sorts} (ctor : signature.Ctor sort)
    (default : (Field sort ctor).space.Carrier × ((index : Fin (signature.arity sort ctor)) →
      Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) (signature.childSort sort ctor index)))
    (tree : Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) sort) :
    (Field sort ctor).space.Carrier × ((index : Fin (signature.arity sort ctor)) →
      Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) (signature.childSort sort ctor index)) :=
  haveI := Classical.typeDecidableEq (signature.Ctor sort)
  Probability.Measure.sigmaSlice ctor default (Tree.unroll tree)

theorem treeSlice_node {sort : Sorts} (ctor : signature.Ctor sort)
    (default : (Field sort ctor).space.Carrier × ((index : Fin (signature.arity sort ctor)) →
      Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) (signature.childSort sort ctor index)))
    (field : (Field sort ctor).space.Carrier)
    (children : (index : Fin (signature.arity sort ctor)) →
      Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) (signature.childSort sort ctor index)) :
    treeSlice ctor default (.node ctor field children) = (field, children) :=
  dite_eq_left rfl

/-- A tree above a node is a node with the same constructor. -/
theorem TreeBelow.eq_node {sort : Sorts} {ctor : signature.Ctor sort} {field : (Field sort ctor).space.Carrier}
    {children : (index : Fin (signature.arity sort ctor)) →
      Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) (signature.childSort sort ctor index)}
    (default : (Field sort ctor).space.Carrier × ((index : Fin (signature.arity sort ctor)) →
      Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) (signature.childSort sort ctor index)))
    {tree : Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) sort}
    (below : TreeBelow Field (.node ctor field children) tree) :
    tree = .node ctor (treeSlice ctor default tree).1 (treeSlice ctor default tree).2 := by
  cases below with
  | node _ _ _ => rw [treeSlice_node]

open Classical in
/-- The supremum of a chain above a first stage: the first stage's skeleton
with the fieldwise suprema of the chain's slices. -/
@[expose] noncomputable def treeSup (Field : ∀ sort, signature.Ctor sort → Predomain.{u, v} source) :
    {sort : Sorts} → Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) sort →
      (Nat → Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) sort) →
      Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) sort
  | _, .node ctor field children, chain =>
      .node ctor
        (if increasing : (Field _ ctor).order.Chain fun stage => (treeSlice ctor (field, children) (chain stage)).1
          then (Field _ ctor).order.sup _ increasing else field)
        fun index => treeSup Field (children index)
          fun stage => (treeSlice ctor (field, children) (chain stage)).2 index

theorem treeSup_node {sort : Sorts} (ctor : signature.Ctor sort) (field : (Field sort ctor).space.Carrier)
    (children : (index : Fin (signature.arity sort ctor)) →
      Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) (signature.childSort sort ctor index))
    (chain : Nat → Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) sort)
    (increasing : (Field sort ctor).order.Chain fun stage => (treeSlice ctor (field, children) (chain stage)).1) :
    treeSup Field (.node ctor field children) chain =
      .node ctor ((Field sort ctor).order.sup _ increasing)
        fun index => treeSup Field (children index)
          fun stage => (treeSlice ctor (field, children) (chain stage)).2 index :=
  congrArg (fun field => Tree.node ctor field _) (dite_eq_left increasing)

/-- A chain above a first stage has `treeSup` as its least upper bound. -/
theorem treeSup_spec {sort : Sorts} (start : Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) sort) :
    ∀ (chain : Nat → Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) sort),
      (∀ stage, TreeBelow Field start (chain stage)) →
      (∀ first second, first ≤ second → TreeBelow Field (chain first) (chain second)) →
      (∀ stage, TreeBelow Field (chain stage) (treeSup Field start chain)) ∧
        ∀ bound, (∀ stage, TreeBelow Field (chain stage) bound) →
          TreeBelow Field (treeSup Field start chain) bound := by
  induction start with
  | node ctor field children induction =>
      intro chain above increasing
      have nodes : ∀ stage, chain stage = .node ctor (treeSlice ctor (field, children) (chain stage)).1
          (treeSlice ctor (field, children) (chain stage)).2 :=
        fun stage => (above stage).eq_node _
      have fieldChain : (Field _ ctor).order.Chain fun stage => (treeSlice ctor (field, children) (chain stage)).1 := by
        intro first second le
        have below := increasing first second le
        rw [nodes first, nodes second] at below
        exact below.node_inv.1
      have childAbove : ∀ index stage,
          TreeBelow Field (children index) ((treeSlice ctor (field, children) (chain stage)).2 index) := by
        intro index stage
        have below := above stage
        rw [nodes stage] at below
        exact below.node_inv.2 index
      have childChain : ∀ index first second, first ≤ second →
          TreeBelow Field ((treeSlice ctor (field, children) (chain first)).2 index)
            ((treeSlice ctor (field, children) (chain second)).2 index) := by
        intro index first second le
        have below := increasing first second le
        rw [nodes first, nodes second] at below
        exact below.node_inv.2 index
      rw [treeSup_node ctor field children chain fieldChain]
      constructor
      · intro stage
        rw [nodes stage]
        exact .node ctor ((Field _ ctor).order.below_sup _ fieldChain stage)
          fun index => (induction index _ (childAbove index) (childChain index)).1 stage
      · intro bound bounded
        have boundNode := ((above 0).trans (bounded 0)).eq_node (field, children)
        rw [boundNode]
        refine .node ctor ((Field _ ctor).order.sup_least _ fieldChain _ fun stage => ?_)
          fun index => (induction index _ (childAbove index) (childChain index)).2 _ fun stage => ?_
        · have below := bounded stage
          rw [nodes stage, boundNode] at below
          exact below.node_inv.1
        · have below := bounded stage
          rw [nodes stage, boundNode] at below
          exact below.node_inv.2 index

/-- Trees of one sort, ordered fieldwise on one skeleton. -/
@[expose] noncomputable def treeOrder (Field : ∀ sort, signature.Ctor sort → Predomain.{u, v} source)
    (sort : Sorts) : CPO (Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) sort) where
  le := TreeBelow Field
  refl := TreeBelow.refl
  trans := fun below above => below.trans above
  antisymm := fun below above => below.antisymm above
  sup := fun chain _ => treeSup Field (chain 0) chain
  below_sup := fun chain increasing =>
    (treeSup_spec (chain 0) chain (fun stage => increasing 0 stage (Nat.zero_le stage)) increasing).1
  sup_least := fun chain increasing =>
    (treeSup_spec (chain 0) chain (fun stage => increasing 0 stage (Nat.zero_le stage)) increasing).2

/-- A chain of nodes with one constructor has the node of the fieldwise
suprema as its supremum. Every chain is of this form, since the order keeps
the constructor. -/
theorem tree_sup_node {sort : Sorts} (ctor : signature.Ctor sort) (field : Nat → (Field sort ctor).space.Carrier)
    (children : Nat → (index : Fin (signature.arity sort ctor)) →
      Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) (signature.childSort sort ctor index))
    (fieldChain : (Field sort ctor).order.Chain field)
    (childChain : ∀ index, (treeOrder Field _).Chain fun stage => children stage index)
    (increasing : (treeOrder Field sort).Chain fun stage => .node ctor (field stage) (children stage)) :
    (treeOrder Field sort).sup (fun stage => .node ctor (field stage) (children stage)) increasing =
      .node ctor ((Field sort ctor).order.sup field fieldChain)
        fun index => (treeOrder Field _).sup (fun stage => children stage index) (childChain index) := by
  have sliceChain : (Field sort ctor).order.Chain fun stage =>
      (treeSlice ctor (field 0, children 0) (Tree.node ctor (field stage) (children stage))).1 := by
    simp only [treeSlice_node]
    exact fieldChain
  show treeSup Field (.node ctor (field 0) (children 0)) (fun stage => .node ctor (field stage) (children stage)) = _
  rw [treeSup_node ctor (field 0) (children 0) _ sliceChain]
  simp only [treeSlice_node]
  rfl

/-- Random suprema with the first stage's random tree reparameterized. -/
private theorem tree_random_sup_from {sort : Sorts}
    {start : Ω → Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) sort}
    (accepted : TreeRandom (fun sort ctor => (Field sort ctor).space) sort start) :
    ∀ {parameter : Ω → Ω}, source.Measurable parameter →
      ∀ (chain : Nat → Ω → Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) sort),
        (∀ seed first second, first ≤ second → TreeBelow Field (chain first seed) (chain second seed)) →
        (∀ stage, TreeRandom (fun sort ctor => (Field sort ctor).space) sort (chain stage)) →
        (∀ seed, chain 0 seed = start (parameter seed)) →
        TreeRandom (fun sort ctor => (Field sort ctor).space) sort
          fun seed => treeSup Field (chain 0 seed) fun stage => chain stage seed := by
  induction accepted with
  | @node sort ctor field children fieldRandom childrenRandom induction =>
      intro parameter measurable chain increasing random started
      letI := Classical.typeDecidableEq (signature.Ctor sort)
      have defaultRandom : (QuasiBorel.Space.product (Field sort ctor).space
          (QuasiBorel.Space.pi fun index => QuasiBorel.Space.tree (fun sort ctor => (Field sort ctor).space)
            (signature.childSort sort ctor index))).Random
          fun seed => (field (parameter seed), fun index => children index (parameter seed)) :=
        ⟨(Field sort ctor).space.reparam measurable fieldRandom,
          fun index => TreeRandom.reparam measurable (childrenRandom index)⟩
      let slice := fun stage seed =>
        treeSlice ctor (field (parameter seed), fun index => children index (parameter seed)) (chain stage seed)
      have sliceRandom : ∀ stage, (QuasiBorel.Space.product (Field sort ctor).space
          (QuasiBorel.Space.pi fun index => QuasiBorel.Space.tree (fun sort ctor => (Field sort ctor).space)
            (signature.childSort sort ctor index))).Random (slice stage) :=
        fun stage => (random stage).slice ctor source.identity defaultRandom
      have nodes : ∀ stage seed, chain stage seed = .node ctor (slice stage seed).1 (slice stage seed).2 := by
        intro stage seed
        have below := increasing seed 0 stage (Nat.zero_le stage)
        rw [started seed] at below
        exact below.eq_node _
      have fieldChain : ∀ seed, (Field sort ctor).order.Chain fun stage => (slice stage seed).1 := by
        intro seed first second le
        have below := increasing seed first second le
        rw [nodes first seed, nodes second seed] at below
        exact below.node_inv.1
      have childChain : ∀ index seed first second, first ≤ second →
          TreeBelow Field ((slice first seed).2 index) ((slice second seed).2 index) := by
        intro index seed first second le
        have below := increasing seed first second le
        rw [nodes first seed, nodes second seed] at below
        exact below.node_inv.2 index
      have childStarted : ∀ index seed, (slice 0 seed).2 index = children index (parameter seed) := by
        intro index seed
        show (treeSlice ctor _ (chain 0 seed)).2 index = _
        rw [started seed, treeSlice_node]
      have glued := TreeRandom.node (fields := fun sort ctor => (Field sort ctor).space) ctor
        ((Field sort ctor).random_sup (fun stage seed => (slice stage seed).1) fieldChain
          fun stage => (sliceRandom stage).1)
        fun index => induction index measurable (fun stage seed => (slice stage seed).2 index) (childChain index)
          (fun stage => (sliceRandom stage).2 index) (childStarted index)
      have equal : (fun seed => treeSup Field (chain 0 seed) fun stage => chain stage seed) =
          fun seed => Tree.node ctor ((Field sort ctor).order.sup (fun stage => (slice stage seed).1) (fieldChain seed))
            fun index => treeSup Field ((slice 0 seed).2 index) fun stage => (slice stage seed).2 index := by
        funext seed
        rw [started seed, treeSup_node ctor _ _ _ (fieldChain seed)]
        exact congrArg (Tree.node ctor _) (funext fun index => by rw [childStarted index seed])
      rw [equal]
      exact glued
  | @reparam sort inner random innerMeasurable _ induction =>
      intro parameter measurable chain increasing randomChain started
      exact induction (source.comp measurable innerMeasurable) chain increasing randomChain started
  | @piecewise sort partition pieces partitionMeasurable piecesRandom induction =>
      intro parameter measurable chain increasing randomChain started
      let piece := fun (block stage : Nat) (seed : Ω) =>
        (if partition (parameter seed) = block then chain stage else fun seed => pieces block (parameter seed)) seed
      have pieceRandom : ∀ block stage,
          TreeRandom (fun sort ctor => (Field sort ctor).space) sort (piece block stage) := by
        intro block stage
        refine TreeRandom.piecewise (partition := fun seed => partition (parameter seed))
          (branches := fun choice => if choice = block then chain stage else fun seed => pieces block (parameter seed))
          (source.partition_reparam partitionMeasurable measurable) fun choice => ?_
        by_cases same : choice = block
        · rw [ite_eq_left same]
          exact randomChain stage
        · rw [ite_eq_right same]
          exact TreeRandom.reparam measurable (piecesRandom block)
      have pieceStarted : ∀ block seed, piece block 0 seed = pieces block (parameter seed) := by
        intro block seed
        show (if partition (parameter seed) = block then chain 0 else fun seed => pieces block (parameter seed))
          seed = _
        by_cases same : partition (parameter seed) = block
        · rw [ite_eq_left same, started seed]
          exact congrArg (fun block => pieces block (parameter seed)) same
        · rw [ite_eq_right same]
      have pieceIncreasing : ∀ block seed first second, first ≤ second →
          TreeBelow Field (piece block first seed) (piece block second seed) := by
        intro block seed first second le
        show TreeBelow Field
          ((if partition (parameter seed) = block then chain first else fun seed => pieces block (parameter seed)) seed)
          ((if partition (parameter seed) = block then chain second else fun seed => pieces block (parameter seed))
            seed)
        by_cases same : partition (parameter seed) = block
        · rw [ite_eq_left same, ite_eq_left same]
          exact increasing seed first second le
        · rw [ite_eq_right same, ite_eq_right same]
          exact TreeBelow.refl _
      have glued : TreeRandom (fun sort ctor => (Field sort ctor).space) sort fun seed =>
          treeSup Field (piece (partition (parameter seed)) 0 seed)
            fun stage => piece (partition (parameter seed)) stage seed :=
        TreeRandom.piecewise (partition := fun seed => partition (parameter seed))
          (branches := fun block seed => treeSup Field (piece block 0 seed) fun stage => piece block stage seed)
          (source.partition_reparam partitionMeasurable measurable)
          fun block => induction block measurable (piece block) (pieceIncreasing block) (pieceRandom block)
            (pieceStarted block)
      have equal : (fun seed =>
          treeSup Field (piece (partition (parameter seed)) 0 seed)
            fun stage => piece (partition (parameter seed)) stage seed) =
          fun seed => treeSup Field (chain 0 seed) fun stage => chain stage seed := by
        funext seed
        simp [piece]
      rwa [equal] at glued

/-- Random elements are closed under suprema of pointwise chains. -/
theorem tree_random_sup {sort : Sorts}
    (chain : Nat → Ω → Tree signature (fun sort ctor => (Field sort ctor).space.Carrier) sort)
    (increasing : ∀ seed, (treeOrder Field sort).Chain fun stage => chain stage seed)
    (random : ∀ stage, TreeRandom (fun sort ctor => (Field sort ctor).space) sort (chain stage)) :
    TreeRandom (fun sort ctor => (Field sort ctor).space) sort
      fun seed => (treeOrder Field sort).sup (fun stage => chain stage seed) (increasing seed) :=
  tree_random_sup_from (random 0) source.identity chain increasing random fun _ => rfl

/-- Finite trees of one sort over predomain fields. Its quasi-Borel space is
the quasi-Borel tree space of the fields' spaces. -/
@[expose] noncomputable def treePredomain (Field : ∀ sort, signature.Ctor sort → Predomain.{u, v} source)
    (sort : Sorts) : Predomain.{u, max s c v} source where
  space := QuasiBorel.Space.tree (fun sort ctor => (Field sort ctor).space) sort
  order := treeOrder Field sort
  random_sup := tree_random_sup

/-- Equality-ordered fields give an equality-ordered tree. -/
theorem treeOrder_eq (equality : ∀ sort ctor, (Field sort ctor).order.le = Eq) (sort : Sorts) :
    (treeOrder Field sort).le = Eq := by
  funext left right
  apply propext
  constructor
  · intro below
    change TreeBelow Field left right at below
    induction below with
    | node ctor fieldBelow _ induction =>
        rw [equality _ ctor] at fieldBelow
        rw [fieldBelow, funext induction]
  · rintro rfl
    exact TreeBelow.refl _

/-- Discrete fields give the discrete predomain on the quasi-Borel trees. -/
theorem treePredomain_discrete (fields : ∀ sort, signature.Ctor sort → QuasiBorel.Space.{u, v} source)
    (sort : Sorts) :
    treePredomain (fun sort ctor => Predomain.discrete (fields sort ctor)) sort =
      Predomain.discrete (QuasiBorel.Space.tree fields sort) :=
  eq_of_order (treeOrder_eq (fun _ _ => rfl) sort)

end

end Probability.QuasiBorel.Domain.Predomain
