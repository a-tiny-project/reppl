module

public import Probability.Countable.Bijection

set_option autoImplicit false

/-!
# Finite trees over a many-sorted signature

A signature gives, for each sort, the constructors that build trees of that
sort. Each constructor takes finitely many children, and the sort of each child
is fixed by the parent's sort and constructor. A tree node of a sort carries a
constructor of that sort, a field from that constructor's field type, and its
children. One layer of the signature functor at a sort is
`Σ ctor : Ctor sort, Field sort ctor × (∀ index, X (childSort sort ctor index))`.
Trees are its initial algebra: `roll` and `unroll` are inverse, and `fold` is
the unique map into any sort-indexed algebra.

A tree is determined by what it shows at each path of child indices. The
measurable and quasi-Borel spaces of trees are built from these observations.
Sorts and constructors may form any types. Where a theorem needs countably many
shapes, it takes an injective code of each sort's constructors, a
`Signature.FibreCode`, and never a code of the sorts.
-/

namespace Probability

public section

universe s c v w x

namespace Fin

@[expose] def cons {extent : Nat} {values : _root_.Fin (extent + 1) → Type w}
    (head : values 0) (tail : (coordinate : _root_.Fin extent) → values coordinate.succ) :
    (coordinate : _root_.Fin (extent + 1)) → values coordinate
  | ⟨0, _⟩ => head
  | ⟨coordinate + 1, bounded⟩ => tail ⟨coordinate, Nat.lt_of_succ_lt_succ bounded⟩

@[simp] theorem cons_zero {extent : Nat} {values : _root_.Fin (extent + 1) → Type w}
    (head : values 0) (tail : (coordinate : _root_.Fin extent) → values coordinate.succ) :
    cons head tail 0 = head := rfl

@[simp] theorem cons_succ {extent : Nat} {values : _root_.Fin (extent + 1) → Type w}
    (head : values 0) (tail : (coordinate : _root_.Fin extent) → values coordinate.succ)
    (coordinate : _root_.Fin extent) : cons head tail coordinate.succ = tail coordinate := rfl

theorem cons_eq_cases {extent : Nat} {values : _root_.Fin (extent + 1) → Type w}
    (head : values 0) (tail : (coordinate : _root_.Fin extent) → values coordinate.succ) :
    cons head tail = _root_.Fin.cases head tail := by
  funext coordinate
  cases coordinate using _root_.Fin.cases <;> rfl

end Fin

/-- Constructors indexed by their result sort. Each constructor of a sort takes
finitely many children, and each child position has a sort. Trees over a
signature live in `max s c v` for fields in `Type v`: a node's sort is one of
its constructor's arguments. -/
structure Signature (Sorts : Type s) where
  Ctor : Sorts → Type c
  arity : (sort : Sorts) → Ctor sort → Nat
  childSort : (sort : Sorts) → (ctor : Ctor sort) → Fin (arity sort ctor) → Sorts

namespace Signature

variable {Sorts : Type s}

/-- An injective natural code for the constructors of every sort. It codes each
fibre separately and says nothing about the sorts, which may be uncountable. -/
structure FibreCode (signature : Signature.{s, c} Sorts) where
  code : (sort : Sorts) → signature.Ctor sort → Nat
  code_injective : ∀ sort, Function.Injective (code sort)

/-- One sort and one constructor for each arity: the branching of a tree with
its sorts and constructors forgotten. -/
@[expose, reducible] def branching : Signature.{0, 0} Unit where
  Ctor := fun _ => Nat
  arity := fun _ count => count
  childSort := fun _ _ _ => ()

/-- A walk from a root sort down to a sort: constructors and child positions. -/
inductive Spine (signature : Signature.{s, c} Sorts) (root : Sorts) : Sorts → Type (max s c) where
  | root : Spine signature root root
  | child {sort : Sorts} (spine : Spine signature root sort) (ctor : signature.Ctor sort)
      (index : Fin (signature.arity sort ctor)) : Spine signature root (signature.childSort sort ctor index)

namespace Spine

variable {signature : Signature.{s, c} Sorts} {root : Sorts}

/-- A natural code of a walk, from codes of the constructors it passes. -/
@[expose] def code (coding : signature.FibreCode) : {sort : Sorts} → Spine signature root sort → Nat
  | _, .root => 0
  | _, .child spine ctor index =>
      Countable.Pair.encode (spine.code coding, Countable.Pair.encode (coding.code _ ctor, index.val)) + 1

/-- A walk's code determines the walk, and with it the sort it reaches. -/
theorem code_injective (coding : signature.FibreCode) {sort other : Sorts} (spine : Spine signature root sort)
    (spine' : Spine signature root other) (same : spine.code coding = spine'.code coding) :
    sort = other ∧ HEq spine spine' := by
  induction spine generalizing other with
  | root =>
      cases spine' with
      | root => exact ⟨rfl, HEq.rfl⟩
      | child => exact absurd same (Nat.succ_ne_zero _).symm
  | child spine ctor index induction =>
      cases spine' with
      | root => exact absurd same (Nat.succ_ne_zero _)
      | child spine' ctor' index' =>
          obtain ⟨sameSpine, rest⟩ := Prod.mk.inj (Countable.Pair.encode_injective (Nat.succ.inj same))
          obtain ⟨rfl, sameWalk⟩ := induction spine' sameSpine
          cases eq_of_heq sameWalk
          obtain ⟨sameCtor, sameIndex⟩ := Prod.mk.inj (Countable.Pair.encode_injective rest)
          cases coding.code_injective _ sameCtor
          cases Fin.ext sameIndex
          exact ⟨rfl, HEq.rfl⟩

end Spine

end Signature

/-- Finite trees over a signature, with one field type per constructor. A node
of a sort carries a constructor of that sort and children at its child sorts. -/
inductive Tree {Sorts : Type s} (signature : Signature.{s, c} Sorts)
    (Field : (sort : Sorts) → signature.Ctor sort → Type v) : Sorts → Type (max s c v) where
  | node {sort : Sorts} (ctor : signature.Ctor sort) (field : Field sort ctor)
      (children : (index : Fin (signature.arity sort ctor)) →
        Tree signature Field (signature.childSort sort ctor index)) :
      Tree signature Field sort

namespace Tree

variable {Sorts : Type s} {signature : Signature.{s, c} Sorts}
  {Field : (sort : Sorts) → signature.Ctor sort → Type v}

/-- Trees are equal exactly when their root constructors, their root fields and
their children are, so equality is decided wherever constructors and fields
have decided equality. -/
@[expose] def decEq [∀ sort, DecidableEq (signature.Ctor sort)]
    [∀ sort ctor, DecidableEq (Field sort ctor)] :
    {sort : Sorts} → (left right : Tree signature Field sort) → Decidable (left = right)
  | _, node ctor field children, node otherCtor otherField otherChildren =>
      if sameCtor : ctor = otherCtor then
        match otherCtor, sameCtor, otherField, otherChildren with
        | _, rfl, otherField, otherChildren =>
            if sameField : field = otherField then
              have : DecidablePred fun index => children index = otherChildren index :=
                fun index => decEq (children index) (otherChildren index)
              if sameChildren : ∀ index, children index = otherChildren index then
                isTrue (by rw [sameField, funext sameChildren])
              else isFalse fun equal => by cases equal; exact sameChildren fun _ => rfl
            else isFalse fun equal => by cases equal; exact sameField rfl
      else isFalse fun equal => by cases equal; exact sameCtor rfl

/-- One layer of the signature functor at a sort: a constructor of that sort,
its field, and its children at their sorts. -/
@[expose, reducible] def Layer (signature : Signature.{s, c} Sorts)
    (Field : (sort : Sorts) → signature.Ctor sort → Type v)
    (Child : Sorts → Type w) (sort : Sorts) : Type (max c v w) :=
  Σ ctor : signature.Ctor sort,
    Field sort ctor × ((index : Fin (signature.arity sort ctor)) → Child (signature.childSort sort ctor index))

/-- The functor's action: apply a sort-indexed function to every child of one
layer. -/
@[expose] def Layer.map {Child : Sorts → Type w} {Image : Sorts → Type x}
    (function : ∀ sort, Child sort → Image sort) {sort : Sorts}
    (layer : Layer signature Field Child sort) : Layer signature Field Image sort :=
  ⟨layer.1, layer.2.1, fun index => function _ (layer.2.2 index)⟩

@[expose] def roll {sort : Sorts} (layer : Layer signature Field (Tree signature Field) sort) :
    Tree signature Field sort :=
  node layer.1 layer.2.1 layer.2.2

@[expose] def unroll :
    {sort : Sorts} → Tree signature Field sort → Layer signature Field (Tree signature Field) sort
  | _, node ctor field children => ⟨ctor, field, children⟩

@[simp] theorem unroll_roll {sort : Sorts} (layer : Layer signature Field (Tree signature Field) sort) :
    unroll (roll layer) = layer :=
  rfl

@[simp] theorem roll_unroll {sort : Sorts} (tree : Tree signature Field sort) : roll (unroll tree) = tree := by
  cases tree
  rfl

/-- Structural recursion: the algebra at each sort combines a node's field with
the results of its children. -/
@[expose] def fold {Result : Sorts → Type w} (algebra : ∀ sort, Layer signature Field Result sort → Result sort) :
    {sort : Sorts} → Tree signature Field sort → Result sort
  | _, node ctor field children => algebra _ ⟨ctor, field, fun index => fold algebra (children index)⟩

theorem fold_roll {Result : Sorts → Type w} (algebra : ∀ sort, Layer signature Field Result sort → Result sort)
    {sort : Sorts} (layer : Layer signature Field (Tree signature Field) sort) :
    fold algebra (roll layer) = algebra sort (layer.map fun _ => fold algebra) :=
  rfl

/-- The fold is the only sort-indexed map that satisfies the fold equation. -/
theorem fold_unique {Result : Sorts → Type w} (algebra : ∀ sort, Layer signature Field Result sort → Result sort)
    (function : ∀ sort, Tree signature Field sort → Result sort)
    (equation : ∀ sort (layer : Layer signature Field (Tree signature Field) sort),
      function sort (roll layer) = algebra sort (layer.map function))
    {sort : Sorts} (tree : Tree signature Field sort) : function sort tree = fold algebra tree := by
  induction tree with
  | node ctor field children induction =>
      have step := equation _ ⟨ctor, field, children⟩
      change function _ (node ctor field children) = _ at step
      rw [step]
      change algebra _ ⟨ctor, field, fun index => function _ (children index)⟩ =
        algebra _ ⟨ctor, field, fun index => fold algebra (children index)⟩
      rw [funext induction]

/-- What a tree shows at one path: nothing, or the sort, constructor and field
of the node there. The sort is shown because one observation type serves every
path. -/
abbrev Observation (signature : Signature.{s, c} Sorts) (Field : (sort : Sorts) → signature.Ctor sort → Type v) :=
  Sum Unit (Σ sort : Sorts, Σ ctor : signature.Ctor sort, Field sort ctor)

/-- The node at a path of child indices, or nothing when the path leaves the
tree. -/
@[expose] def observe : List Nat → {sort : Sorts} → Tree signature Field sort → Observation signature Field
  | [], _, node ctor field _ => .inr ⟨_, ctor, field⟩
  | index :: path, _, node ctor _ children =>
      if bound : index < signature.arity _ ctor then observe path (children ⟨index, bound⟩)
      else .inl ()

/-- The sort and constructor of an observation. -/
@[expose] def observedLabel : Observation signature Field → Option (Σ sort : Sorts, signature.Ctor sort) :=
  Sum.elim (fun _ => none) (fun point => some ⟨point.1, point.2.1⟩)

/-- Trees agreeing at every path are equal. -/
theorem observe_injective {sort : Sorts} {left right : Tree signature Field sort}
    (agree : ∀ path, observe path left = observe path right) : left = right := by
  revert right
  induction left with
  | node ctor field children induction =>
      intro right agree
      cases right with
      | node otherCtor otherField otherChildren =>
          obtain ⟨-, same⟩ := Sigma.mk.inj (Sum.inr.inj (agree []))
          obtain ⟨rfl, sameField⟩ := Sigma.mk.inj (eq_of_heq same)
          cases eq_of_heq sameField
          have sameChildren : children = otherChildren := by
            funext index
            apply induction index
            intro path
            have step := agree (index.val :: path)
            simp only [observe, index.isLt, dite_true] at step
            exact step
          rw [sameChildren]

/-- Trees with the fields forgotten. -/
abbrev Shape (signature : Signature.{s, c} Sorts) := Tree signature (fun _ _ => Unit)

@[expose] def shape {sort : Sorts} : Tree signature Field sort → Shape signature sort :=
  fold fun _ layer => roll ⟨layer.1, (), layer.2.2⟩

theorem observedLabel_shape (path : List Nat) {sort : Sorts} (tree : Tree signature Field sort) :
    observedLabel (observe path (shape tree)) = observedLabel (observe path tree) := by
  induction tree generalizing path with
  | node ctor field children induction =>
      cases path with
      | nil => rfl
      | cons index path =>
          change observedLabel (dite _ (fun bound => observe path (shape (children ⟨index, bound⟩))) _) =
            observedLabel (dite _ (fun bound => observe path (children ⟨index, bound⟩)) _)
          split
          · exact induction _ path
          · rfl

/-- A tree without fields is its own shape. -/
theorem shape_of_shape {sort : Sorts} (form : Shape signature sort) : shape form = form := by
  induction form with
  | node ctor field children induction =>
      change node ctor () (fun index => shape (children index)) = node ctor field children
      rw [funext induction]

/-- A tree has a given shape exactly when its labels agree with the shape's at
every path. -/
theorem shape_eq_iff {sort : Sorts} (tree : Tree signature Field sort) (form : Shape signature sort) :
    shape tree = form ↔
      ∀ path, observedLabel (observe path tree) = observedLabel (observe path form) := by
  constructor
  · intro equal path
    rw [← equal, observedLabel_shape]
  · intro agree
    apply observe_injective
    intro path
    have same := (observedLabel_shape path tree).trans (agree path)
    revert same
    rcases observe path (shape tree) with _ | ⟨_, _, ⟨⟩⟩ <;>
      rcases observe path form with _ | ⟨_, _, ⟨⟩⟩ <;>
      first
      | (simp [observedLabel]; done)
      | (simp only [observedLabel, Sum.elim, Option.some.injEq, Sigma.mk.injEq]
         rintro ⟨sameSort, sameCtor⟩
         subst sameSort
         cases eq_of_heq sameCtor
         rfl)

/-- A tree and its shape have the same root constructor. -/
theorem label_shape {sort : Sorts} (tree : Tree signature Field sort) :
    (unroll (shape tree)).1 = (unroll tree).1 := by
  cases tree
  rfl

/-- Observations whose labels follow some shape are the observations of a tree. -/
theorem exists_observe {sort : Sorts} (form : Shape signature sort)
    (observation : List Nat → Observation signature Field)
    (agree : ∀ path, observedLabel (observation path) = observedLabel (observe path form)) :
    ∃ tree : Tree signature Field sort, ∀ path, observe path tree = observation path := by
  induction form generalizing observation with
  | node ctor _ children induction =>
      have root := agree []
      cases rooted : observation [] with
      | inl _ => rw [rooted] at root; cases root
      | inr point =>
          obtain ⟨otherSort, otherCtor, field⟩ := point
          rw [rooted] at root
          obtain ⟨rfl, same⟩ := Sigma.mk.inj (Option.some.inj root)
          cases eq_of_heq same
          have below := fun index : Fin (signature.arity _ otherCtor) =>
            induction index (fun path => observation (index.val :: path)) (fun path => by
              have step := agree (index.val :: path)
              simp only [observe, index.isLt, dite_true] at step
              exact step)
          refine ⟨node otherCtor field (fun index => Classical.choose (below index)), ?_⟩
          intro path
          cases path with
          | nil => exact rooted.symm
          | cons index path =>
              by_cases bound : index < signature.arity _ otherCtor
              · simp only [observe, bound, dite_true]
                exact Classical.choose_spec (below ⟨index, bound⟩) path
              · have step := agree (index :: path)
                simp only [observe, bound, dite_false] at step ⊢
                revert step
                cases observation (index :: path) <;> simp [observedLabel]

/-- A natural code of a tree from codes of its constructors and of its fields. -/
@[expose] def code (coding : signature.FibreCode) (fieldCode : ∀ sort ctor, Field sort ctor → Nat)
    {sort : Sorts} : Tree signature Field sort → Nat :=
  fold (Result := fun _ => Nat) fun sort layer => Countable.Pair.encode (coding.code sort layer.1,
    Countable.Pair.encode (fieldCode sort layer.1 layer.2.1,
      Countable.Pair.encodeTuple _ layer.2.2)) + 1

/-- The trees of each sort are countable when every constructor fibre and every
field type is. -/
theorem code_injective (coding : signature.FibreCode) {fieldCode : ∀ sort ctor, Field sort ctor → Nat}
    (injective : ∀ sort ctor, Function.Injective (fieldCode sort ctor)) {sort : Sorts} :
    Function.Injective (code coding fieldCode (sort := sort)) := by
  intro left
  induction left with
  | node ctor field children induction =>
      intro right equal
      cases right with
      | node otherCtor otherField otherChildren =>
          obtain ⟨sameCtor, rest⟩ := Prod.mk.inj
            (Countable.Pair.encode_injective (Nat.succ.inj equal))
          cases coding.code_injective _ sameCtor
          obtain ⟨sameField, sameChildren⟩ := Prod.mk.inj (Countable.Pair.encode_injective rest)
          cases injective _ ctor sameField
          have codes := Countable.Pair.encodeTuple_injective _ sameChildren
          have same : children = otherChildren :=
            funext fun index => induction index (congrFun codes index)
          rw [same]

/-- A child's code is below its parent's, for any codes. -/
theorem code_child_lt (coding : signature.FibreCode) (fieldCode : ∀ sort ctor, Field sort ctor → Nat)
    {sort : Sorts} (ctor : signature.Ctor sort) (field : Field sort ctor)
    (children : (index : Fin (signature.arity sort ctor)) →
      Tree signature Field (signature.childSort sort ctor index))
    (index : Fin (signature.arity sort ctor)) :
    code coding fieldCode (children index) < code coding fieldCode (node ctor field children) := by
  have entry := Countable.Pair.le_encodeTuple _ (fun index => code coding fieldCode (children index)) index
  have inner := (Countable.Pair.le_encode (fieldCode sort ctor field,
    Countable.Pair.encodeTuple _ (fun index => code coding fieldCode (children index)))).2
  have outer := (Countable.Pair.le_encode (coding.code sort ctor, Countable.Pair.encode (fieldCode sort ctor field,
    Countable.Pair.encodeTuple _ (fun index => code coding fieldCode (children index))))).2
  show _ < Countable.Pair.encode (coding.code sort ctor, Countable.Pair.encode (fieldCode sort ctor field,
    Countable.Pair.encodeTuple _ (fun index => code coding fieldCode (children index)))) + 1
  omega

/-- The number of nodes, a rank that falls from parent to child. -/
@[expose] def rank {sort : Sorts} : Tree signature Field sort → Nat :=
  fold (Result := fun _ => Nat) fun _ layer => (List.ofFn layer.2.2).sum + 1

private theorem le_sum_ofFn : ∀ {length : Nat} (entries : Fin length → Nat) (index : Fin length),
    entries index ≤ (List.ofFn entries).sum
  | 0, _, index => index.elim0
  | _ + 1, entries, index => by
      rw [List.ofFn_succ, List.sum_cons]
      refine Fin.cases ?_ (fun index => ?_) index
      · omega
      · have below := le_sum_ofFn (fun index => entries index.succ) index
        omega

theorem rank_child_lt {sort : Sorts} (ctor : signature.Ctor sort) (field : Field sort ctor)
    (children : (index : Fin (signature.arity sort ctor)) →
      Tree signature Field (signature.childSort sort ctor index))
    (index : Fin (signature.arity sort ctor)) :
    rank (children index) < rank (node ctor field children) :=
  Nat.lt_succ_of_le (le_sum_ofFn (fun index => rank (children index)) index)

/-- The branching of a tree: its arities at every node, with sorts, constructors
and fields forgotten. -/
@[expose] def branching {sort : Sorts} : Tree signature Field sort → Shape Signature.branching () :=
  fold (Result := fun _ => Shape Signature.branching ()) fun sort layer =>
    node (signature.arity sort layer.1) () layer.2.2

theorem rank_branching {sort : Sorts} (tree : Tree signature Field sort) :
    rank (branching tree) = rank tree := by
  induction tree with
  | node ctor field children induction =>
      change (List.ofFn fun index => rank (branching (children index))).sum + 1 =
        (List.ofFn fun index => rank (children index)).sum + 1
      rw [funext induction]

/-- A tree's branching shows, at every path, the arity of the tree's node there. -/
theorem observedLabel_branching (path : List Nat) {sort : Sorts} (tree : Tree signature Field sort) :
    observedLabel (observe path (branching tree)) =
      (observedLabel (observe path tree)).map fun label => ⟨(), signature.arity label.1 label.2⟩ := by
  induction tree generalizing path with
  | node ctor field children induction =>
      cases path with
      | nil => rfl
      | cons index path =>
          change observedLabel (dite (index < signature.arity _ ctor)
              (fun bound => observe path (branching (children ⟨index, bound⟩))) _) =
            (observedLabel (dite _ (fun bound => observe path (children ⟨index, bound⟩)) _)).map _
          by_cases bound : index < signature.arity _ ctor
          · rw [dite_eq_left bound, dite_eq_left bound]
            exact induction _ path
          · rw [dite_eq_right bound, dite_eq_right bound]
            rfl

/-- Every node of a tree reached from a root sort has a sort that a walk from
the root reaches. -/
theorem observe_spine {root : Sorts} {sort : Sorts} (tree : Tree signature Field sort)
    (spine : Signature.Spine signature root sort) (path : List Nat) :
    ∀ point, observe path tree = .inr point → Nonempty (Signature.Spine signature root point.1) := by
  induction tree generalizing path with
  | node ctor field children induction =>
      intro point observed
      cases path with
      | nil =>
          cases observed
          exact ⟨spine⟩
      | cons index path =>
          by_cases bound : index < signature.arity _ ctor
          · simp only [observe, bound, dite_true] at observed
            exact induction ⟨index, bound⟩ (spine.child ctor ⟨index, bound⟩) path point observed
          · simp only [observe, bound, dite_false] at observed
            cases observed

end Tree

end

end Probability
