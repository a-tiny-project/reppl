module

public import Probability.Tree
public import Probability.Measure.Pi
public import Probability.Measure.Space.Sigma
public import Probability.Measure.Space.Sum

set_option autoImplicit false

/-!
# The measurable space of finite trees

A tree is observed at each path of child indices, seeing either nothing or the
sort, constructor and field of the node there. The measurable space of the trees
of one sort is the coarsest one under which every observation is measurable.
Roll is measurable at every sort, and so are observations, root constructors,
children and the node count, over any signature. Unroll, the functor's action
and folds need a code of each sort's constructors, a `Signature.FibreCode`:
with it, shapes partition the trees of each sort countably, unroll is measurable
and inverse to roll, and a fold with a measurable algebra at every sort is
measurable jointly in the tree and in the parameters the algebra shares.
-/

namespace Probability.Measure

public section

universe s c v w x y

variable {Sorts : Type s} {signature : Signature.{s, c} Sorts}
  {Field : (sort : Sorts) → signature.Ctor sort → Type v}

namespace Space

/-- What a tree shows at one path: nothing, or a node's sort, constructor and
field. -/
@[expose, reducible] def treeObservation (fields : ∀ sort ctor, Space (Field sort ctor)) :
    Space (Tree.Observation signature Field) :=
  sum (discrete Unit) (sigma fun sort => sigma fun ctor => fields sort ctor)

/-- Finite trees of one sort, measured by what they show at every path. -/
@[expose] def tree (fields : ∀ sort ctor, Space (Field sort ctor)) (sort : Sorts) :
    Space (Tree signature Field sort) :=
  comap (fun tree path => Tree.observe path tree) (pi fun _ : List Nat => treeObservation fields)

/-- One layer of the signature functor at a sort, over spaces of children at
every sort. -/
@[expose, reducible] def treeLayer (fields : ∀ sort ctor, Space (Field sort ctor)) {Child : Sorts → Type w}
    (children : ∀ sort, Space (Child sort)) (sort : Sorts) : Space (Tree.Layer signature Field Child sort) :=
  sigma fun ctor : signature.Ctor sort =>
    product (fields sort ctor)
      (pi fun index : Fin (signature.arity sort ctor) => children (signature.childSort sort ctor index))

end Space

namespace TreeSpace

theorem observe_measurable (fields : ∀ sort ctor, Space (Field sort ctor)) (sort : Sorts) (path : List Nat) :
    MeasurableMap (Space.tree fields sort) (Space.treeObservation fields) (Tree.observe path) :=
  MeasurableMap.comp (Space.coordinate_measurable (fun _ : List Nat => Space.treeObservation fields) path)
    (Space.comap_map (fun tree path => Tree.observe path tree) _)

/-- A map into trees is measurable when each of its path observations is. -/
theorem measurable {α : Type w} {source : Space α} {fields : ∀ sort ctor, Space (Field sort ctor)}
    {sort : Sorts} {function : α → Tree signature Field sort}
    (observations : ∀ path, MeasurableMap source (Space.treeObservation fields)
      (fun input => Tree.observe path (function input))) :
    MeasurableMap source (Space.tree fields sort) function := by
  intro region measurable
  obtain ⟨target, targetMeasurable, rfl⟩ := (Space.comap_measurable_iff _ _ region).mp measurable
  exact Space.pi_measurable observations targetMeasurable

theorem observedLabel_measurable (fields : ∀ sort ctor, Space (Field sort ctor)) :
    MeasurableMap (Space.treeObservation fields) (Space.discrete (Option (Σ sort, signature.Ctor sort)))
      Tree.observedLabel :=
  fun {region} _ => ⟨trivial, fun sort ctor =>
    MeasurableMap.constant (fields sort ctor) (Space.discrete _)
      (some (⟨sort, ctor⟩ : Σ sort, signature.Ctor sort)) (set := region) trivial⟩

/-- The observations whose labels, seen through any map, agree with given
values at every path are measurable. -/
private theorem agrees_measurable (fields : ∀ sort ctor, Space (Field sort ctor)) {β : Type w}
    (label : Option (Σ sort, signature.Ctor sort) → β) (expected : List Nat → β) :
    (Space.pi fun _ : List Nat => Space.treeObservation fields).Measurable fun observation =>
      ∀ path, label (Tree.observedLabel (observation path)) = expected path := by
  have differs := Space.i_union_of_nat_injection _ Countable.Pair.encodeList
    Countable.Pair.encodeList_injective _ fun path =>
      MeasurableMap.comp (MeasurableMap.comp (MeasurableMap.from_discrete (Space.discrete β) label)
          (observedLabel_measurable fields))
        (Space.coordinate_measurable (fun _ : List Nat => Space.treeObservation fields) path)
        (Space.discrete_measurable fun found => ¬found = expected path)
  have equal : (fun observation : List Nat → Tree.Observation signature Field =>
      ∀ path, label (Tree.observedLabel (observation path)) = expected path) =
      Set.complement (fun observation => ∃ path,
        ¬label (Tree.observedLabel (observation path)) = expected path) := by
    funext observation
    simp [Set.complement]
  rw [equal]
  exact Space.complement _ differs

/-- The observations whose labels follow one shape are measurable. -/
theorem follows_measurable (fields : ∀ sort ctor, Space (Field sort ctor)) {sort : Sorts}
    (form : Tree.Shape signature sort) :
    (Space.pi fun _ : List Nat => Space.treeObservation fields).Measurable fun observation =>
      ∀ path, Tree.observedLabel (observation path) = Tree.observedLabel (Tree.observe path form) :=
  agrees_measurable fields id _

/-- The trees of one sort with a given countably coded property of their
labels at every path are a countable union of measurable pieces. -/
private theorem coded_measurable (fields : ∀ sort ctor, Space (Field sort ctor)) {sort : Sorts}
    {Form : Type x} (formCode : Form → Nat) (injective : Function.Injective formCode)
    (classify : Tree signature Field sort → Form) {β : Type w}
    (label : Option (Σ sort, signature.Ctor sort) → β) (expected : Form → List Nat → β)
    (characterized : ∀ tree form, classify tree = form ↔
      ∀ path, label (Tree.observedLabel (Tree.observe path tree)) = expected form path) :
    MeasurableMap (Space.tree fields sort) (Space.discrete Form) classify := by
  intro region _
  have pieces : ∀ form, (Space.tree fields sort).Measurable
      fun tree : Tree signature Field sort => region form ∧ classify tree = form := by
    intro form
    by_cases member : region form
    · have equal : (fun tree : Tree signature Field sort => region form ∧ classify tree = form) =
          Set.preimage (fun tree path => Tree.observe path tree) fun observation =>
            ∀ path, label (Tree.observedLabel (observation path)) = expected form path := by
        funext tree
        simp [Set.preimage, member, characterized]
      rw [equal]
      exact Space.comap_map _ _ (agrees_measurable fields label (expected form))
    · have equal : (fun tree : Tree signature Field sort => region form ∧ classify tree = form) =
          Set.empty :=
        funext fun _ => propext ⟨fun inside => member inside.1, False.elim⟩
      rw [equal]
      exact Space.empty _
  have equal : Set.preimage classify region = fun tree => ∃ form, region form ∧ classify tree = form :=
    funext fun tree => propext ⟨fun inside => ⟨_, inside, rfl⟩,
      fun ⟨_, inside, same⟩ => by subst same; exact inside⟩
  rw [equal]
  exact Space.i_union_of_nat_injection _ formCode injective _ pieces

/-- With the constructors of every sort coded, a tree's shape is measurable. -/
theorem shape_measurable (coding : signature.FibreCode) (fields : ∀ sort ctor, Space (Field sort ctor))
    (sort : Sorts) :
    MeasurableMap (Space.tree fields sort) (Space.discrete (Tree.Shape signature sort)) Tree.shape :=
  coded_measurable fields (Tree.code coding fun _ _ _ => 0) (Tree.code_injective coding fun _ _ _ _ _ => rfl)
    Tree.shape id (fun form path => Tree.observedLabel (Tree.observe path form)) Tree.shape_eq_iff

/-- The code of the branching signature: a constructor is its arity. -/
@[expose] def branchingCode : Signature.branching.FibreCode where
  code := fun _ count => count
  code_injective := fun _ _ _ same => same

/-- A tree's branching is measurable over any signature. Arities are natural
numbers, so branchings are countable even when constructors are not. -/
theorem branching_measurable (fields : ∀ sort ctor, Space (Field sort ctor)) (sort : Sorts) :
    MeasurableMap (Space.tree fields sort) (Space.discrete (Tree.Shape Signature.branching ()))
      Tree.branching :=
  coded_measurable fields (Tree.code branchingCode fun _ _ _ => 0)
    (Tree.code_injective branchingCode fun _ _ _ _ _ => rfl) Tree.branching
    (fun label => label.map fun label =>
      (⟨(), signature.arity label.1 label.2⟩ : Σ sort : Unit, Signature.branching.Ctor sort))
    (fun form path => Tree.observedLabel (Tree.observe path form)) fun tree form => by
      rw [← Tree.shape_of_shape (Tree.branching tree), Tree.shape_eq_iff]
      simp only [Tree.observedLabel_branching]

/-- The node count is measurable over any signature: it is the node count of
the tree's branching. -/
theorem rank_measurable (fields : ∀ sort ctor, Space (Field sort ctor)) (sort : Sorts) :
    MeasurableMap (Space.tree fields sort) (Space.discrete Nat) Tree.rank := by
  have equal : (Tree.rank : Tree signature Field sort → Nat) = fun tree => Tree.rank (Tree.branching tree) :=
    funext fun tree => (Tree.rank_branching tree).symm
  rw [equal]
  intro region _
  exact branching_measurable fields sort (set := fun form => region (Tree.rank form)) trivial

theorem label_measurable (fields : ∀ sort ctor, Space (Field sort ctor)) (sort : Sorts) :
    MeasurableMap (Space.tree fields sort) (Space.discrete (signature.Ctor sort))
      (fun tree => (Tree.unroll tree).1) := by
  intro region _
  have equal : Set.preimage (fun tree : Tree signature Field sort => (Tree.unroll tree).1) region =
      Set.preimage (fun tree : Tree signature Field sort => Tree.observedLabel (Tree.observe [] tree))
        (fun label => ∃ found : signature.Ctor sort, label = some ⟨sort, found⟩ ∧ region found) := by
    funext tree
    cases tree with
    | node ctor field children =>
        apply propext
        constructor
        · intro member
          exact ⟨ctor, rfl, member⟩
        · rintro ⟨found, equal, member⟩
          obtain ⟨-, same⟩ := Sigma.mk.inj (Option.some.inj equal)
          cases eq_of_heq same
          exact member
  rw [equal]
  exact MeasurableMap.comp (observedLabel_measurable fields) (observe_measurable fields sort []) trivial

theorem root_measurable (fields : ∀ sort ctor, Space (Field sort ctor)) (sort : Sorts) :
    MeasurableMap (Space.tree fields sort) (Space.sigma (fields sort))
      (fun tree => (⟨(Tree.unroll tree).1, (Tree.unroll tree).2.1⟩ : Σ ctor, Field sort ctor)) := by
  intro region measurable
  have equal : Set.preimage (fun tree : Tree signature Field sort =>
      (⟨(Tree.unroll tree).1, (Tree.unroll tree).2.1⟩ : Σ ctor, Field sort ctor)) region =
      Set.preimage (Tree.observe []) (Sum.elim (fun _ => False) fun point => ∃ same : point.1 = sort,
        region (same ▸ point.2)) := by
    funext tree
    cases tree with
    | node ctor field children => exact propext ⟨fun member => ⟨rfl, member⟩, fun ⟨_, member⟩ => member⟩
  rw [equal]
  refine observe_measurable fields sort [] ⟨trivial, fun other => ?_⟩
  by_cases same : other = sort
  · subst same
    have equal : (fun point : Σ ctor, Field other ctor =>
        ∃ same : other = other, region (same ▸ point)) = region :=
      funext fun _ => propext ⟨fun ⟨_, member⟩ => member, fun member => ⟨rfl, member⟩⟩
    show (Space.sigma (fields other)).Measurable fun point => ∃ same : other = other, region (same ▸ point)
    rw [equal]
    exact measurable
  · have equal : (fun point : Σ ctor, Field other ctor =>
        ∃ found : other = sort, region (found ▸ point)) = Set.empty :=
      funext fun _ => propext ⟨fun ⟨found, _⟩ => same found, False.elim⟩
    show (Space.sigma (fields other)).Measurable fun point => ∃ found : other = sort, region (found ▸ point)
    rw [equal]
    exact Space.empty _

/-- The child at one position of a constructor's node, or a default when the
root has another constructor. -/
@[expose] noncomputable def childAt {sort : Sorts} (ctor : signature.Ctor sort)
    (index : Fin (signature.arity sort ctor)) (default : Tree signature Field (signature.childSort sort ctor index)) :
    Tree signature Field sort → Tree signature Field (signature.childSort sort ctor index)
  | .node other _ children =>
      haveI := Classical.propDecidable (other = ctor)
      if same : other = ctor then
        match other, same, children with
        | _, rfl, children => children index
      else default

theorem childAt_measurable (fields : ∀ sort ctor, Space (Field sort ctor)) {sort : Sorts}
    (ctor : signature.Ctor sort) (index : Fin (signature.arity sort ctor))
    (default : Tree signature Field (signature.childSort sort ctor index)) :
    MeasurableMap (Space.tree fields sort) (Space.tree fields _) (childAt ctor index default) := by
  classical
  apply measurable
  intro path
  have equal : (fun tree => Tree.observe path (childAt ctor index default tree)) = fun tree =>
      (fun choice : Nat => if choice = 0 then Tree.observe (index.val :: path) tree
        else Tree.observe path default)
      ((fun found : signature.Ctor sort => if found = ctor then 0 else 1) (Tree.unroll tree).1) := by
    funext tree
    cases tree with
    | node other field children =>
        by_cases same : other = ctor
        · subst same
          simp [childAt, Tree.observe, Tree.unroll, index.isLt]
        · simp [childAt, Tree.unroll, same]
  rw [equal]
  have branches : ∀ choice : Nat, MeasurableMap (Space.tree fields sort) (Space.treeObservation fields)
      fun tree => if choice = 0 then Tree.observe (index.val :: path) tree else Tree.observe path default := by
    intro choice
    by_cases zero : choice = 0
    · simp only [zero, ↓reduceIte]
      exact observe_measurable fields sort (index.val :: path)
    · simp only [zero, ↓reduceIte]
      exact MeasurableMap.constant (Space.tree fields sort) (Space.treeObservation fields) _
  intro region measurable
  exact MeasurableMap.countable_piecewise
    (fun choice => label_measurable fields sort
      (set := fun found => (if found = ctor then 0 else 1) = choice) trivial)
    branches measurable

theorem roll_measurable (fields : ∀ sort ctor, Space (Field sort ctor)) (sort : Sorts) :
    MeasurableMap (Space.treeLayer fields (Space.tree fields) sort) (Space.tree fields sort) Tree.roll := by
  apply measurable
  intro path
  apply MeasurableMap.from_sigma_iff.mpr
  intro ctor
  cases path with
  | nil =>
      exact MeasurableMap.comp (MeasurableMap.inr _ _)
        (MeasurableMap.comp (MeasurableMap.sigma_mk _ sort)
          (MeasurableMap.comp (MeasurableMap.sigma_mk (fields sort) ctor) (Space.first_measurable _ _)))
  | cons index path =>
      by_cases bound : index < signature.arity sort ctor
      · simp only [Tree.roll, Tree.observe, bound, dite_true]
        exact MeasurableMap.comp (observe_measurable fields _ path)
          (MeasurableMap.comp (Space.coordinate_measurable (fun index : Fin (signature.arity sort ctor) =>
            Space.tree fields (signature.childSort sort ctor index))
            (⟨index, bound⟩ : Fin (signature.arity sort ctor)))
            (Space.second_measurable (fields sort ctor) _))
      · simp only [Tree.roll, Tree.observe, bound, dite_false]
        exact MeasurableMap.constant _ _ _

theorem unroll_measurable (coding : signature.FibreCode) (fields : ∀ sort ctor, Space (Field sort ctor))
    (sort : Sorts) :
    MeasurableMap (Space.tree fields sort) (Space.treeLayer fields (Space.tree fields) sort) Tree.unroll := by
  classical
  apply MeasurableMap.into_sigma_of_slices (coding.code sort) (coding.code_injective sort)
    (label_measurable fields sort)
  intro ctor default
  refine ⟨fun tree => (sigmaSlice ctor default.1
      (⟨(Tree.unroll tree).1, (Tree.unroll tree).2.1⟩ : Σ ctor, Field sort ctor),
    fun index => childAt ctor index (default.2 index) tree), ?_, ?_⟩
  · exact Space.pair_measurable
      (MeasurableMap.comp (MeasurableMap.sigma_slice (fields sort) ctor default.1) (root_measurable fields sort))
      (Space.pi_measurable fun index => childAt_measurable fields ctor index (default.2 index))
  · intro tree same
    cases tree with
    | node other field children =>
        change other = ctor at same
        subst same
        simp [sigmaSlice, childAt, Tree.unroll]

/-- The functor's action on a sort-indexed measurable map that shares a
parameter with the layer. -/
theorem layer_map_measurable (coding : signature.FibreCode) (fields : ∀ sort ctor, Space (Field sort ctor))
    {Child : Sorts → Type w} {Image : Sorts → Type x} {γ : Type y} {children : ∀ sort, Space (Child sort)}
    {images : ∀ sort, Space (Image sort)} {parameter : Space γ}
    {function : ∀ sort, Child sort × γ → Image sort}
    (functionMeasurable : ∀ sort, MeasurableMap (Space.product (children sort) parameter) (images sort)
      (function sort))
    (sort : Sorts) :
    MeasurableMap (Space.product (Space.treeLayer fields children sort) parameter)
      (Space.treeLayer fields images sort)
      (fun input => input.1.map fun sort child => function sort (child, input.2)) := by
  classical
  have fiberwise : MeasurableMap
      (Space.sigma fun ctor : signature.Ctor sort => Space.product
        (Space.product (fields sort ctor)
          (Space.pi fun index : Fin (signature.arity sort ctor) => children (signature.childSort sort ctor index)))
        parameter)
      (Space.treeLayer fields images sort)
      (fun input => (⟨input.1, input.2.1.1, fun index => function _ (input.2.1.2 index, input.2.2)⟩ :
        Tree.Layer signature Field Image sort)) := by
    apply MeasurableMap.from_sigma_iff.mpr
    intro ctor
    have pieces : ∀ index : Fin (signature.arity sort ctor), MeasurableMap
        (Space.product (Space.product (fields sort ctor)
          (Space.pi fun index : Fin (signature.arity sort ctor) => children (signature.childSort sort ctor index)))
          parameter)
        (images (signature.childSort sort ctor index)) (fun input => function _ (input.1.2 index, input.2)) :=
      fun index => MeasurableMap.comp (functionMeasurable (signature.childSort sort ctor index))
        (Space.pair_measurable
          (MeasurableMap.comp (Space.coordinate_measurable
              (fun index : Fin (signature.arity sort ctor) => children (signature.childSort sort ctor index)) index)
            (MeasurableMap.comp (Space.second_measurable (fields sort ctor) (Space.pi fun index => children _))
              (Space.first_measurable (Space.product (fields sort ctor) (Space.pi fun index => children _))
                parameter)))
          (Space.second_measurable (Space.product (fields sort ctor) (Space.pi fun index => children _))
            parameter))
    show MeasurableMap (Space.product (Space.product (fields sort ctor)
        (Space.pi fun index : Fin (signature.arity sort ctor) => children (signature.childSort sort ctor index)))
          parameter)
      (Space.treeLayer fields images sort)
      (fun input => (⟨ctor, input.1.1, fun index => function _ (input.1.2 index, input.2)⟩ :
        Tree.Layer signature Field Image sort))
    exact MeasurableMap.comp (MeasurableMap.sigma_mk _ ctor) (Space.pair_measurable
      (MeasurableMap.comp (Space.first_measurable _ _) (Space.first_measurable _ _))
      (Space.pi_measurable pieces))
  intro region measurable
  exact MeasurableMap.sigma_distribute (coding.code sort) (coding.code_injective sort) (fiberwise measurable)

/-- A fold cut off after `fuel` levels. Below the cut it returns the point that
choice picks from the result's sort, which the tree itself shows inhabited, so
no sort needs a point in advance. -/
@[expose] noncomputable def foldUpTo {Result : Sorts → Type w} {γ : Type x}
    (algebra : ∀ sort, Tree.Layer signature Field Result sort × γ → Result sort) :
    Nat → {sort : Sorts} → Tree signature Field sort × γ → Result sort
  | 0, _, input => Classical.choice ⟨Tree.fold (fun sort layer => algebra sort (layer, input.2)) input.1⟩
  | fuel + 1, _, input =>
      algebra _ ((Tree.unroll input.1).map (fun _ child => foldUpTo algebra fuel (child, input.2)), input.2)

theorem foldUpTo_eq {Result : Sorts → Type w} {γ : Type x}
    (algebra : ∀ sort, Tree.Layer signature Field Result sort × γ → Result sort) {sort : Sorts}
    (tree : Tree signature Field sort) :
    ∀ fuel captured, Tree.rank tree < fuel →
      foldUpTo algebra fuel (tree, captured) = Tree.fold (fun sort layer => algebra sort (layer, captured)) tree := by
  induction tree with
  | node ctor field children induction =>
      intro fuel captured below
      cases fuel with
      | zero => exact absurd below (Nat.not_lt_zero _)
      | succ fuel =>
          have same : (fun index => foldUpTo algebra fuel (children index, captured)) =
              fun index => Tree.fold (fun sort layer => algebra sort (layer, captured)) (children index) :=
            funext fun index => induction index fuel captured (Nat.lt_of_lt_of_le
              (Tree.rank_child_lt ctor field children index) (Nat.le_of_lt_succ below))
          show algebra _ (⟨ctor, field, fun index => foldUpTo algebra fuel (children index, captured)⟩,
            captured) = _
          rw [same]
          rfl

/-- Folding is jointly measurable in the tree and in the parameters its
algebra shares, at every sort. The node count selects how many levels a
measurable cut-off fold needs. -/
theorem fold_measurable (coding : signature.FibreCode) (fields : ∀ sort ctor, Space (Field sort ctor))
    {Result : Sorts → Type w} {γ : Type x}
    {result : ∀ sort, Space (Result sort)} {parameter : Space γ}
    {algebra : ∀ sort, Tree.Layer signature Field Result sort × γ → Result sort}
    (algebraMeasurable : ∀ sort, MeasurableMap
      (Space.product (Space.treeLayer fields result sort) parameter) (result sort) (algebra sort))
    (sort : Sorts) :
    MeasurableMap (Space.product (Space.tree fields sort) parameter) (result sort)
      (fun input => Tree.fold (fun sort layer => algebra sort (layer, input.2)) input.1) := by
  have cut : ∀ fuel sort, MeasurableMap (Space.product (Space.tree fields sort) parameter) (result sort)
      (foldUpTo algebra fuel (sort := sort)) := by
    intro fuel
    induction fuel with
    | zero =>
        intro sort
        by_cases inhabited : Nonempty (Tree signature Field sort × γ)
        · obtain ⟨start⟩ := inhabited
          have equal : foldUpTo algebra 0 (sort := sort) = fun _ => foldUpTo algebra 0 start :=
            funext fun _ => rfl
          rw [equal]
          exact MeasurableMap.constant _ _ _
        · intro _
          have equal : ∀ region, Set.preimage (foldUpTo algebra 0 (sort := sort)) region = Set.empty :=
            fun _ => funext fun input => absurd ⟨input⟩ inhabited
          rw [equal]
          exact Space.empty _
    | succ fuel induction =>
        intro sort
        exact MeasurableMap.comp (algebraMeasurable sort) (Space.pair_measurable
          (MeasurableMap.comp (layer_map_measurable coding fields induction sort)
            (Space.product_map (unroll_measurable coding fields sort) (MeasurableMap.identity parameter)))
          (Space.second_measurable _ _))
  have equal : (fun input : Tree signature Field sort × γ => foldUpTo algebra (Tree.rank input.1 + 1) input) =
      fun input => Tree.fold (fun sort layer => algebra sort (layer, input.2)) input.1 :=
    funext fun input => foldUpTo_eq algebra input.1 _ input.2 (Nat.lt_succ_self _)
  rw [← equal]
  intro region measurable
  exact MeasurableMap.countable_piecewise
    (partition := fun input => Tree.rank input.1)
    (branches := fun rank => foldUpTo algebra (rank + 1) (sort := sort))
    (fun rank => MeasurableMap.comp (rank_measurable fields sort) (Space.first_measurable _ _)
      (Space.discrete_measurable fun found => found = rank))
    (fun rank => cut (rank + 1) sort) measurable

end TreeSpace

end

end Probability.Measure
