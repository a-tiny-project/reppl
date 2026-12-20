module

public import Probability.Measure.Space.Tree
public import Probability.Measure.Configuration.StandardBorel

set_option autoImplicit false

/-!
# Standard-Borel trees

Finite trees of each sort over standard-Borel fields are standard Borel when
every sort's constructors are countably coded. A tree embeds into its
observations at every path; that image is the observations whose labels follow
some shape of the root sort, a countable union over shapes of countable
intersections over paths. The observation space itself sums over every sort,
and the sorts may be uncountable. So each observation is recoded through the
constructors of the sorts that walks from the root reach: countably many, by
the walks' codes.
-/

namespace Probability.Measure

public section

universe s c v

variable {Sorts : Type s} {signature : Signature.{s, c} Sorts}
  {Field : (sort : Sorts) → signature.Ctor sort → Type v}

namespace TreeSpace

/-- A tree is its observations at every path. -/
@[expose] def embedding (coding : signature.FibreCode) (fields : ∀ sort ctor, Space (Field sort ctor))
    (sort : Sorts) :
    MeasurableEmbedding (Space.tree fields sort) (Space.pi fun _ : List Nat => Space.treeObservation fields) where
  function := fun tree path => Tree.observe path tree
  injective := fun _ _ equal => Tree.observe_injective (congrFun equal)
  measurable := Space.comap_map _ _
  image_measurable := by
    intro region measurable
    obtain ⟨target, targetMeasurable, rfl⟩ := (Space.comap_measurable_iff _ _ region).mp measurable
    have equal : Set.image (fun (tree : Tree signature Field sort) path => Tree.observe path tree)
        (Set.preimage (fun (tree : Tree signature Field sort) path => Tree.observe path tree) target) =
        Set.inter target fun observation => ∃ form : Tree.Shape signature sort,
          ∀ path, Tree.observedLabel (observation path) = Tree.observedLabel (Tree.observe path form) := by
      funext observation
      apply propext
      constructor
      · rintro ⟨tree, member, rfl⟩
        exact ⟨member, Tree.shape tree, fun path => (Tree.observedLabel_shape path tree).symm⟩
      · rintro ⟨member, form, agree⟩
        obtain ⟨tree, observed⟩ := Tree.exists_observe form observation agree
        have same : (fun path => Tree.observe path tree) = observation := funext observed
        refine ⟨tree, ?_, same⟩
        show target fun path => Tree.observe path tree
        rw [same]
        exact member
    rw [equal]
    exact Space.inter _ targetMeasurable (Space.i_union_of_nat_injection _
      (Tree.code coding fun _ _ _ => 0) (Tree.code_injective coding fun _ _ _ _ _ => rfl) _
      (follows_measurable fields))

/-- The constructors of the sorts that walks from a root reach. -/
abbrev Reached (signature : Signature.{s, c} Sorts) (root : Sorts) :=
  Σ sort : {sort : Sorts // Nonempty (Signature.Spine signature root sort)}, signature.Ctor sort.1

/-- Reached constructors are coded by a chosen walk and the constructor's code. -/
@[expose] noncomputable def reachedCode (coding : signature.FibreCode) {root : Sorts} :
    Reached signature root → Nat :=
  fun reached => Countable.Pair.encode ((Classical.choice reached.1.2).code coding,
    coding.code reached.1.1 reached.2)

theorem reachedCode_injective (coding : signature.FibreCode) {root : Sorts} :
    Function.Injective (reachedCode coding (signature := signature) (root := root)) := by
  rintro ⟨⟨sort, reaches⟩, ctor⟩ ⟨⟨other, reaches'⟩, ctor'⟩ same
  obtain ⟨sameWalk, sameCtor⟩ := Prod.mk.inj (Countable.Pair.encode_injective same)
  obtain ⟨rfl, -⟩ := Signature.Spine.code_injective coding _ _ sameWalk
  cases coding.code_injective _ sameCtor
  rfl

/-- An observation of a reached node, or nothing. -/
@[expose] noncomputable def recode {root : Sorts} :
    Tree.Observation signature Field → Sum Unit (Σ reached : Reached signature root, Field reached.1.1 reached.2)
  | .inl point => .inl point
  | .inr point =>
      haveI := Classical.propDecidable (Nonempty (Signature.Spine signature root point.1))
      if reaches : Nonempty (Signature.Spine signature root point.1) then
        .inr ⟨⟨⟨point.1, reaches⟩, point.2.1⟩, point.2.2⟩
      else .inl ()

/-- Forget that an observed node is reached. -/
@[expose] def decode {root : Sorts} :
    Sum Unit (Σ reached : Reached signature root, Field reached.1.1 reached.2) → Tree.Observation signature Field
  | .inl point => .inl point
  | .inr point => .inr ⟨point.1.1.1, point.1.2, point.2⟩

theorem recode_decode {root : Sorts}
    (point : Sum Unit (Σ reached : Reached signature root, Field reached.1.1 reached.2)) :
    recode (decode point) = point := by
  rcases point with _ | ⟨⟨⟨sort, reaches⟩, ctor⟩, field⟩
  · rfl
  · simp [recode, decode, reaches]

theorem decode_recode_observe {root : Sorts} (tree : Tree signature Field root) (path : List Nat) :
    decode (recode (root := root) (Tree.observe path tree)) = Tree.observe path tree := by
  cases observed : Tree.observe path tree with
  | inl _ => rfl
  | inr point =>
      have reaches := Tree.observe_spine tree .root path point observed
      simp [recode, decode, reaches]

/-- The space of reached observations. -/
@[expose, reducible] def reachedObservation (fields : ∀ sort ctor, Space (Field sort ctor)) (root : Sorts) :
    Space (Sum Unit (Σ reached : Reached signature root, Field reached.1.1 reached.2)) :=
  Space.sum (Space.discrete Unit) (Space.sigma fun reached => fields reached.1.1 reached.2)

theorem recode_measurable (fields : ∀ sort ctor, Space (Field sort ctor)) (root : Sorts) :
    MeasurableMap (Space.treeObservation fields) (reachedObservation fields root) recode := by
  classical
  intro region measurable
  refine ⟨trivial, fun sort ctor => ?_⟩
  by_cases reaches : Nonempty (Signature.Spine signature root sort)
  · have equal : (fun field : Field sort ctor =>
        Set.preimage recode region (Sum.inr ⟨sort, ctor, field⟩)) =
        fun field => region (.inr ⟨⟨⟨sort, reaches⟩, ctor⟩, field⟩) := by
      funext field
      simp [Set.preimage, recode, reaches]
    show (fields sort ctor).Measurable fun field => Set.preimage recode region (Sum.inr ⟨sort, ctor, field⟩)
    rw [equal]
    exact measurable.2 ⟨⟨sort, reaches⟩, ctor⟩
  · have equal : (fun field : Field sort ctor =>
        Set.preimage recode region (Sum.inr ⟨sort, ctor, field⟩)) = fun _ => region (.inl ()) := by
      funext field
      simp [Set.preimage, recode, reaches]
    show (fields sort ctor).Measurable fun field => Set.preimage recode region (Sum.inr ⟨sort, ctor, field⟩)
    rw [equal]
    exact MeasurableMap.constant (fields sort ctor) (reachedObservation fields root) (.inl ()) measurable

theorem decode_measurable (fields : ∀ sort ctor, Space (Field sort ctor)) (root : Sorts) :
    MeasurableMap (reachedObservation fields root) (Space.treeObservation fields) decode :=
  fun measurable => ⟨trivial, fun reached => measurable.2 reached.1.1 reached.2⟩

/-- A tree of a root sort is its reached observations at every path. -/
@[expose] noncomputable def reachedEmbedding (coding : signature.FibreCode)
    (fields : ∀ sort ctor, Space (Field sort ctor)) (root : Sorts) :
    MeasurableEmbedding (Space.tree fields root)
      (Space.pi fun _ : List Nat => reachedObservation fields root) where
  function := fun tree path => recode (Tree.observe path tree)
  injective := fun left right equal => Tree.observe_injective fun path => by
    rw [← decode_recode_observe left path, ← decode_recode_observe right path]
    exact congrArg decode (congrFun equal path)
  measurable := Space.pi_measurable fun path =>
    MeasurableMap.comp (recode_measurable fields root) (observe_measurable fields root path)
  image_measurable := by
    intro region measurable
    have whole := (embedding coding fields root).image_measurable region measurable
    have decoded : MeasurableMap (Space.pi fun _ : List Nat => reachedObservation fields root)
        (Space.pi fun _ : List Nat => Space.treeObservation fields) fun observation path =>
          decode (observation path) :=
      Space.pi_measurable fun path => MeasurableMap.comp (decode_measurable fields root)
        (Space.coordinate_measurable (fun _ : List Nat => reachedObservation fields root) path)
    have equal : Set.image
        (fun (tree : Tree signature Field root) path => recode (root := root) (Tree.observe path tree)) region =
        Set.preimage (fun observation path => decode (observation path))
          (Set.image (fun (tree : Tree signature Field root) path => Tree.observe path tree) region) := by
      funext observation
      apply propext
      constructor
      · rintro ⟨tree, member, rfl⟩
        exact ⟨tree, member, funext fun path => (decode_recode_observe tree path).symm⟩
      · rintro ⟨tree, member, same⟩
        refine ⟨tree, member, funext fun path => ?_⟩
        show recode (Tree.observe path tree) = observation path
        rw [show Tree.observe path tree = decode (observation path) from congrFun same path, recode_decode]
    rw [equal]
    exact decoded whole

end TreeSpace

namespace StandardBorel

/-- Finite trees of each sort over standard-Borel fields are standard Borel,
when every sort's constructors are countably coded. -/
@[expose] noncomputable def tree (coding : signature.FibreCode) {fields : ∀ sort ctor, Space (Field sort ctor)}
    (presentations : ∀ sort ctor, StandardBorel (fields sort ctor)) (sort : Sorts) :
    StandardBorel (Space.tree fields sort) :=
  ofEmbedding (TreeSpace.reachedEmbedding coding fields sort)
    (piOfNatInjection Countable.Pair.encodeList Countable.Pair.encodeList_injective fun _ =>
      sum unit (sigma (TreeSpace.reachedCode coding) (TreeSpace.reachedCode_injective coding)
        fun reached => presentations reached.1.1 reached.2))

end StandardBorel

end

end Probability.Measure
