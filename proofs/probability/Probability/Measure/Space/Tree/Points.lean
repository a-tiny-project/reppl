module

public import Probability.Measure.Space.Tree
public import Probability.Countable.Bijection

set_option autoImplicit false

/-!
# Measurable points of trees

When every field space has measurable points, so does every tree space. A tree
is the one tree that shows its own observation at every path, and the paths are
countably many.
-/

namespace Probability.Measure

public section

universe s c v

variable {Sorts : Type s} {signature : Signature.{s, c} Sorts}
  {Field : (sort : Sorts) → signature.Ctor sort → Type v}

namespace TreeSpace

/-- Every point of an observation space is measurable when every field's is. -/
theorem observation_singleton_measurable {fields : ∀ sort ctor, Space (Field sort ctor)}
    (points : ∀ sort ctor (field : Field sort ctor), (fields sort ctor).Measurable (Set.singleton field))
    (point : Tree.Observation signature Field) :
    (Space.treeObservation fields).Measurable (Set.singleton point) := by
  refine (Space.sum_measurable_iff _ _ _).mpr ⟨True.intro, fun sort ctor => ?_⟩
  cases point with
  | inl _ =>
      have empty : (fun field : Field sort ctor =>
          Set.singleton (Sum.inl () : Tree.Observation signature Field)
            (Sum.inr ⟨sort, ctor, field⟩)) = Set.empty :=
        funext fun _ => propext ⟨fun same => (nomatch same), False.elim⟩
      exact (congrArg (fields sort ctor).Measurable empty).mpr ((fields sort ctor).empty)
  | inr point =>
      obtain ⟨otherSort, otherCtor, otherField⟩ := point
      by_cases sameSort : sort = otherSort
      · subst sameSort
        by_cases sameCtor : ctor = otherCtor
        · subst sameCtor
          have single : (fun field : Field sort ctor =>
              Set.singleton (Sum.inr ⟨sort, ctor, otherField⟩ : Tree.Observation signature Field)
                (Sum.inr ⟨sort, ctor, field⟩)) = Set.singleton otherField :=
            funext fun field => propext ⟨fun same => by
                have inner := Sum.inr.inj same
                simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at inner
                exact inner,
              fun same => by
                have equal : field = otherField := same
                subst equal
                exact rfl⟩
          exact (congrArg (fields sort ctor).Measurable single).mpr (points sort ctor otherField)
        · have empty : (fun field : Field sort ctor =>
              Set.singleton (Sum.inr ⟨sort, otherCtor, otherField⟩ : Tree.Observation signature Field)
                (Sum.inr ⟨sort, ctor, field⟩)) = Set.empty :=
            funext fun field => propext ⟨fun same => by
                have inner := Sum.inr.inj same
                simp only [Sigma.mk.injEq, true_and] at inner
                exact sameCtor (Sigma.mk.inj (eq_of_heq inner)).1,
              False.elim⟩
          exact (congrArg (fields sort ctor).Measurable empty).mpr ((fields sort ctor).empty)
      · have empty : (fun field : Field sort ctor =>
            Set.singleton (Sum.inr ⟨otherSort, otherCtor, otherField⟩ : Tree.Observation signature Field)
              (Sum.inr ⟨sort, ctor, field⟩)) = Set.empty :=
          funext fun field => propext ⟨fun same => sameSort (Sigma.mk.inj (Sum.inr.inj same)).1,
            False.elim⟩
        exact (congrArg (fields sort ctor).Measurable empty).mpr ((fields sort ctor).empty)

/-- Every point of a tree space is measurable when every field's is. -/
theorem singleton_measurable {fields : ∀ sort ctor, Space (Field sort ctor)}
    (points : ∀ sort ctor (field : Field sort ctor), (fields sort ctor).Measurable (Set.singleton field))
    {sort : Sorts} (tree : Tree signature Field sort) :
    (Space.tree fields sort).Measurable (Set.singleton tree) := by
  classical
  let agreesAt : Nat → Set (Tree signature Field sort) := fun code other =>
    ∀ path, Countable.Pair.encodeList path = code → Tree.observe path other = Tree.observe path tree
  have measurable : ∀ code, (Space.tree fields sort).Measurable (agreesAt code) := by
    intro code
    by_cases found : ∃ path, Countable.Pair.encodeList path = code
    · obtain ⟨path, encoded⟩ := found
      have equal : agreesAt code =
          Set.preimage (Tree.observe path) (Set.singleton (Tree.observe path tree)) := by
        funext other
        refine propext ⟨fun agree => agree path encoded, fun same otherPath otherEncoded => ?_⟩
        rw [Countable.Pair.encodeList_injective (otherEncoded.trans encoded.symm)]
        exact same
      rw [equal]
      exact observe_measurable fields sort path (observation_singleton_measurable points _)
    · have equal : agreesAt code = Set.univ :=
        funext fun _ => propext ⟨fun _ => True.intro,
          fun _ path encoded => absurd ⟨path, encoded⟩ found⟩
      rw [equal]
      exact Space.univ _
  have equal : Set.singleton tree = Set.iInter agreesAt := by
    funext other
    refine propext ⟨fun same _ _ _ => by rw [show other = tree from same], fun agree => ?_⟩
    exact Tree.observe_injective fun path => agree _ path rfl
  rw [equal]
  exact Space.iInter _ measurable

end TreeSpace

end

end Probability.Measure
