module

public import Probability.QuasiBorel.Space
meta import Trust.Claim

/-!
# Ranked recursion on morphisms

An operator on morphisms is guarded by a rank when its morphism at a point
reads the argument only at points ranked strictly below it
(`Ranking.Guarded`). A guarded operator need not be monotone in any order, and
it has exactly one fixed point: two fixed points agree at every point, by
well-founded induction on the rank (`rankedFix_unique`). A property the
operator carries from the points below a point to that point holds of the
fixed point everywhere (`rankedFix_induction`).

The fixed point is built by well-founded recursion on rank levels (`stage`):
the morphism at a level is the operator applied to the morphisms below it,
glued into one morphism (`glue`) that is a blank point at the other levels. The
fixed point reads each point at its own level's stage (`rankedFix`,
`rankedFix_unfold`); it does not depend on the blank, by uniqueness. Gluing is
where the levels must be countable: the glued function is a morphism because
the levels, read through an injective code into the naturals, partition every
random element measurably (`Ranking.classifies`). A lexicographic rank over
countable keys has such levels; the order type of the levels is unrestricted,
so the recursion need not stabilize after finitely many unfoldings.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel

public section

attribute [local instance] Classical.propDecidable

universe s u v w

/-- A well-founded rank on a space's points, through countably many levels
that every random element meets measurably. -/
structure Ranking {Ω : Type s} {source : Source Ω} (X : Space.{s, u} source) where
  Level : Type w
  lt : Level → Level → Prop
  wellFounded : WellFounded lt
  level : X.Carrier → Level
  code : Level → Nat
  injective : Function.Injective code
  classifies : ∀ {random}, X.Random random → source.Partition fun point => code (level (random point))

namespace Ranking

variable {Ω : Type s} {source : Source Ω} {X : Space.{s, u} source} {Z : Space.{s, v} source}
  (ranking : Ranking.{s, u, w} X)

/-- Two morphisms agree below a point when they agree at every point ranked
strictly below it. -/
@[expose] def AgreeBelow (left right : Hom X Z) (x : X.Carrier) : Prop :=
  ∀ y, ranking.lt (ranking.level y) (ranking.level x) → left y = right y

/-- An operator is guarded when its morphism at a point reads its argument
only below that point. -/
@[expose] def Guarded (F : Hom X Z → Hom X Z) : Prop :=
  ∀ left right x, ranking.AgreeBelow left right x → F left x = F right x

/-- Morphisms given at the levels a predicate keeps, glued into one morphism
that is the blank point at the other levels. -/
@[expose] noncomputable def glue (blank : Z.Carrier) (keep : ranking.Level → Prop)
    (pieces : (level : ranking.Level) → keep level → Hom X Z) : Hom X Z where
  toFun x :=
    if kept : keep (ranking.level x) then pieces (ranking.level x) kept x else blank
  map_random := by
    intro random admissible
    let branches : Nat → Ω → Z.Carrier := fun index point =>
      if found : ∃ level, ranking.code level = index ∧ keep level then
        pieces (Classical.choose found) (Classical.choose_spec found).2 (random point)
      else blank
    have equal : (fun point =>
        if kept : keep (ranking.level (random point)) then
          pieces (ranking.level (random point)) kept (random point)
        else blank) =
        fun point => branches (ranking.code (ranking.level (random point))) point := by
      funext point
      by_cases kept : keep (ranking.level (random point))
      · have found : ∃ level, ranking.code level = ranking.code (ranking.level (random point)) ∧
            keep level := ⟨_, rfl, kept⟩
        have same : Classical.choose found = ranking.level (random point) :=
          ranking.injective (Classical.choose_spec found).1
        have moved : ∀ level (held : keep level), level = ranking.level (random point) →
            pieces level held (random point) = pieces (ranking.level (random point)) kept (random point) := by
          intro level held equal
          subst equal
          rfl
        show _ = (if found : _ then _ else _)
        rw [dite_eq_left kept, dite_eq_left found]
        exact (moved _ _ same).symm
      · have missing : ¬ ∃ level, ranking.code level = ranking.code (ranking.level (random point)) ∧
            keep level := fun ⟨_, coded, held⟩ => kept (ranking.injective coded ▸ held)
        show _ = (if found : _ then _ else _)
        rw [dite_eq_right kept, dite_eq_right missing]
    show Z.Random _
    rw [equal]
    refine Z.piecewise (ranking.classifies admissible) fun index => ?_
    by_cases found : ∃ level, ranking.code level = index ∧ keep level
    · have pointwise : branches index = fun point =>
          pieces (Classical.choose found) (Classical.choose_spec found).2 (random point) :=
        funext fun _ => dite_eq_left found
      rw [pointwise]
      exact (pieces _ _).map_random admissible
    · have pointwise : branches index = fun _ => blank :=
        funext fun _ => dite_eq_right found
      rw [pointwise]
      exact Z.constant _

theorem glue_kept (blank : Z.Carrier) (keep : ranking.Level → Prop)
    (pieces : (level : ranking.Level) → keep level → Hom X Z) {x : X.Carrier}
    (kept : keep (ranking.level x)) :
    ranking.glue blank keep pieces x = pieces (ranking.level x) kept x :=
  dite_eq_left kept

/-- The morphism at each level: the operator applied to the morphisms below
it. -/
@[expose] noncomputable def stage (blank : Z.Carrier) (F : Hom X Z → Hom X Z) :
    ranking.Level → Hom X Z :=
  ranking.wellFounded.fix fun level below => F (ranking.glue blank (ranking.lt · level) below)

theorem stage_unfold (blank : Z.Carrier) (F : Hom X Z → Hom X Z) (level : ranking.Level) :
    ranking.stage blank F level =
      F (ranking.glue blank (ranking.lt · level) fun lower _ => ranking.stage blank F lower) :=
  ranking.wellFounded.fix_eq _ level

/-- The ranked fixed point: each point read at its own level's stage. -/
@[expose] noncomputable def rankedFix (blank : Z.Carrier) (F : Hom X Z → Hom X Z) : Hom X Z :=
  ranking.glue blank (fun _ => True) fun level _ => ranking.stage blank F level

theorem rankedFix_apply (blank : Z.Carrier) (F : Hom X Z → Hom X Z) (x : X.Carrier) :
    ranking.rankedFix blank F x = ranking.stage blank F (ranking.level x) x :=
  ranking.glue_kept _ _ _ trivial

variable {F : Hom X Z → Hom X Z} (guarded : ranking.Guarded F)
include guarded

/-- A guarded operator fixes its ranked fixed point. -/
@[trust_claim] theorem rankedFix_unfold (blank : Z.Carrier) :
    F (ranking.rankedFix blank F) = ranking.rankedFix blank F := by
  apply Hom.ext
  intro x
  rw [rankedFix_apply, stage_unfold]
  exact guarded _ _ x fun y below =>
    (rankedFix_apply ranking blank F y).trans
      (ranking.glue_kept blank (ranking.lt · (ranking.level x))
        (fun lower _ => ranking.stage blank F lower) below).symm

/-- A guarded operator has one fixed point. -/
@[trust_claim] theorem rankedFix_unique (blank : Z.Carrier) {fixed : Hom X Z} (fixes : F fixed = fixed) :
    fixed = ranking.rankedFix blank F := by
  have levels : ∀ level x, ranking.level x = level → fixed x = ranking.rankedFix blank F x := by
    intro level
    induction level using ranking.wellFounded.induction with
    | _ level previous =>
      intro x located
      rw [← fixes, ← rankedFix_unfold ranking guarded blank]
      exact guarded _ _ x fun y below => previous _ (located ▸ below) y rfl
  exact Hom.ext fun x => levels _ x rfl

/-- A property of points that the operator carries from every point below a
point to that point holds of the ranked fixed point everywhere. -/
@[trust_claim] theorem rankedFix_induction (blank : Z.Carrier) (holds : X.Carrier → Z.Carrier → Prop)
    (carries : ∀ family x, (∀ y, ranking.lt (ranking.level y) (ranking.level x) → holds y (family y)) →
      holds x (F family x))
    (x : X.Carrier) : holds x (ranking.rankedFix blank F x) := by
  have levels : ∀ level x, ranking.level x = level → holds x (ranking.rankedFix blank F x) := by
    intro level
    induction level using ranking.wellFounded.induction with
    | _ level previous =>
      intro x located
      rw [← rankedFix_unfold ranking guarded blank]
      exact carries _ x fun y below => previous _ (located ▸ below) y rfl
  exact levels _ x rfl

end Ranking

end

end Probability.QuasiBorel
