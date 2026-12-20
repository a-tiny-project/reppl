module

public import Probability.QuasiBorel.Domain.FixedPoint
public import Probability.QuasiBorel.SFinite.Generator
public import Probability.QuasiBorel.Measurable.Sum

/-!
# Lifting a predomain with a fresh bottom

A partial computation either fails or returns a value. This module orders such
outcomes as a predomain `lift D`. Its points are failure or a defined point of
`D`, on the failure coproduct `SFinite.withFailure D.space`. Failure lies below
every outcome, and defined points compare as in `D`. The bottom is fresh even
when `D` already has one.

An increasing chain is either failure throughout, or defined from some first
stage on. Its supremum is failure in the first case, and in the second the
supremum in `D` of the values from that first stage. The coproduct's own
discrete order would make every chain constant, so it is not used. Random
elements are closed under these suprema because the first defined stage is a
measurable function of the seed.

The lifted order, its suprema and the first defined stage hold over any
source. Random suprema need the source's measurable sets, so `lift` and
everything after it hold over any measurable source `Source.ofMeasurable`.

A continuous map from `D` into a pointed predomain extends strictly to
`lift D`, sending failure to the bottom. The extension is continuous jointly in
the map and the lifted point, and `lift D` is the free pointed predomain on
`D`. A test on `D` extended by zero on failure is the weight instance.

Kleisli extension is the strict extension into `lift E`. With `up` it makes
`lift` a monad, locally continuous because the extension is continuous in the
map, and strong with `D × lift E → lift (D × E)`, which pairs a defined point
with its context and keeps failure.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Predomain

public section

open Probability.Domain
open Probability.QuasiBorel.SFinite (withFailure)

universe u v w

variable {Ω : Type u}

section Order

variable {source : Source Ω} {D : Predomain.{u, v} source}

/-! ### The lifted order -/

/-- Failure lies below every outcome; defined points compare in `D`. -/
@[expose] def liftLe (D : Predomain.{u, v} source) :
    Sum Unit D.space.Carrier → Sum Unit D.space.Carrier → Prop
  | .inl _, _ => True
  | .inr _, .inl _ => False
  | .inr left, .inr right => D.order.le left right

theorem liftLe_defined {left right : Sum Unit D.space.Carrier} (below : liftLe D left right)
    (defined : left.isRight = true) : right.isRight = true := by
  cases left with
  | inl _ => cases defined
  | inr _ =>
      cases right with
      | inl _ => exact False.elim below
      | inr _ => rfl

/-- A lifted point's value, read with a fallback for failure. -/
@[expose] def valueOr (fallback : D.space.Carrier) : Sum Unit D.space.Carrier → D.space.Carrier :=
  Sum.elim (fun _ => fallback) (fun value => value)

/-- The value of a defined lifted point. -/
@[expose] def definedValue : (point : Sum Unit D.space.Carrier) → point.isRight = true →
    D.space.Carrier
  | .inr value, _ => value
  | .inl _, impossible => by cases impossible

theorem defined_after {chain : Nat → Sum Unit D.space.Carrier}
    (increasing : ∀ first second, first ≤ second → liftLe D (chain first) (chain second))
    {stage : Nat} (defined : (chain stage).isRight = true) (extra : Nat) :
    (chain (stage + extra)).isRight = true :=
  liftLe_defined (increasing _ _ (Nat.le_add_right stage extra)) defined

/-- Values of a chain from a defined stage on. -/
@[expose] def tail (chain : Nat → Sum Unit D.space.Carrier) (stage : Nat)
    (fallback : D.space.Carrier) (extra : Nat) : D.space.Carrier :=
  valueOr fallback (chain (stage + extra))

theorem tail_eq {chain : Nat → Sum Unit D.space.Carrier} {stage extra : Nat}
    {value : D.space.Carrier} (fallback : D.space.Carrier)
    (point : chain (stage + extra) = Sum.inr value) : tail chain stage fallback extra = value := by
  unfold tail valueOr
  rw [point]
  rfl

theorem tail_chain {chain : Nat → Sum Unit D.space.Carrier}
    (increasing : ∀ first second, first ≤ second → liftLe D (chain first) (chain second))
    {stage : Nat} (defined : (chain stage).isRight = true) (fallback : D.space.Carrier) :
    D.order.Chain (tail chain stage fallback) := by
  intro first second before
  have below := increasing (stage + first) (stage + second) (Nat.add_le_add_left before stage)
  have firstDefined := defined_after increasing defined first
  have secondDefined := defined_after increasing defined second
  cases firstPoint : chain (stage + first) with
  | inl _ => rw [firstPoint] at firstDefined; cases firstDefined
  | inr firstValue =>
      cases secondPoint : chain (stage + second) with
      | inl _ => rw [secondPoint] at secondDefined; cases secondDefined
      | inr secondValue =>
          rw [tail_eq fallback firstPoint, tail_eq fallback secondPoint]
          rw [firstPoint, secondPoint] at below
          exact below

/-! ### The least stage where a property holds -/

theorem exists_leastStage {predicate : Nat → Prop} (holdsSomewhere : ∃ stage, predicate stage) :
    ∃ stage, predicate stage ∧ ∀ earlier, earlier < stage → ¬predicate earlier := by
  rcases holdsSomewhere with ⟨stage, holds⟩
  induction stage using Nat.strongRecOn with
  | ind stage induction =>
      by_cases found : ∃ earlier, earlier < stage ∧ predicate earlier
      · rcases found with ⟨earlier, before, earlierHolds⟩
        exact induction earlier before earlierHolds
      · exact ⟨stage, holds, fun earlier before earlierHolds =>
          found ⟨earlier, before, earlierHolds⟩⟩

/-- The least stage where a property holds, given that it holds somewhere. -/
@[expose] noncomputable def leastStage {predicate : Nat → Prop}
    (holdsSomewhere : ∃ stage, predicate stage) : Nat :=
  Classical.choose (exists_leastStage holdsSomewhere)

theorem leastStage_spec {predicate : Nat → Prop} (holdsSomewhere : ∃ stage, predicate stage) :
    predicate (leastStage holdsSomewhere) :=
  (Classical.choose_spec (exists_leastStage holdsSomewhere)).1

theorem leastStage_le {predicate : Nat → Prop} (holdsSomewhere : ∃ stage, predicate stage)
    {stage : Nat} (holds : predicate stage) : leastStage holdsSomewhere ≤ stage :=
  Nat.le_of_not_lt (fun before => (Classical.choose_spec (exists_leastStage holdsSomewhere)).2 stage
    before holds)

theorem leastStage_eq_iff {predicate : Nat → Prop} (holdsSomewhere : ∃ stage, predicate stage)
    {stage : Nat} :
    leastStage holdsSomewhere = stage ↔
      predicate stage ∧ ∀ earlier, earlier < stage → ¬predicate earlier := by
  constructor
  · intro equal
    rw [← equal]
    exact Classical.choose_spec (exists_leastStage holdsSomewhere)
  · intro ⟨holds, first⟩
    exact Nat.le_antisymm (leastStage_le holdsSomewhere holds)
      (Nat.le_of_not_lt (fun before => first _ before (leastStage_spec holdsSomewhere)))

/-- Supremum of a lifted chain: the supremum in `D` from the first defined
stage, or failure when no stage is defined. -/
@[expose] noncomputable def liftSup (chain : Nat → Sum Unit D.space.Carrier)
    (increasing : ∀ first second, first ≤ second → liftLe D (chain first) (chain second)) :
    Sum Unit D.space.Carrier := by
  classical
  exact if defined : ∃ stage, (chain stage).isRight = true then
    Sum.inr (D.order.sup
      (tail chain (leastStage defined) (definedValue _ (leastStage_spec defined)))
      (tail_chain increasing (leastStage_spec defined) _))
  else Sum.inl ()

theorem liftSup_of_defined {chain : Nat → Sum Unit D.space.Carrier}
    (increasing : ∀ first second, first ≤ second → liftLe D (chain first) (chain second))
    (defined : ∃ stage, (chain stage).isRight = true) :
    liftSup chain increasing = Sum.inr (D.order.sup
      (tail chain (leastStage defined) (definedValue _ (leastStage_spec defined)))
      (tail_chain increasing (leastStage_spec defined) _)) := by
  classical
  unfold liftSup
  rw [dite_eq_left defined]

theorem liftSup_of_undefined {chain : Nat → Sum Unit D.space.Carrier}
    (increasing : ∀ first second, first ≤ second → liftLe D (chain first) (chain second))
    (undefined : ¬∃ stage, (chain stage).isRight = true) :
    liftSup chain increasing = Sum.inl () := by
  classical
  unfold liftSup
  rw [dite_eq_right undefined]

theorem undefined_stage {chain : Nat → Sum Unit D.space.Carrier}
    (undefined : ¬∃ stage, (chain stage).isRight = true) (stage : Nat) :
    chain stage = Sum.inl () := by
  cases point : chain stage with
  | inl failed => cases failed; rfl
  | inr _ => exact (undefined ⟨stage, by rw [point]; rfl⟩).elim

/-- The lifted order, with a fresh bottom. -/
@[expose] noncomputable def liftOrder (D : Predomain.{u, v} source) :
    CPO (Sum Unit D.space.Carrier) where
  le := liftLe D
  refl := fun
    | .inl _ => True.intro
    | .inr value => D.order.refl value
  trans := by
    intro left middle right first second
    cases left with
    | inl _ => exact True.intro
    | inr _ =>
        cases middle with
        | inl _ => exact False.elim first
        | inr _ =>
            cases right with
            | inl _ => exact False.elim second
            | inr _ => exact D.order.trans first second
  antisymm := by
    intro left right first second
    cases left with
    | inl leftUnit =>
        cases right with
        | inl rightUnit => cases leftUnit; cases rightUnit; rfl
        | inr _ => exact False.elim second
    | inr _ =>
        cases right with
        | inl _ => exact False.elim first
        | inr _ => exact congrArg Sum.inr (D.order.antisymm first second)
  sup := liftSup
  below_sup := by
    intro chain increasing stage
    cases point : chain stage with
    | inl _ => exact True.intro
    | inr value =>
        have defined : ∃ stage, (chain stage).isRight = true := ⟨stage, by rw [point]; rfl⟩
        rw [liftSup_of_defined increasing defined]
        obtain ⟨extra, equal⟩ := Nat.exists_eq_add_of_le
          (leastStage_le defined (stage := stage) (by rw [point]; rfl))
        have below := D.order.below_sup _ (tail_chain increasing (leastStage_spec defined)
          (definedValue _ (leastStage_spec defined))) extra
        rw [tail_eq _ (by rw [← equal]; exact point)] at below
        exact below
  sup_least := by
    intro chain increasing upper below
    by_cases defined : ∃ stage, (chain stage).isRight = true
    · rw [liftSup_of_defined increasing defined]
      have firstDefined := leastStage_spec defined
      cases upper with
      | inl _ =>
          have impossible := liftLe_defined (below (leastStage defined)) firstDefined
          cases impossible
      | inr top =>
          apply D.order.sup_least
          intro extra
          have atStage := below (leastStage defined + extra)
          have definedHere := defined_after increasing firstDefined extra
          cases point : chain (leastStage defined + extra) with
          | inl _ => rw [point] at definedHere; cases definedHere
          | inr value =>
              rw [tail_eq _ point]
              rw [point] at atStage
              exact atStage
    · rw [liftSup_of_undefined increasing defined]
      exact True.intro

/-! ### Random suprema -/

/-- Reading the second point of a pair with a fallback, guarded by the first:
the fallback when the first point fails. -/
@[expose] def guardedMap (fallback : D.space.Carrier) :
    QuasiBorel.Hom (Space.product (withFailure D.space) (withFailure D.space)) D.space :=
  Space.uncurry (Space.copair
    (QuasiBorel.Hom.constant _ (Space.exponential (withFailure D.space) D.space)
      (QuasiBorel.Hom.constant _ _ fallback))
    (QuasiBorel.Hom.constant _ (Space.exponential (withFailure D.space) D.space)
      (Space.copair (QuasiBorel.Hom.constant _ _ fallback)
        (QuasiBorel.Hom.identity D.space))))

/-- `guardedMap` read at a pair. -/
@[expose] def guarded (fallback : D.space.Carrier)
    (pair : Sum Unit D.space.Carrier × Sum Unit D.space.Carrier) : D.space.Carrier :=
  guardedMap fallback pair

theorem guarded_failure (fallback : D.space.Carrier) (failed : Unit)
    (point : Sum Unit D.space.Carrier) : guarded fallback (Sum.inl failed, point) = fallback := rfl

theorem guarded_up (fallback value : D.space.Carrier) (point : Sum Unit D.space.Carrier) :
    guarded fallback (Sum.inr value, point) = valueOr fallback point := by
  cases point <;> rfl

theorem guarded_chain (fallback : D.space.Carrier) {chain : Nat → Sum Unit D.space.Carrier}
    (increasing : ∀ first second, first ≤ second → liftLe D (chain first) (chain second))
    (stage : Nat) :
    D.order.Chain (fun extra => guarded fallback (chain stage, chain (stage + extra))) := by
  cases point : chain stage with
  | inl failed =>
      intro first second _
      simp only [guarded_failure]
      exact D.order.refl fallback
  | inr value =>
      have defined : (chain stage).isRight = true := by rw [point]; rfl
      have equal : (fun extra => guarded fallback (Sum.inr value, chain (stage + extra))) =
          tail chain stage fallback :=
        funext (fun extra => guarded_up fallback value _)
      rw [equal]
      exact tail_chain increasing defined fallback

/-- One plus the first defined stage of a chain at a seed, or zero. -/
@[expose] noncomputable def firstStage (chain : Nat → Ω → Sum Unit D.space.Carrier)
    (seed : Ω) : Nat := by
  classical
  exact if defined : ∃ stage, (chain stage seed).isRight = true then leastStage defined + 1 else 0

theorem firstStage_eq_zero_iff (chain : Nat → Ω → Sum Unit D.space.Carrier)
    (seed : Ω) :
    firstStage chain seed = 0 ↔ ∀ stage, ¬(chain stage seed).isRight = true := by
  classical
  unfold firstStage
  by_cases defined : ∃ stage, (chain stage seed).isRight = true
  · rw [dite_eq_left defined]
    exact ⟨fun equal => (Nat.succ_ne_zero _ equal).elim,
      fun undefined => (undefined _ (leastStage_spec defined)).elim⟩
  · rw [dite_eq_right defined]
    exact ⟨fun _ stage isDefined => defined ⟨stage, isDefined⟩, fun _ => rfl⟩

theorem firstStage_eq_succ_iff (chain : Nat → Ω → Sum Unit D.space.Carrier)
    (seed : Ω) (stage : Nat) :
    firstStage chain seed = stage + 1 ↔ (chain stage seed).isRight = true ∧
      ∀ earlier, earlier < stage → ¬(chain earlier seed).isRight = true := by
  classical
  unfold firstStage
  by_cases defined : ∃ stage, (chain stage seed).isRight = true
  · rw [dite_eq_left defined, Nat.add_right_cancel_iff, leastStage_eq_iff]
  · rw [dite_eq_right defined]
    exact ⟨fun equal => (Nat.succ_ne_zero _ equal.symm).elim,
      fun found => (defined ⟨stage, found.1⟩).elim⟩

end Order

/-! ### Measurable sources -/

variable {source : Probability.Measure.Space Ω} {D : Predomain.{u, v} (Source.ofMeasurable source)}

theorem isRight_measurable {random : Ω → Sum Unit D.space.Carrier}
    (accepted : (withFailure D.space).Random random) :
    source.Measurable (fun seed => (random seed).isRight = true) := by
  have regionMeasurable : (Probability.Measure.Space.sum
      (Space.terminal (Source.ofMeasurable source)).toMeasurable
      D.space.toMeasurable).Measurable
      (fun point : Sum Unit D.space.Carrier => point.isRight = true) := by
    constructor
    · have empty : Probability.Measure.Set.preimage Sum.inl
          (fun point : Sum Unit D.space.Carrier => point.isRight = true) =
          Probability.Measure.Set.empty := by
        apply Probability.Measure.Set.ext
        intro failed
        exact ⟨fun impossible => (by cases impossible), False.elim⟩
      rw [empty]
      exact Probability.Measure.Space.empty _
    · have whole : Probability.Measure.Set.preimage Sum.inr
          (fun point : Sum Unit D.space.Carrier => point.isRight = true) =
          Probability.Measure.Set.univ := by
        apply Probability.Measure.Set.ext
        intro value
        exact ⟨fun _ => True.intro, fun _ => rfl⟩
      rw [whole]
      exact Probability.Measure.Space.univ _
  exact SumRandom.measurable accepted regionMeasurable

theorem firstStage_partition (chain : Nat → Ω → Sum Unit D.space.Carrier)
    (accepted : ∀ stage, (withFailure D.space).Random (chain stage)) :
    (Source.ofMeasurable source).Partition (firstStage chain) := by
  classical
  show ∀ index, source.Measurable (fun seed => firstStage chain seed = index)
  have undefinedBefore : ∀ stage, source.Measurable (fun seed =>
      ∀ earlier, earlier < stage → ¬(chain earlier seed).isRight = true) := by
    intro stage
    have equal : (fun seed => ∀ earlier, earlier < stage →
        ¬(chain earlier seed).isRight = true) =
        Probability.Measure.Set.iInter (fun earlier => fun seed =>
          earlier < stage → ¬(chain earlier seed).isRight = true) := rfl
    rw [equal]
    apply Probability.Measure.Space.iInter
    intro earlier
    by_cases before : earlier < stage
    · have complement : (fun seed => earlier < stage → ¬(chain earlier seed).isRight = true) =
          Probability.Measure.Set.complement (fun seed => (chain earlier seed).isRight = true) :=
        Probability.Measure.Set.ext (fun seed => ⟨fun outside => outside before,
          fun outside _ => outside⟩)
      rw [complement]
      exact source.complement (isRight_measurable (accepted earlier))
    · have whole : (fun seed => earlier < stage → ¬(chain earlier seed).isRight = true) =
          Probability.Measure.Set.univ :=
        Probability.Measure.Set.ext (fun seed => ⟨fun _ => True.intro,
          fun _ inside => (before inside).elim⟩)
      rw [whole]
      exact source.univ
  intro index
  cases index with
  | zero =>
      have equal : (fun seed => firstStage chain seed = 0) =
          Probability.Measure.Set.iInter (fun stage => Probability.Measure.Set.complement
            (fun seed => (chain stage seed).isRight = true)) :=
        Probability.Measure.Set.ext (fun seed => firstStage_eq_zero_iff chain seed)
      rw [equal]
      exact source.iInter (fun stage => source.complement (isRight_measurable (accepted stage)))
  | succ stage =>
      have equal : (fun seed => firstStage chain seed = stage + 1) =
          Probability.Measure.Set.inter (fun seed => (chain stage seed).isRight = true)
            (fun seed => ∀ earlier, earlier < stage → ¬(chain earlier seed).isRight = true) :=
        Probability.Measure.Set.ext (fun seed => firstStage_eq_succ_iff chain seed stage)
      rw [equal]
      exact source.inter (isRight_measurable (accepted stage)) (undefinedBefore stage)

theorem lift_random_sup (chain : Nat → Ω → Sum Unit D.space.Carrier)
    (increasing : ∀ seed, (liftOrder D).Chain (fun stage => chain stage seed))
    (accepted : ∀ stage, (withFailure D.space).Random (chain stage)) :
    (withFailure D.space).Random
      (fun seed => (liftOrder D).sup (fun stage => chain stage seed) (increasing seed)) := by
  classical
  by_cases inhabited : Nonempty D.space.Carrier
  · obtain ⟨fallback⟩ := inhabited
    let branch : Nat → Ω → Sum Unit D.space.Carrier := fun
      | 0 => fun _ => Sum.inl ()
      | stage + 1 => fun seed => Sum.inr (D.order.sup
          (fun extra => guarded fallback (chain stage seed, chain (stage + extra) seed))
          (guarded_chain fallback (increasing seed) stage))
    have branchRandom : ∀ index, (withFailure D.space).Random (branch index) := by
      intro index
      cases index with
      | zero => exact (withFailure D.space).constant (Sum.inl ())
      | succ stage =>
          refine SumRandom.inr (D.random_sup
            (fun extra seed => guarded fallback (chain stage seed, chain (stage + extra) seed))
            (fun seed => guarded_chain fallback (increasing seed) stage) ?_)
          intro extra
          exact (guardedMap fallback).map_random
            (show (Space.product (withFailure D.space) (withFailure D.space)).Random
              (fun seed => (chain stage seed, chain (stage + extra) seed)) from
              ⟨accepted stage, accepted (stage + extra)⟩)
    have equal : (fun seed => (liftOrder D).sup (fun stage => chain stage seed) (increasing seed)) =
        fun seed => branch (firstStage chain seed) seed := by
      funext seed
      change liftSup (fun stage => chain stage seed) (increasing seed) = _
      cases count : firstStage chain seed with
      | zero =>
          have undefined := (firstStage_eq_zero_iff chain seed).mp count
          rw [liftSup_of_undefined (chain := fun stage => chain stage seed) (increasing seed)
            (fun ⟨stage, isDefined⟩ => undefined stage isDefined)]
      | succ stage =>
          have found := (firstStage_eq_succ_iff chain seed stage).mp count
          have defined : ∃ stage, (chain stage seed).isRight = true := ⟨stage, found.1⟩
          have first : leastStage defined = stage := (leastStage_eq_iff defined).mpr found
          rw [liftSup_of_defined (chain := fun stage => chain stage seed) (increasing seed) defined]
          change Sum.inr _ = Sum.inr _
          apply congrArg Sum.inr
          apply CPO.sup_congr
          funext extra
          have definedHere := defined_after (increasing seed) found.1 extra
          cases point : chain (stage + extra) seed with
          | inl _ => rw [point] at definedHere; cases definedHere
          | inr value =>
              rw [tail_eq (chain := fun stage => chain stage seed) (stage := leastStage defined)
                (extra := extra) (value := value) _ (by rw [first]; exact point)]
              cases stagePoint : chain stage seed with
              | inl _ => rw [stagePoint] at found; cases found.1
              | inr _ => rw [guarded_up]; rfl
    rw [equal]
    exact (withFailure D.space).piecewise (firstStage_partition chain accepted) branchRandom
  · have equal :
        (fun seed => (liftOrder D).sup (fun stage => chain stage seed) (increasing seed)) =
          fun _ => Sum.inl () := by
      funext seed
      change liftSup (fun stage => chain stage seed) (increasing seed) = _
      apply liftSup_of_undefined
      rintro ⟨stage, isDefined⟩
      cases point : chain stage seed with
      | inl _ => rw [point] at isDefined; cases isDefined
      | inr value => exact inhabited ⟨value⟩
    rw [equal]
    exact (withFailure D.space).constant (Sum.inl ())

/-- The lift of `D`: failure or a defined point, with a fresh bottom. -/
@[expose] noncomputable def lift (D : Predomain.{u, v} (Source.ofMeasurable source)) :
    Predomain (Source.ofMeasurable source) where
  space := withFailure D.space
  order := liftOrder D
  random_sup := lift_random_sup

/-- Failure is the bottom of the lift. -/
@[expose] noncomputable def liftPointed (D : Predomain.{u, v} (Source.ofMeasurable source)) :
    Pointed (lift D).order where
  bottom := Sum.inl ()
  below := fun _ => True.intro

theorem lift_le_up (left right : D.space.Carrier) :
    (lift D).order.le (Sum.inr left) (Sum.inr right) ↔ D.order.le left right := Iff.rfl

theorem lift_sup_undefined (chain : Nat → Sum Unit D.space.Carrier)
    (increasing : (lift D).order.Chain chain) (undefined : ∀ stage, chain stage = Sum.inl ()) :
    (lift D).order.sup chain increasing = Sum.inl () :=
  liftSup_of_undefined increasing (fun ⟨stage, isDefined⟩ => by
    rw [undefined stage] at isDefined
    cases isDefined)

/-- A defined point, as a continuous map into the lift. -/
@[expose] noncomputable def up (D : Predomain.{u, v} (Source.ofMeasurable source)) :
    Hom D (lift D) :=
  ⟨Space.inr _ _, {
    monotone := fun below => below
    preserves := by
      intro chain increasing
      have defined : ∃ stage, ((fun stage => (Sum.inr (chain stage) :
          Sum Unit D.space.Carrier)) stage).isRight = true := ⟨0, rfl⟩
      change Sum.inr _ = liftSup (fun stage => Sum.inr (chain stage))
        (fun first second order => increasing first second order)
      rw [liftSup_of_defined (chain := fun stage => Sum.inr (chain stage))
        (fun first second order => increasing first second order) defined]
      have first : leastStage defined = 0 := Nat.le_zero.mp (leastStage_le defined rfl)
      apply congrArg Sum.inr
      apply CPO.sup_congr
      funext extra
      rw [tail_eq (chain := fun stage => Sum.inr (chain stage)) (stage := leastStage defined)
        (extra := extra) (value := chain extra) _ (by rw [first, Nat.zero_add])] }⟩

theorem up_ne_bottom (point : D.space.Carrier) :
    up D point ≠ (liftPointed D).bottom := fun equal => by cases equal

/-! ### Strict extension into pointed predomains -/

/-- A function on the lift that is the bottom on failure and a continuous map
on defined points is continuous. -/
theorem lift_strict_continuous {E : Predomain.{u, w} (Source.ofMeasurable source)}
    (pointed : Pointed E.order)
    (morphism : Hom D E) (extended : Sum Unit D.space.Carrier → E.space.Carrier)
    (failure : ∀ failed, extended (Sum.inl failed) = pointed.bottom)
    (defined : ∀ point, extended (Sum.inr point) = morphism point) :
    (lift D).order.Continuous E.order extended := by
  have monotone : ∀ {left right : Sum Unit D.space.Carrier}, (lift D).order.le left right →
      E.order.le (extended left) (extended right) := by
    intro left right below
    cases left with
    | inl failed => rw [failure failed]; exact pointed.below _
    | inr leftValue =>
        cases right with
        | inl _ => exact False.elim below
        | inr rightValue =>
            rw [defined leftValue, defined rightValue]
            exact morphism.property.monotone below
  refine ⟨monotone, ?_⟩
  intro chain increasing
  apply E.order.antisymm
  · by_cases definedSomewhere : ∃ stage, (chain stage).isRight = true
    · change E.order.le (extended (liftSup chain increasing)) _
      rw [liftSup_of_defined increasing definedSomewhere, defined,
        morphism.property.preserves _ (tail_chain increasing (leastStage_spec definedSomewhere) _)]
      apply E.order.sup_least
      intro extra
      have definedHere := defined_after increasing (leastStage_spec definedSomewhere) extra
      cases point : chain (leastStage definedSomewhere + extra) with
      | inl _ => rw [point] at definedHere; cases definedHere
      | inr value =>
          rw [tail_eq _ point, ← defined value, ← point]
          exact E.order.below_sup (fun stage => extended (chain stage)) _
            (leastStage definedSomewhere + extra)
    · rw [lift_sup_undefined chain increasing (undefined_stage definedSomewhere), failure]
      exact pointed.below _
  · exact E.order.sup_least _ _ _
      (fun stage => monotone ((lift D).order.below_sup chain increasing stage))

/-- The strict extension of maps `D → E` into a pointed `E`, as a morphism of
exponentials: failure goes to the bottom and a defined point to its value. It
is continuous in the map. -/
@[expose] noncomputable def extension (D : Predomain.{u, v} (Source.ofMeasurable source))
    (E : Predomain.{u, w} (Source.ofMeasurable source)) (pointed : Pointed E.order) :
    Hom (exponential D E) (exponential (lift D) E) :=
  ⟨(Space.curry (QuasiBorel.Hom.comp (Space.evaluate (exponential D E).space E.space)
      (Space.pair
        (QuasiBorel.Hom.comp
          (Space.copair
            (QuasiBorel.Hom.constant _ (Space.exponential (exponential D E).space E.space)
              (QuasiBorel.Hom.constant _ E.space pointed.bottom))
            (Space.curry (QuasiBorel.Hom.comp (evaluate D E).val
              (Space.swap D.space (exponential D E).space))))
          (Space.second (exponential D E).space (lift D).space))
        (Space.first (exponential D E).space (lift D).space)))).subtypeLift _
      (fun morphism => lift_strict_continuous pointed morphism _ (fun _ => rfl) (fun _ => rfl)),
    { monotone := by
        intro lower upper below point
        cases point with
        | inl _ => exact pointed.below _
        | inr value => exact below value
      preserves := by
        intro chain increasing
        apply Hom.ext
        intro point
        cases point with
        | inl _ => exact (E.order.sup_const pointed.bottom).symm
        | inr _ => rfl }⟩

/-- The strict extension jointly in the map and the lifted point. -/
@[expose] noncomputable def extendMap (D : Predomain.{u, v} (Source.ofMeasurable source))
    (E : Predomain.{u, w} (Source.ofMeasurable source)) (pointed : Pointed E.order) :
    Hom (product (exponential D E) (lift D)) E :=
  uncurry (extension D E pointed)

/-- The strict extension of `f : D → E` to `lift D`, sending failure to the bottom. -/
@[expose] noncomputable def extend {E : Predomain.{u, w} (Source.ofMeasurable source)}
    (pointed : Pointed E.order)
    (morphism : Hom D E) : Hom (lift D) E :=
  Hom.comp (extendMap D E pointed)
    (pair (Hom.constant (lift D) (exponential D E) morphism) (Hom.identity (lift D)))

variable {E : Predomain.{u, w} (Source.ofMeasurable source)}

theorem extendMap_failure (pointed : Pointed E.order) (morphism : Hom D E) :
    extendMap D E pointed (morphism, (liftPointed D).bottom) = pointed.bottom := rfl

theorem extendMap_up (pointed : Pointed E.order) (morphism : Hom D E) (point : D.space.Carrier) :
    extendMap D E pointed (morphism, up D point) = morphism point := rfl

theorem extend_apply (pointed : Pointed E.order) (morphism : Hom D E)
    (point : (lift D).space.Carrier) :
    extend pointed morphism point = extendMap D E pointed (morphism, point) := rfl

theorem extend_failure (pointed : Pointed E.order) (morphism : Hom D E) :
    extend pointed morphism (liftPointed D).bottom = pointed.bottom := rfl

theorem extend_up (pointed : Pointed E.order) (morphism : Hom D E) (point : D.space.Carrier) :
    extend pointed morphism (up D point) = morphism point := rfl

/-- `lift D` is the free pointed predomain on `D`: a map out of it that keeps
the bottom is determined by its restriction along `up`. -/
theorem extend_unique (pointed : Pointed E.order) (morphism : Hom D E) (other : Hom (lift D) E)
    (strict : other (liftPointed D).bottom = pointed.bottom)
    (restricts : ∀ point, other (up D point) = morphism point) :
    other = extend pointed morphism := by
  apply Hom.ext
  intro point
  cases point with
  | inl failed => cases failed; exact strict
  | inr value => exact restricts value

theorem extension_apply (pointed : Pointed E.order) (morphism : Hom D E) :
    extension D E pointed morphism = extend pointed morphism := Hom.ext (fun _ => rfl)

universe x y

/-- Postcomposing a strict extension with a strict map is the extension of the
composite. -/
theorem extend_comp_strict {F : Predomain.{u, x} (Source.ofMeasurable source)}
    (pointedE : Pointed E.order) (pointedF : Pointed F.order) (morphism : Hom D E)
    (after : Hom E F) (strict : after pointedE.bottom = pointedF.bottom) :
    Hom.comp after (extend pointedE morphism) = extend pointedF (Hom.comp after morphism) :=
  extend_unique pointedF (Hom.comp after morphism) _ strict (fun _ => rfl)

/-! ### The lift monad -/

/-- Kleisli extension of the lift monad: the strict extension into `lift E`. -/
@[expose] noncomputable def kleisli (morphism : Hom D (lift E)) : Hom (lift D) (lift E) :=
  extend (liftPointed E) morphism

/-- The lift functor's action on maps. -/
@[expose] noncomputable def liftMap (morphism : Hom D E) : Hom (lift D) (lift E) :=
  kleisli (Hom.comp (up E) morphism)

/-- The strength `D × lift E → lift (D × E)`: failure stays failure, and a
defined point is paired with the context. -/
@[expose] noncomputable def strength (D : Predomain.{u, v} (Source.ofMeasurable source))
    (E : Predomain.{u, w} (Source.ofMeasurable source)) :
    Hom (product D (lift E)) (lift (product D E)) :=
  Hom.comp (extendMap E (lift (product D E)) (liftPointed (product D E)))
    (pair (Hom.comp (curry (up (product D E))) (first D (lift E))) (second D (lift E)))

theorem kleisli_up (D : Predomain.{u, v} (Source.ofMeasurable source)) :
    kleisli (up D) = Hom.identity (lift D) :=
  Hom.ext (fun point => by cases point <;> rfl)

theorem kleisli_comp_up (morphism : Hom D (lift E)) :
    Hom.comp (kleisli morphism) (up D) = morphism :=
  Hom.ext (fun _ => rfl)

theorem kleisli_comp {F : Predomain.{u, x} (Source.ofMeasurable source)} (before : Hom D (lift E))
    (after : Hom E (lift F)) :
    Hom.comp (kleisli after) (kleisli before) = kleisli (Hom.comp (kleisli after) before) :=
  Hom.ext (fun point => by cases point <;> rfl)

/-- Local continuity of Kleisli extension, hence of Kleisli composition. -/
theorem kleisli_continuous (D : Predomain.{u, v} (Source.ofMeasurable source))
    (E : Predomain.{u, w} (Source.ofMeasurable source)) :
    (homOrder D (lift E)).Continuous (homOrder (lift D) (lift E)) kleisli := by
  have same : (kleisli : Hom D (lift E) → Hom (lift D) (lift E)) =
      fun morphism => extension D (lift E) (liftPointed E) morphism :=
    funext (fun morphism => (extension_apply (liftPointed E) morphism).symm)
  rw [same]
  exact (extension D (lift E) (liftPointed E)).property

theorem strength_up (D : Predomain.{u, v} (Source.ofMeasurable source))
    (E : Predomain.{u, w} (Source.ofMeasurable source))
    (left : D.space.Carrier) (right : E.space.Carrier) :
    strength D E (left, up E right) = up (product D E) (left, right) := rfl

theorem strength_bottom (D : Predomain.{u, v} (Source.ofMeasurable source))
    (E : Predomain.{u, w} (Source.ofMeasurable source))
    (left : D.space.Carrier) :
    strength D E (left, (liftPointed E).bottom) = (liftPointed (product D E)).bottom := rfl

theorem map_second_strength (D : Predomain.{u, v} (Source.ofMeasurable source))
    (E : Predomain.{u, w} (Source.ofMeasurable source)) :
    Hom.comp (liftMap (second D E)) (strength D E) = second D (lift E) :=
  Hom.ext (fun point => by
    obtain ⟨_, lifted⟩ := point
    cases lifted <;> rfl)

theorem strength_kleisli (D : Predomain.{u, v} (Source.ofMeasurable source))
    (E : Predomain.{u, w} (Source.ofMeasurable source))
    {F : Predomain.{u, x} (Source.ofMeasurable source)} (morphism : Hom E (lift F)) :
    Hom.comp (strength D F)
        (pair (first D (lift E)) (Hom.comp (kleisli morphism) (second D (lift E)))) =
      Hom.comp (kleisli (Hom.comp (strength D F)
          (pair (first D E) (Hom.comp morphism (second D E)))))
        (strength D E) :=
  Hom.ext (fun point => by
    obtain ⟨_, lifted⟩ := point
    cases lifted <;> rfl)

theorem strength_natural {D : Predomain.{u, v} (Source.ofMeasurable source)}
    {D' : Predomain.{u, w} (Source.ofMeasurable source)}
    {E : Predomain.{u, x} (Source.ofMeasurable source)}
    {E' : Predomain.{u, y} (Source.ofMeasurable source)} (left : Hom D D')
    (right : Hom E E') :
    Hom.comp (strength D' E')
        (pair (Hom.comp left (first D (lift E))) (Hom.comp (liftMap right) (second D (lift E)))) =
      Hom.comp (liftMap (pair (Hom.comp left (first D E)) (Hom.comp right (second D E))))
        (strength D E) :=
  Hom.ext (fun point => by
    obtain ⟨_, lifted⟩ := point
    cases lifted <;> rfl)

theorem strength_associate (D : Predomain.{u, v} (Source.ofMeasurable source))
    (E : Predomain.{u, w} (Source.ofMeasurable source))
    (F : Predomain.{u, x} (Source.ofMeasurable source)) :
    Hom.comp (liftMap (pair (Hom.comp (first D E) (first (product D E) F))
        (pair (Hom.comp (second D E) (first (product D E) F)) (second (product D E) F))))
      (strength (product D E) F) =
    Hom.comp (strength D (product E F))
      (pair (Hom.comp (first D E) (first (product D E) (lift F)))
        (Hom.comp (strength E F) (pair (Hom.comp (second D E) (first (product D E) (lift F)))
          (second (product D E) (lift F))))) :=
  Hom.ext (fun point => by
    obtain ⟨_, lifted⟩ := point
    cases lifted <;> rfl)

/-- The commutative pairing `lift D × lift E → lift (D × E)`: defined exactly
when both coordinates are. It is Kleisli extension of the strength after the
costrength `lift D × E → lift (D × E)`, the strength conjugated by the
coordinate exchange. -/
noncomputable def liftPair (D : Predomain.{u, v} (Source.ofMeasurable source))
    (E : Predomain.{u, w} (Source.ofMeasurable source)) :
    Hom (product (lift D) (lift E)) (lift (product D E)) :=
  Hom.comp (kleisli (strength D E))
    (Hom.comp (liftMap (swap (lift E) D)) (Hom.comp (strength (lift E) D) (swap (lift D) (lift E))))

theorem liftPair_up (D : Predomain.{u, v} (Source.ofMeasurable source))
    (E : Predomain.{u, w} (Source.ofMeasurable source))
    (left : D.space.Carrier) (right : E.space.Carrier) :
    liftPair D E (up D left, up E right) = up (product D E) (left, right) := by rfl

theorem liftPair_bottom_left (D : Predomain.{u, v} (Source.ofMeasurable source))
    (E : Predomain.{u, w} (Source.ofMeasurable source)) (right : (lift E).space.Carrier) :
    liftPair D E ((liftPointed D).bottom, right) = (liftPointed (product D E)).bottom := by
  cases right <;> rfl

theorem liftPair_bottom_right (D : Predomain.{u, v} (Source.ofMeasurable source))
    (E : Predomain.{u, w} (Source.ofMeasurable source)) (left : (lift D).space.Carrier) :
    liftPair D E (left, (liftPointed E).bottom) = (liftPointed (product D E)).bottom := by
  cases left <;> rfl

/-- The pairing is natural in Kleisli extension of each coordinate: pairing
two extended partial maps extends the pairing of the maps. -/
theorem liftPair_kleisli {D : Predomain.{u, v} (Source.ofMeasurable source)}
    {E : Predomain.{u, w} (Source.ofMeasurable source)}
    {D' : Predomain.{u, x} (Source.ofMeasurable source)}
    {E' : Predomain.{u, y} (Source.ofMeasurable source)}
    (left : Hom D (lift D')) (right : Hom E (lift E')) :
    Hom.comp (liftPair D' E') (pair (Hom.comp (kleisli left) (first (lift D) (lift E)))
        (Hom.comp (kleisli right) (second (lift D) (lift E)))) =
      Hom.comp (kleisli (Hom.comp (liftPair D' E')
          (pair (Hom.comp left (first D E)) (Hom.comp right (second D E)))))
        (liftPair D E) :=
  Hom.ext (fun point => by
    obtain ⟨leftPoint, rightPoint⟩ := point
    cases leftPoint <;> cases rightPoint
    · rfl
    · rfl
    · exact liftPair_bottom_right D' E' _
    · rfl)

/-- The pairing commutes with the coordinate exchange. -/
theorem liftPair_comm (D : Predomain.{u, v} (Source.ofMeasurable source))
    (E : Predomain.{u, w} (Source.ofMeasurable source)) :
    Hom.comp (liftMap (swap D E)) (liftPair D E) = Hom.comp (liftPair E D) (swap (lift D) (lift E)) :=
  Hom.ext (fun point => by
    obtain ⟨left, right⟩ := point
    cases left <;> cases right <;> rfl)

end

end Probability.QuasiBorel.Domain.Predomain
