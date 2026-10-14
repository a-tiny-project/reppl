import RePPL.Ag.Continuous.Range
import RePPL.Ag.Continuous.Likelihood
import Problib.Measure.Integral.Density.Support
import Trust.Claim

/-! Where a program's mass lies, and where a density is positive.

Importance sampling with a proposal `q` for a target `π` is sound when `π` is
absolutely continuous with respect to `q`: every set the proposal never draws
from is one the target gives no mass. A proposal whose density is positive at
every point gives that at once, but a proposal positive only where the target
lives gives it too. This module proves absolute continuity from three separate
facts, each of which a syntactic analysis can certify:

* a *support cover* (`SupportCover`), a measurable region that holds the
  target's mass. It over-approximates where mass can occur. It is not the
  topological support, and it says nothing about positivity;
* a *positivity region* (`PositiveOn`), on which the proposal charges every
  set its reference charges. It under-approximates where the proposal's
  density is positive, and it is stated on measures because a density is only
  determined almost everywhere;
* a *density floor* (`DensityFloor`), a positive lower bound `δ ≤ q` on a
  region. Absolute continuity never needs it; reciprocal and derivative bounds
  do, so it stays a separate fact.

`PositiveOn.absolutelyContinuous` joins the first two through Problib's
`absolutelyContinuous_of_restrict`, given that the target is dominated by the
proposal's reference. That domination is indispensable: a point mass is not
dominated by a Gaussian, though the Gaussian's density is positive at the
point.

The analyses read regions off Church syntax. A `Region` is a finite
description of a set of values: everything, nothing, finitely many rational
points, an interval with open, closed or absent ends, a product, or a union.
Rationals appear only as endpoints: a region denotes a set of reals.

* `regionOf` reads the region of a value from its syntax, taking the union
  of both branches of a conditional, and falls back to the interval
  `rangeOf` reads. It never fails: a value it cannot bound lies in the whole
  type.
* `positiveOf` decides that a weight is positive from its shape: positive
  literals, values of the positive type, sums with a positive summand,
  products of positives, conditionals whose guard the regions decide, and any
  weight whose interval lies above zero. `positiveOn` checks a density value
  over each piece of a region of its point.
* `supportOf` reads a support cover of a program: a return covers its value's
  region, a primitive draw or a score covers its whole type, a bind covers its
  continuation's region under the source's region, normalization keeps the
  source's cover, and a case split joins its branches. Any other construct,
  such as a call that unfolds to recursion, leaves no cover.

Each analysis is a function on syntax with one soundness theorem
(`regionOf_sound`, `positiveOn_sound`, `supportOf_sound`), so a certificate at
a particular program is that theorem and a computation. A union longer than
the analysis budget is widened to its enclosing interval, or to the whole type,
so a cover never grows past the budget and stays sound.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Ch Ch.Semantics

/-! ### Covers, positivity regions and floors -/

section Measures

variable {α : Type} {space : Space α}

/-- A measurable region that holds the measure's mass. -/
structure SupportCover (measure : Measure space) (region : Set α) : Prop where
  measurable : space.Measurable region
  covers : measure.AE region

/-- The proposal charges every set the reference charges inside the region.
When the proposal has a density against the reference, this says the density
is nonzero reference-almost everywhere on the region; it names no particular
version of the density. -/
def PositiveOn (proposal reference : Measure space) (region : Set α) : Prop :=
  Measure.AbsolutelyContinuous (reference.restrict region) proposal

/-- A target dominated by the reference and living on a region where the
proposal is positive is dominated by the proposal. -/
@[trust_claim] theorem PositiveOn.absolutelyContinuous {target proposal reference : Measure space}
    {region : Set α} (dominated : Measure.AbsolutelyContinuous target reference)
    (covers : target.AE region) (positive : PositiveOn proposal reference region) :
    Measure.AbsolutelyContinuous target proposal :=
  Measure.absolutelyContinuous_of_restrict dominated covers positive

/-- A proposal with a measurable density against the reference is positive on
every region where that density is nonzero. -/
@[trust_claim] theorem PositiveOn.ofDensity {proposal reference : Measure space}
    {density : α → ENNReal} {region : Set α} (measurable : ENNRealMeasurable space density)
    (isDensity : Measure.IsDensity proposal reference density)
    (positive : ∀ value, region value → density value ≠ ENNReal.zero) :
    PositiveOn proposal reference region := by
  unfold PositiveOn
  rw [isDensity.eq_withDensity]
  exact Measure.restrict_absolutelyContinuous_withDensity measurable
    (Measure.ae_of_forall positive)

/-- Positivity on a region holds on every smaller region. -/
@[trust_claim] theorem PositiveOn.mono {proposal reference : Measure space} {region smaller : Set α}
    (positive : PositiveOn proposal reference region) (included : Set.Subset smaller region) :
    PositiveOn proposal reference smaller := by
  intro set measurable proposalNull
  have larger := positive measurable proposalNull
  rw [Measure.restrict_apply _ _ measurable] at larger ⊢
  exact Measure.NullSet.mono larger fun _ member => ⟨member.1, included member.2⟩

/-- Positivity on two regions is positivity on their union. -/
@[trust_claim] theorem PositiveOn.union {proposal reference : Measure space} {left right : Set α}
    (leftPositive : PositiveOn proposal reference left)
    (rightPositive : PositiveOn proposal reference right) :
    PositiveOn proposal reference (Set.union left right) := by
  intro set measurable proposalNull
  have leftNull := leftPositive measurable proposalNull
  have rightNull := rightPositive measurable proposalNull
  rw [Measure.restrict_apply _ _ measurable] at leftNull rightNull ⊢
  exact Measure.NullSet.mono (Measure.NullSet.union leftNull rightNull) fun _ member =>
    member.2.elim (fun inLeft => Or.inl ⟨member.1, inLeft⟩)
      (fun inRight => Or.inr ⟨member.1, inRight⟩)

/-- A measurable region the reference charges is charged by a proposal
positive on it. -/
@[trust_claim] theorem PositiveOn.charged {proposal reference : Measure space} {region : Set α}
    (positive : PositiveOn proposal reference region) (measurable : space.Measurable region)
    (charged : ENNReal.lt ENNReal.zero (reference region)) :
    ENNReal.lt ENNReal.zero (proposal region) := by
  apply ENNReal.zero_lt_iff_ne_zero.mpr
  intro proposalNull
  have restricted := positive measurable proposalNull
  rw [Measure.restrict_apply _ _ measurable] at restricted
  have same : Set.inter region region = region :=
    Set.ext fun _ => ⟨fun member => member.1, fun member => ⟨member, member⟩⟩
  rw [same] at restricted
  exact ENNReal.zero_lt_iff_ne_zero.mp charged restricted

/-- A positive lower bound on a density over a region. Absolute continuity
needs only that the density is nonzero; a floor is the stronger fact that
reciprocal and derivative bounds ask, and an everywhere-positive density need
not have one. -/
structure DensityFloor (density : α → ENNReal) (region : Set α) where
  floor : NNReal
  positive : NNReal.lt NNReal.zero floor
  below : ∀ value, region value → ENNReal.le (ENNReal.finite floor) (density value)

/-- A density with a floor on a region is nonzero there. -/
@[trust_claim] theorem DensityFloor.nonzero {density : α → ENNReal} {region : Set α}
    (bound : DensityFloor density region) (value : α) (member : region value) :
    density value ≠ ENNReal.zero := by
  intro zero
  have below := bound.below value member
  rw [zero] at below
  have floorZero : ENNReal.finite bound.floor = ENNReal.zero := ENNReal.eq_zero_of_le_zero below
  have equal : bound.floor = NNReal.zero := ENNReal.finite.inj floorZero
  have positive := bound.positive
  rw [equal] at positive
  exact NNReal.lt_irrefl _ positive

/-- A proposal whose density has a floor on a region is positive there. -/
@[trust_claim] theorem DensityFloor.positiveOn {proposal reference : Measure space}
    {density : α → ENNReal} {region : Set α} (measurable : ENNRealMeasurable space density)
    (isDensity : Measure.IsDensity proposal reference density)
    (bound : DensityFloor density region) : PositiveOn proposal reference region :=
  PositiveOn.ofDensity measurable isDensity bound.nonzero

end Measures

/-! ### Regions -/

/-- The scalar types, each read as a real. -/
inductive Scalar : Ty → Type where
  | real : Scalar .real
  | unitInterval : Scalar .unitInterval
  | nnreal : Scalar .nnreal
  | positive : Scalar .positive

namespace Scalar

/-- A scalar value as the real it names. -/
def read : {ty : Ty} → Scalar ty → ty.denote base → Carrier
  | _, .real, value => value
  | _, .unitInterval, value => value.val
  | _, .nnreal, value => NNReal.toReal value
  | _, .positive, value => value.val

/-- The scalar reading of a type, where it has one. -/
def of? : (ty : Ty) → Option (Scalar ty)
  | .real => some .real
  | .unitInterval => some .unitInterval
  | .nnreal => some .nnreal
  | .positive => some .positive
  | _ => none

theorem read_measurable : {ty : Ty} → (scalar : Scalar ty) → (result : FirstOrder ty) →
    MeasurableMap result.space borel scalar.read
  | _, .real, _ => MeasurableMap.identity borel
  | _, .unitInterval, _ => unitInclusion_measurable
  | _, .nnreal, _ => nnrealToReal_measurable
  | _, .positive, _ => positiveToReal_measurable

/-- An interval bounds a scalar value exactly when it holds its reading. -/
theorem bounds_iff : {ty : Ty} → (scalar : Scalar ty) → (range : Range) →
    (value : ty.denote base) → (range.Bounds ty value ↔ range.Holds (scalar.read value))
  | _, .real, _, _ => Iff.rfl
  | _, .unitInterval, _, _ => Iff.rfl
  | _, .nnreal, _, _ => Iff.rfl
  | _, .positive, _, _ => Iff.rfl

end Scalar

/-- One end of an interval: absent, closed at a rational, or open at one. -/
inductive Bound where
  | unbounded
  | closed (value : Rat)
  | strict (value : Rat)
  deriving DecidableEq, Repr

namespace Bound

/-- A real lies above the lower end. -/
def Below : Bound → Carrier → Prop
  | .unbounded, _ => True
  | .closed bound, value => le (selection.ofRat bound) value
  | .strict bound, value => lt (selection.ofRat bound) value

/-- A real lies below the upper end. -/
def Above : Bound → Carrier → Prop
  | .unbounded, _ => True
  | .closed bound, value => le value (selection.ofRat bound)
  | .strict bound, value => lt value (selection.ofRat bound)

/-- The end's rational, open or closed. -/
def value? : Bound → Option Rat
  | .unbounded => none
  | .closed bound => some bound
  | .strict bound => some bound

theorem below_le : (bound : Bound) → {low : Rat} → bound.value? = some low →
    {value : Carrier} → bound.Below value → le (selection.ofRat low) value
  | .closed _, _, known, _, below => by cases known; exact below
  | .strict _, _, known, _, below => by cases known; exact le_of_lt below

theorem above_le : (bound : Bound) → {high : Rat} → bound.value? = some high →
    {value : Carrier} → bound.Above value → le value (selection.ofRat high)
  | .closed _, _, known, _, above => by cases known; exact above
  | .strict _, _, known, _, above => by cases known; exact le_of_lt above

theorem below_measurable {β : Type} {source : Space β} {read : β → Carrier}
    (measurable : MeasurableMap source borel read) :
    (bound : Bound) → source.Measurable (fun value => bound.Below (read value))
  | .unbounded => source.univ
  | .closed _ => measurable_le (MeasurableMap.constant source borel _) measurable
  | .strict _ => measurable_lt (MeasurableMap.constant source borel _) measurable

theorem above_measurable {β : Type} {source : Space β} {read : β → Carrier}
    (measurable : MeasurableMap source borel read) :
    (bound : Bound) → source.Measurable (fun value => bound.Above (read value))
  | .unbounded => source.univ
  | .closed _ => measurable_le measurable (MeasurableMap.constant source borel _)
  | .strict _ => measurable_lt measurable (MeasurableMap.constant source borel _)

end Bound

/-- A finite description of a set of values. -/
inductive Region : Ty → Type where
  | whole {ty : Ty} : Region ty
  | empty {ty : Ty} : Region ty
  | atoms {ty : Ty} (scalar : Scalar ty) (points : List Rat) : Region ty
  | interval {ty : Ty} (scalar : Scalar ty) (low high : Bound) : Region ty
  | pair {left right : Ty} : Region left → Region right → Region (.product left right)
  | union {ty : Ty} : Region ty → Region ty → Region ty

namespace Region

/-- The set a region describes. -/
def denote : {ty : Ty} → Region ty → Set (ty.denote base)
  | _, .whole => Set.univ
  | _, .empty => Set.empty
  | _, .atoms scalar points => fun value =>
      ∃ point, point ∈ points ∧ scalar.read value = selection.ofRat point
  | _, .interval scalar low high => fun value =>
      low.Below (scalar.read value) ∧ high.Above (scalar.read value)
  | _, .pair left right => fun value => left.denote value.1 ∧ right.denote value.2
  | _, .union left right => Set.union left.denote right.denote

/-- The number of pieces a union joins. -/
def pieces : {ty : Ty} → Region ty → Nat
  | _, .union left right => left.pieces + right.pieces
  | _, _ => 1

/-- The closed rational interval enclosing an interval region or a union of
them, where one exists. -/
def range? : {ty : Ty} → Region ty → Option Range
  | _, .interval _ low high => do
      let lower ← low.value?
      let upper ← high.value?
      pure ⟨lower, upper⟩
  | _, .union left right => do
      let leftRange ← left.range?
      let rightRange ← right.range?
      pure (leftRange.hull rightRange)
  | _, _ => none

private theorem atoms_measurable {β : Type} {source : Space β} {read : β → Carrier}
    (measurable : MeasurableMap source borel read) :
    (points : List Rat) → source.Measurable (fun value =>
      ∃ point, point ∈ points ∧ read value = selection.ofRat point)
  | [] => by
      have none : (fun value : β => ∃ point, point ∈ ([] : List Rat) ∧
          read value = selection.ofRat point) = Set.empty :=
        Set.ext fun _ => ⟨fun ⟨_, member, _⟩ => (nomatch member), fun absurd => (nomatch absurd)⟩
      rw [none]
      exact source.empty
  | point :: rest => by
      have split : (fun value : β => ∃ other, other ∈ point :: rest ∧
          read value = selection.ofRat other) = Set.union
            (fun value => read value = selection.ofRat point)
            (fun value => ∃ other, other ∈ rest ∧ read value = selection.ofRat other) :=
        Set.ext fun _ =>
          ⟨fun ⟨other, member, equal⟩ => by
              cases member with
              | head => exact Or.inl equal
              | tail _ inner => exact Or.inr ⟨other, inner, equal⟩,
            fun found => found.elim (fun equal => ⟨point, List.Mem.head _, equal⟩)
              (fun ⟨other, inner, equal⟩ => ⟨other, List.Mem.tail _ inner, equal⟩)⟩
      rw [split]
      exact source.union (measurable_eq measurable (MeasurableMap.constant source borel _))
        (atoms_measurable measurable rest)

/-- Every region of a first-order type denotes a measurable set. -/
theorem measurable : {ty : Ty} → (result : FirstOrder ty) → (region : Region ty) →
    result.space.Measurable region.denote
  | _, result, .whole => result.space.univ
  | _, result, .empty => result.space.empty
  | _, result, .atoms scalar points => atoms_measurable (scalar.read_measurable result) points
  | _, result, .interval scalar low high =>
      result.space.inter (low.below_measurable (scalar.read_measurable result))
        (high.above_measurable (scalar.read_measurable result))
  | _, result, .pair left right =>
      (FirstOrder.space result).inter
        ((Space.first_measurable _ _) (left.measurable result.product_left))
        ((Space.second_measurable _ _) (right.measurable result.product_right))
  | _, result, .union left right =>
      result.space.union (left.measurable result) (right.measurable result)

/-- The enclosing interval bounds every value of the region. -/
theorem range?_sound : {ty : Ty} → (region : Region ty) → {range : Range} →
    region.range? = some range → (value : ty.denote base) → region.denote value →
    range.Bounds ty value
  | _, .interval scalar low high, range, known, value, member => by
      cases lowKnown : low.value? with
      | none => simp [range?, lowKnown] at known
      | some lower =>
        cases highKnown : high.value? with
        | none => simp [range?, lowKnown, highKnown] at known
        | some upper =>
          simp [range?, lowKnown, highKnown] at known
          subst known
          exact (scalar.bounds_iff _ value).mpr
            ⟨low.below_le lowKnown member.1, high.above_le highKnown member.2⟩
  | _, .union left right, range, known, value, member => by
      cases leftKnown : left.range? with
      | none => simp [range?, leftKnown] at known
      | some leftRange =>
        cases rightKnown : right.range? with
        | none => simp [range?, leftKnown, rightKnown] at known
        | some rightRange =>
          simp [range?, leftKnown, rightKnown] at known
          subst known
          cases member with
          | inl inLeft =>
            exact Range.Bounds.widen (Range.within_hull_left _ _) _ _
              (left.range?_sound leftKnown value inLeft)
          | inr inRight =>
            exact Range.Bounds.widen (Range.within_hull_right _ _) _ _
              (right.range?_sound rightKnown value inRight)
  | _, .whole, _, known, _, _ => by simp [range?] at known
  | _, .empty, _, known, _, _ => by simp [range?] at known
  | _, .atoms _ _, _, known, _, _ => by simp [range?] at known
  | _, .pair _ _, _, known, _, _ => by simp [range?] at known

/-- A region of at most `budget` pieces, or its enclosing interval, or the
whole type. Widening only enlarges the set, so a widened cover stays a cover. -/
def widen {ty : Ty} (budget : Nat) (region : Region ty) : Region ty :=
  if region.pieces ≤ budget then region else
    match region.range?, Scalar.of? ty with
    | some range, some scalar => .interval scalar (.closed range.low) (.closed range.high)
    | _, _ => .whole

theorem widen_sound {ty : Ty} (budget : Nat) (region : Region ty) (value : ty.denote base)
    (member : region.denote value) : (region.widen budget).denote value := by
  unfold widen
  split
  · exact member
  · split
    · rename_i range scalar known scalarKnown
      exact (scalar.bounds_iff range value).mp (region.range?_sound known value member)
    · exact True.intro

end Region

/-- A region for each variable of a context. -/
inductive Regions : Ctx → Type where
  | nil : Regions []
  | cons {ty : Ty} {context : Ctx} : Region ty → Regions context → Regions (ty :: context)

namespace Regions

/-- Regions that say nothing. -/
def unknown : (context : Ctx) → Regions context
  | [] => .nil
  | _ :: context => .cons .whole (unknown context)

/-- An environment lies in the regions. -/
def Holds : {context : Ctx} → Regions context → Env base context → Prop
  | [], .nil, _ => True
  | _ :: _, .cons region rest, environment => region.denote environment.1 ∧ rest.Holds environment.2

theorem unknown_holds : (context : Ctx) → (environment : Env base context) →
    (unknown context).Holds environment
  | [], _ => True.intro
  | _ :: context, environment => ⟨True.intro, unknown_holds context environment.2⟩

/-- The region of one variable. -/
def get : {context : Ctx} → {ty : Ty} → Regions context → Var context ty → Region ty
  | _, _, .cons region _, .head => region
  | _, _, .cons _ rest, .tail boundVar => rest.get boundVar

theorem get_sound : {context : Ctx} → {ty : Ty} → (regions : Regions context) →
    (boundVar : Var context ty) → (environment : Env base context) → regions.Holds environment →
    (regions.get boundVar).denote (boundVar.get base environment)
  | _, _, .cons _ _, .head, _, holds => holds.1
  | _, _, .cons _ rest, .tail boundVar, environment, holds =>
      get_sound rest boundVar environment.2 holds.2

/-- The intervals `rangeOf` reads: each variable's enclosing interval. -/
def box : {context : Ctx} → Regions context → Box context
  | [], .nil => .nil
  | _ :: _, .cons region rest => .cons region.range? rest.box

theorem box_holds : {context : Ctx} → (regions : Regions context) →
    (environment : Env base context) → regions.Holds environment → regions.box.Holds environment
  | [], .nil, _, _ => True.intro
  | _ :: _, .cons region rest, environment, holds =>
      ⟨fun _ known => region.range?_sound known environment.1 holds.1,
        box_holds rest environment.2 holds.2⟩

end Regions

/-! ### Values -/

/-- What an analysis returns at each judgment: a region at a value. -/
@[reducible] def RegionAt : Judgment → Type
  | .val ty => Region ty
  | _ => PUnit

/-- The region an interval gives a scalar type, or the whole type. -/
def rangeRegion (ty : Ty) : Option Range → Region ty
  | some range => match Scalar.of? ty with
    | some scalar => .interval scalar (.closed range.low) (.closed range.high)
    | none => .whole
  | none => .whole

theorem rangeRegion_sound {ty : Ty} {found : Option Range} {value : ty.denote base}
    (holds : ∀ range, found = some range → range.Bounds ty value) :
    (rangeRegion ty found).denote value := by
  unfold rangeRegion
  split
  · rename_i range
    split
    · rename_i scalar _
      exact (scalar.bounds_iff range value).mp (holds range rfl)
    · exact True.intro
  · exact True.intro

/-- The region of a value, read from its syntax. A conditional lies in the
union of its branches; a pair in the product of its parts; anything else in
the interval `rangeOf` reads, or in the whole type. -/
def regionOf : {context : Ctx} → {judgment : Judgment} → Phrase context judgment →
    Regions context → RegionAt judgment
  | _, _, .var boundVar, regions => regions.get boundVar
  | _, _, .ite _ left right, regions => Region.union (regionOf left regions) (regionOf right regions)
  | _, _, .pair left right, regions => Region.pair (regionOf left regions) (regionOf right regions)
  | _, .val ty, phrase, regions => rangeRegion ty (rangeOf phrase regions.box)
  | _, .code _ _, _, _ => PUnit.unit
  | _, .args _, _, _ => PUnit.unit

/-- What a region says of a phrase's denotation at one environment. -/
def RegionHolds {context : Ctx} : (judgment : Judgment) → RegionAt judgment →
    JDen base context judgment → Env base context → Prop
  | .val _, region, denotation, environment => region.denote (denotation environment)
  | _, _, _, _ => True

/-- The interval fallback is sound for every value phrase. -/
private theorem rangeRegion_holds {context : Ctx} {ty : Ty} (phrase : Phrase context (.val ty))
    (pure : Pure phrase) (regions : Regions context) (environment : Env base context)
    (holds : regions.Holds environment) :
    (rangeRegion ty (rangeOf phrase regions.box)).denote (phrase.eval base pure environment) :=
  rangeRegion_sound fun range known =>
    rangeOf_sound phrase pure regions.box environment (regions.box_holds environment holds)
      range known

/-- The region read off a value holds of its evaluation in every environment
the regions describe. -/
@[trust_claim] theorem regionOf_sound {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    ∀ (pure : Pure phrase) (regions : Regions context) (environment : Env base context),
      regions.Holds environment →
        RegionHolds judgment (regionOf phrase regions) (phrase.eval base pure) environment := by
  induction phrase with
  | var boundVar =>
      intro _ regions environment holds
      exact regions.get_sound boundVar environment holds
  | ite condition left right _ leftIH rightIH =>
      intro pure regions environment holds
      unfold RegionHolds
      simp only [regionOf, Phrase.eval]
      split
      · exact Or.inl (leftIH (Pure.left (Pure.right pure)) regions environment holds)
      · exact Or.inr (rightIH (Pure.right (Pure.right pure)) regions environment holds)
  | pair left right leftIH rightIH =>
      intro pure regions environment holds
      exact ⟨leftIH (Pure.left pure) regions environment holds,
        rightIH (Pure.right pure) regions environment holds⟩
  | _ =>
      intro pure regions environment holds
      first
        | exact True.intro
        | exact rangeRegion_holds _ pure regions environment holds

/-! ### Positivity -/

/-- Whether a binary operation is the strict comparison of reals. -/
def strictLess : {left right result : Ty} → BinaryOp left right result → Bool
  | _, _, _, .realLt => true
  | _, _, _, _ => false

/-- Separated intervals decide a strict comparison. -/
def compareRanges : Option Range → Option Range → Option Bool
  | some left, some right =>
      if left.high < right.low then some true
      else if right.high ≤ left.low then some false
      else none
  | _, _ => none

/-- A Boolean guard the regions decide: a literal, or a strict comparison of
two reals whose intervals do not overlap. -/
def decideGuard : {context : Ctx} → {judgment : Judgment} → Phrase context judgment →
    Regions context → Option Bool
  | _, _, .bool value, _ => some value
  | _, _, .binary op left right, regions =>
      if strictLess op then compareRanges (rangeOf left regions.box) (rangeOf right regions.box)
      else none
  | _, _, _, _ => none

/-- A decided guard evaluates to its decision in every environment the regions
describe. -/
@[trust_claim] theorem decideGuard_sound {context : Ctx} (guard : context ⊢ 𝔹) (pure : Pure guard)
    (regions : Regions context) {decision : Bool} (decided : decideGuard guard regions = some decision)
    (environment : Env base context) (holds : regions.Holds environment) :
    guard.eval base pure environment = decision := by
  have box := regions.box_holds environment holds
  cases guard with
  | bool value =>
      simp only [decideGuard, Option.some.injEq] at decided
      subst decided
      rfl
  | binary op left right =>
      cases op
      case realLt =>
        change compareRanges (rangeOf left regions.box) (rangeOf right regions.box) =
          some decision at decided
        cases leftKnown : rangeOf left regions.box with
        | none => rw [leftKnown] at decided; cases decided
        | some leftRange =>
          cases rightKnown : rangeOf right regions.box with
          | none => rw [leftKnown, rightKnown] at decided; cases decided
          | some rightRange =>
            rw [leftKnown, rightKnown] at decided
            have leftHolds : leftRange.Holds (left.eval base (Pure.left pure) environment) :=
              rangeOf_sound left (Pure.left pure) regions.box environment box leftRange leftKnown
            have rightHolds : rightRange.Holds (right.eval base (Pure.right pure) environment) :=
              rangeOf_sound right (Pure.right pure) regions.box environment box rightRange
                rightKnown
            change boolIndicator
              (fun value => lt value (right.eval base (Pure.right pure) environment))
              (left.eval base (Pure.left pure) environment) = decision
            unfold boolIndicator
            simp only [compareRanges] at decided
            by_cases separated : leftRange.high < rightRange.low
            · rw [ite_eq_left separated] at decided
              cases decided
              apply @decide_eq_true _ (Classical.propDecidable _)
              exact lt_of_le_of_lt leftHolds.2
                (lt_of_lt_of_le ((ofRat_lt_iff _ _).mpr separated) rightHolds.1)
            · rw [ite_eq_right separated] at decided
              by_cases ordered : rightRange.high ≤ leftRange.low
              · rw [ite_eq_left ordered] at decided
                cases decided
                apply @decide_eq_false _ (Classical.propDecidable _)
                intro less
                exact lt_irrefl _ (lt_of_lt_of_le less (le_trans rightHolds.2
                  (le_trans ((ofRat_le_iff _ _).mpr ordered) leftHolds.1)))
              · rw [ite_eq_right ordered] at decided
                cases decided
      all_goals simp [decideGuard, strictLess] at decided
  | _ => simp [decideGuard] at decided

/-- What positivity says of a phrase's denotation: a scalar value reads as a
real above zero. Other values and judgments are unconstrained. -/
def PositiveHolds {context : Ctx} : (judgment : Judgment) → JDen base context judgment →
    Env base context → Prop
  | .val ty, denotation, environment => ∀ scalar, Scalar.of? ty = some scalar →
      lt zero (scalar.read (denotation environment))
  | _, _, _ => True

/-- Whether an interval lies above zero. -/
def rangePositive : Option Range → Bool
  | some range => decide (0 < range.low)
  | none => false

/-- Whether a value is positive at every environment the regions describe,
read from its shape. -/
def positiveOf : {context : Ctx} → {judgment : Judgment} → Phrase context judgment →
    Regions context → Bool
  | _, _, .nnrat value, _ => decide (0 < value.val)
  | _, _, .real value, _ => decide (0 < value)
  | _, _, .unary .positiveToNNReal _, _ => true
  | _, _, .unary .toNNReal child, regions => positiveOf child regions
  | _, _, .binary .nnrealAdd left right, regions =>
      positiveOf left regions || positiveOf right regions
  | _, _, .binary .nnrealMul left right, regions =>
      positiveOf left regions && positiveOf right regions
  | _, _, .ite guard left right, regions =>
      match decideGuard guard regions with
      | some true => positiveOf left regions
      | some false => positiveOf right regions
      | none => positiveOf left regions && positiveOf right regions
  | _, .val _, phrase, regions => rangePositive (rangeOf phrase regions.box)
  | _, _, _, _ => false

private theorem above_zero {low : Rat} {value : Carrier} (positive : 0 < low)
    (below : le (selection.ofRat low) value) : lt zero value := by
  rw [← ofRat_zero]
  exact lt_of_lt_of_le ((ofRat_lt_iff _ _).mpr positive) below

/-- The interval fallback of `positiveOf` is sound for every value phrase. -/
private theorem rangePositive_holds {context : Ctx} {ty : Ty} (phrase : Phrase context (.val ty))
    (pure : Pure phrase) (regions : Regions context) (environment : Env base context)
    (holds : regions.Holds environment)
    (accepted : rangePositive (rangeOf phrase regions.box) = true) :
    PositiveHolds (.val ty) (phrase.eval base pure) environment := by
  intro scalar _
  cases known : rangeOf phrase regions.box with
  | none => rw [known] at accepted; cases accepted
  | some range =>
    rw [known] at accepted
    have positive : 0 < range.low := of_decide_eq_true accepted
    have bounds := rangeOf_sound phrase pure regions.box environment
      (regions.box_holds environment holds) range known
    exact above_zero positive ((scalar.bounds_iff range _).mp bounds).1

/-- Positivity reads only the value at the environment. -/
private theorem positiveHolds_of_eq {context : Ctx} {ty : Ty}
    {left right : Env base context → ty.denote base} {environment : Env base context}
    (same : left environment = right environment)
    (holds : PositiveHolds (.val ty) right environment) :
    PositiveHolds (.val ty) left environment := by
  intro scalar known
  rw [same]
  exact holds scalar known

/-- A nonnegative weight above zero, as `positiveOf` certifies it, is nonzero. -/
theorem PositiveHolds.nnreal_ne_zero {context : Ctx}
    {weight : Env base context → NNReal} {environment : Env base context}
    (holds : PositiveHolds (.val .nnreal) weight environment) :
    weight environment ≠ NNReal.zero :=
  (NNReal.zero_lt_iff_ne_zero _).mp (holds .nnreal rfl)

/-- A weight `positiveOf` accepts is positive in every environment the regions
describe. -/
@[trust_claim] theorem positiveOf_sound {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    ∀ (pure : Pure phrase) (regions : Regions context), positiveOf phrase regions = true →
      ∀ environment, regions.Holds environment →
        PositiveHolds judgment (phrase.eval base pure) environment := by
  induction phrase with
  | nnrat value =>
      intro _ _ accepted environment _ scalar known
      cases known
      simp only [positiveOf] at accepted
      change lt zero (selection.ofRat value.val)
      rw [← ofRat_zero]
      exact (ofRat_lt_iff _ _).mpr (of_decide_eq_true accepted)
  | real value =>
      intro _ _ accepted environment _ scalar known
      cases known
      simp only [positiveOf] at accepted
      change lt zero (selection.ofRat value)
      rw [← ofRat_zero]
      exact (ofRat_lt_iff _ _).mpr (of_decide_eq_true accepted)
  | unary op child childIH =>
      intro pure regions accepted environment holds
      cases op
      case positiveToNNReal =>
        intro scalar known
        cases known
        exact (child.eval base pure environment).property
      case toNNReal =>
        intro scalar known
        cases known
        simp only [positiveOf] at accepted
        have positive : lt zero (child.eval base pure environment) :=
          childIH pure regions accepted environment holds .real rfl
        change lt zero (NNReal.toReal (NNReal.ofReal (child.eval base pure environment)))
        rw [NNReal.toReal_ofReal (le_of_lt positive)]
        exact positive
      all_goals
        simp only [positiveOf] at accepted
        exact rangePositive_holds _ pure regions environment holds accepted
  | binary op left right leftIH rightIH =>
      intro pure regions accepted environment holds
      cases op
      case nnrealAdd =>
        intro scalar known
        cases known
        simp only [positiveOf, Bool.or_eq_true] at accepted
        apply (NNReal.zero_lt_iff_ne_zero _).mpr
        intro sumZero
        obtain ⟨leftZero, rightZero⟩ := NNReal.add_eq_zero_iff.mp sumZero
        cases accepted with
        | inl leftAccepted =>
          exact PositiveHolds.nnreal_ne_zero
            (leftIH (Pure.left pure) regions leftAccepted environment holds) leftZero
        | inr rightAccepted =>
          exact PositiveHolds.nnreal_ne_zero
            (rightIH (Pure.right pure) regions rightAccepted environment holds) rightZero
      case nnrealMul =>
        intro scalar known
        cases known
        simp only [positiveOf, Bool.and_eq_true] at accepted
        exact NNReal.mul_positive
          (leftIH (Pure.left pure) regions accepted.1 environment holds .nnreal rfl)
          (rightIH (Pure.right pure) regions accepted.2 environment holds .nnreal rfl)
      all_goals
        simp only [positiveOf] at accepted
        exact rangePositive_holds _ pure regions environment holds accepted
  | ite guard left right _ leftIH rightIH =>
      intro pure regions accepted environment holds
      simp only [positiveOf] at accepted
      have taken : ∀ decision : Bool, guard.eval base (Pure.left pure) environment = decision →
          (Phrase.ite guard left right).eval base pure environment =
            cond decision (left.eval base (Pure.left (Pure.right pure)) environment)
              (right.eval base (Pure.right (Pure.right pure)) environment) := by
        intro decision evaluated
        simp only [Phrase.eval, evaluated]
        cases decision <;> rfl
      cases decided : decideGuard guard regions with
      | some decision =>
        have evaluated := decideGuard_sound guard (Pure.left pure) regions decided environment holds
        rw [decided] at accepted
        cases decision
        · exact positiveHolds_of_eq (taken false evaluated)
            (rightIH (Pure.right (Pure.right pure)) regions accepted environment holds)
        · exact positiveHolds_of_eq (taken true evaluated)
            (leftIH (Pure.left (Pure.right pure)) regions accepted environment holds)
      | none =>
        rw [decided] at accepted
        simp only [Bool.and_eq_true] at accepted
        cases evaluated : guard.eval base (Pure.left pure) environment
        · exact positiveHolds_of_eq (taken false evaluated)
            (rightIH (Pure.right (Pure.right pure)) regions accepted.2 environment holds)
        · exact positiveHolds_of_eq (taken true evaluated)
            (leftIH (Pure.left (Pure.right pure)) regions accepted.1 environment holds)
  | _ =>
      intro pure regions accepted environment holds
      first
        | exact True.intro
        | (simp only [positiveOf] at accepted
           exact rangePositive_holds _ pure regions environment holds accepted)

/-- Whether a density value is positive at every point of a region, above
parameters the regions describe. A union is checked piece by piece, so each
piece reads its own guards. -/
def positiveOn {context : Ctx} {ty : Ty} (value : (context, ty) ⊢ ℝ≥0) :
    Region ty → Regions context → Bool
  | .union left right, regions => positiveOn value left regions && positiveOn value right regions
  | .empty, _ => true
  | region, regions => positiveOf value (.cons region regions)

/-- A density value `positiveOn` accepts is nonzero at every point of the
region, above every environment the regions describe. -/
@[trust_claim] theorem positiveOn_sound {context : Ctx} {ty : Ty} (value : (context, ty) ⊢ ℝ≥0)
    (pure : Pure value) (region : Region ty) (regions : Regions context)
    (accepted : positiveOn value region regions = true) (input : Env base context)
    (holds : regions.Holds input) (point : ty.denote base) (member : region.denote point) :
    value.eval base pure (point, input) ≠ NNReal.zero := by
  induction region with
  | union left right leftIH rightIH =>
      simp only [positiveOn, Bool.and_eq_true] at accepted
      cases member with
      | inl inLeft => exact leftIH _ _ accepted.1 _ inLeft
      | inr inRight => exact rightIH _ _ accepted.2 _ inRight
  | empty => exact absurd member id
  | _ =>
      simp only [positiveOn] at accepted
      exact PositiveHolds.nnreal_ne_zero
        (positiveOf_sound value pure _ accepted (point, input) ⟨member, holds⟩)

/-! ### Programs -/

/-- What a support analysis returns at each judgment: a region at code. -/
@[reducible] def SupportAt : Judgment → Type
  | .code _ ty => Region ty
  | _ => PUnit

/-- A support cover of a program, read from its syntax, with unions widened past
`budget` pieces, or nothing where the program leaves the fragment. -/
def supportOf (budget : Nat) : {context : Ctx} → {judgment : Judgment} →
    Phrase context judgment → Regions context → Option (SupportAt judgment)
  | _, _, .ret value, regions => some ((regionOf value regions).widen budget)
  | _, _, .realFn _ _, _ => some Region.whole
  | _, _, .prim _ _, _ => some Region.whole
  | _, _, .score _, _ => some Region.whole
  | _, _, .lift (result := result) source, regions =>
      @supportOf budget _ (.code .prob result) source regions
  | _, _, .normalize (result := result) source, regions =>
      @supportOf budget _ (.code .sfin result) source regions
  | _, _, .bind (right := right) (result := result) source continuation, regions =>
      match supportOf budget source regions with
      | some first => @supportOf budget _ (.code right result) continuation (.cons first regions)
      | none => none
  | _, _, .sumCases _ first second, regions =>
      match @supportOf budget _ _ first (.cons .whole regions),
        @supportOf budget _ _ second (.cons .whole regions) with
      | some left, some right => some ((Region.union left right).widen budget)
      | _, _ => none
  | _, _, _, _ => none

/-- What a cover says of a program: every interpretation, at every input the
regions describe, puts no mass outside it. -/
def SupportHolds {context : Ctx} : (judgment : Judgment) → Phrase context judgment →
    SupportAt judgment → Regions context → Prop
  | .code _ ty, code, region, regions =>
      ∀ (environment : FirstOrderContext context) (result : FirstOrder ty)
        (model : Interpretation environment result code) (input : Env base context),
        regions.Holds input → (⟦model⟧ input).AE (Region.denote region)
  | _, _, _, _ => True

/-- Normalization only rescales, so it is dominated by its source. -/
private theorem normalize_absolutelyContinuous {β : Type} {space : Space β}
    (measure : Measure space) (defined : Measure.IsNormalizable measure) :
    Measure.AbsolutelyContinuous (Measure.normalize measure defined) measure := by
  intro set measurable zero
  obtain ⟨mass, total⟩ := ENNReal.exists_finite_of_finite defined.finite.univ_finite
  rw [Measure.normalize_eq_of_total_eq measure defined total,
    Measure.smul_apply_measurable _ _ measurable, zero, ENNReal.mul_zero]

/-- The cover read off a program holds of every interpretation at every input
the regions describe. -/
@[trust_claim] theorem supportOf_sound (budget : Nat) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    ∀ (regions : Regions context) (region : SupportAt judgment),
      supportOf budget phrase regions = some region →
        SupportHolds judgment phrase region regions := by
  induction phrase with
  | ret value =>
      intro regions region found environment result model input holds
      simp only [supportOf, Option.some.injEq] at found
      subst found
      obtain ⟨pure, measurable, kernel⟩ := model.derivation
      have member := Region.widen_sound budget _ _
        (regionOf_sound value pure regions input holds)
      change model.meaning.kernel input (Set.complement _) = ENNReal.zero
      rw [kernel]
      exact Measure.dirac_apply_of_not_mem _ _
        (result.space.complement (Region.measurable result _)) fun outside => outside member
  | realFn function argument =>
      intro _ _ found _ _ _ _ _
      simp only [supportOf, Option.some.injEq] at found
      subst found
      exact Measure.ae_of_forall fun _ => True.intro
  | prim primitive arguments =>
      intro _ _ found _ _ _ _ _
      simp only [supportOf, Option.some.injEq] at found
      subst found
      exact Measure.ae_of_forall fun _ => True.intro
  | score weight =>
      intro _ _ found _ _ _ _ _
      simp only [supportOf, Option.some.injEq] at found
      subst found
      exact Measure.ae_of_forall fun _ => True.intro
  | lift source sourceIH =>
      intro regions region found environment result model input holds
      simp only [supportOf] at found
      obtain ⟨sourceMeaning, sourceDerivation, kernel⟩ := model.derivation
      change model.meaning.kernel input |>.AE _
      rw [kernel]
      exact sourceIH regions region found environment result ⟨sourceMeaning, sourceDerivation⟩
        input holds
  | normalize source sourceIH =>
      intro regions region found environment result model input holds
      simp only [supportOf] at found
      obtain ⟨sourceMeaning, sourceDerivation, ready, kernel⟩ := model.derivation
      change model.meaning.kernel input |>.AE _
      rw [kernel, Meaning.normalize_apply]
      exact Measure.AbsolutelyContinuous.ae (normalize_absolutelyContinuous _ _)
        (sourceIH regions region found environment result ⟨sourceMeaning, sourceDerivation⟩
          input holds)
  | bind source continuation sourceIH continuationIH =>
      intro regions region found environment result model input holds
      cases sourceFound : supportOf budget source regions with
      | none => simp only [supportOf, sourceFound] at found; cases found
      | some first =>
        simp only [supportOf, sourceFound] at found
        obtain ⟨firstType, sourceMeaning, continuationMeaning, sourceDerivation,
          continuationDerivation, kernel⟩ := model.derivation
        have sourceCovers := sourceIH regions first sourceFound environment firstType
          ⟨sourceMeaning, sourceDerivation⟩ input holds
        have outside := result.space.complement (Region.measurable result region)
        change model.meaning.kernel input (Set.complement _) = ENNReal.zero
        rw [kernel, Meaning.bind_apply, Measure.bind_apply _ _ outside]
        apply lintegral_eq_zero_of_ae_zero
        apply Measure.AE.mono sourceCovers
        intro value member
        exact continuationIH (.cons first regions) region found _ result
          ⟨continuationMeaning, continuationDerivation⟩ (value, input) ⟨member, holds⟩
  | sumCases scrutinee first second _ firstIH secondIH =>
      intro regions region found environment result model input holds
      cases firstFound : supportOf budget first (.cons .whole regions) with
      | none => simp only [supportOf, firstFound] at found; cases found
      | some left =>
        cases secondFound : supportOf budget second (.cons .whole regions) with
        | none => simp only [supportOf, firstFound, secondFound] at found; cases found
        | some right =>
          simp only [supportOf, firstFound, secondFound, Option.some.injEq] at found
          subst found
          obtain ⟨leftType, rightType, pure, measurable, firstMeaning, secondMeaning,
            firstDerivation, secondDerivation, kernel⟩ := model.derivation
          change model.meaning.kernel input |>.AE _
          rw [kernel, Meaning.sumCases_apply]
          cases scrutinee.eval base pure input with
          | inl value =>
            exact Measure.AE.mono (firstIH _ left firstFound _ result
                ⟨firstMeaning, firstDerivation⟩ (value, input) ⟨True.intro, holds⟩)
              fun point member => Region.widen_sound budget _ point (Or.inl member)
          | inr value =>
            exact Measure.AE.mono (secondIH _ right secondFound _ result
                ⟨secondMeaning, secondDerivation⟩ (value, input) ⟨True.intro, holds⟩)
              fun point member => Region.widen_sound budget _ point (Or.inr member)
  | _ =>
      intro regions region found
      first
        | exact True.intro
        | (simp [supportOf] at found)

/-- A cover `supportOf` finds is a support cover of every interpretation. -/
@[trust_claim] theorem supportOf_cover {context : Ctx} {grade : Grade} {ty : Ty}
    {code : Code context grade ty} {budget : Nat} {regions : Regions context} {region : Region ty}
    (found : supportOf budget code regions = some region) {environment : FirstOrderContext context}
    {result : FirstOrder ty} (model : Interpretation environment result code)
    (input : Env base context) (holds : regions.Holds input) :
    SupportCover (⟦model⟧ input) region.denote :=
  ⟨Region.measurable result region,
    supportOf_sound budget code regions region found environment result model input holds⟩

/-! ### Charged regions -/

/-- A likelihood `positiveOn` accepts over a region the prior charges at every
input is evidence that conditioning leaves positive mass. The region is read
knowing nothing of the inputs, so it serves every input. -/
@[trust_claim] def ChargedRegion.ofPositive {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty} {prior : context ⊢ Prob ty}
    {priorInterpretation : HigherOrder.FirstOrderInterpretation environment result prior}
    {likelihood : (context, ty) ⊢ ℝ≥0} {pure : Pure likelihood} (region : Region ty)
    (accepted : positiveOn likelihood region (Regions.unknown context) = true)
    (charged : ∀ input, ENNReal.lt ENNReal.zero (priorInterpretation.kernel input region.denote)) :
    ChargedRegion priorInterpretation likelihood pure where
  region := fun _ => region.denote
  charged := charged
  positive := fun input sampled member =>
    (NNReal.zero_lt_iff_ne_zero _).mpr (positiveOn_sound likelihood pure region _ accepted input
      (Regions.unknown_holds context input) sampled member)

end RePPL.Ag.Continuous
