module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Density.Range
public import RePPL.Inference.Density.Likelihood
public import Probability.Measure.Integral.Density.Support
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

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

`PositiveOn.absolutelyContinuous` joins the first two through Probability's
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
  continuation's region under the source's region, a promotion keeps the
  source's cover, and a case split joins its branches. Any other construct,
  such as a fixed point or a bind over `normalizeTotal`, leaves no cover.

Each analysis is a function on syntax with one soundness theorem
(`regionOf_sound`, `positiveOn_sound`, `supportOf_sound`), so a certificate at
a particular program is that theorem and a computation. A union longer than
the analysis budget is widened to its enclosing interval, or to the whole type,
so a cover never grows past the budget and stays sound.
-/

set_option autoImplicit false

namespace RePPL.Inference.Density.Support

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Scalar Ch.Carrier.Space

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
  exact Measure.restrict_absolutelyContinuous_withDensity measurable (Measure.ae_of_forall positive)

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
  have same : Set.inter region region = region := Set.ext fun _ =>
    ⟨fun member => member.1, fun member => ⟨member, member⟩⟩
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

/-- The scalar types, each read as a real: a real at any domain. -/
inductive Scalar : Ty → Type where
  | real (domain : Domain) : Scalar (.real domain)

namespace Scalar

/-- A scalar value as the real it names. -/
def read : {ty : Ty} → Scalar ty → ty.denote base → Carrier
  | _, .real _, value => value.val

/-- The same scalar observation on its canonical higher-order carrier. -/
def readLaw : {ty : Ty} → Scalar ty → (Meaning.Space.Types.space ty).Carrier → Carrier
  | _, .real _, value => value.val

/-- A scalar's carrier observation agrees with its concrete reading. -/
theorem readLaw_toAtomic {ty : Ty} (scalar : Scalar ty) (result : FirstOrder ty)
    (value : (Meaning.Space.Types.space ty).Carrier) :
    scalar.readLaw value = scalar.read (Meaning.Space.Comparison.toAtomic result value) := by
  cases scalar <;> rfl

/-- The scalar reading of a type, where it has one. -/
def of? : (ty : Ty) → Option (Scalar ty)
  | .real domain => some (.real domain)
  | _ => none

theorem read_measurable :
    {ty : Ty} →
      (scalar : Scalar ty) →
      (result : FirstOrder ty) →
      MeasurableMap result.space borel scalar.read
  | _, .real domain, _ => real_inclusion_measurable domain

/-- An interval bounds a scalar value exactly when it holds its reading. -/
theorem bounds_iff :
    {ty : Ty} →
      (scalar : Scalar ty) →
      (range : Range.Interval.Range) →
      (value : ty.denote base) →
      (range.Bounds ty value ↔ range.Holds (scalar.read value))
  | _, .real _, _, _ => Iff.rfl

/-- A scalar type is first-order. -/
theorem firstOrder : {ty : Ty} → Scalar ty → FirstOrder ty
  | _, .real domain => .real domain

/-- The scalar observation is measurable on the carrier's induced measurable
space. -/
theorem readLaw_measurable {ty : Ty} (scalar : Scalar ty) :
    MeasurableMap (Probability.QuasiBorel.Space.toMeasurable (Meaning.Space.Types.space ty)) borel
      scalar.readLaw := by
  have equal : scalar.readLaw =
      fun value => scalar.read (Meaning.Space.Comparison.toAtomic scalar.firstOrder value) :=
    funext (scalar.readLaw_toAtomic scalar.firstOrder)
  intro set measurable
  rw [equal]
  exact MeasurableMap.comp (scalar.read_measurable scalar.firstOrder)
    (Meaning.FirstOrder.Values.toAtomic_measurable scalar.firstOrder) measurable

/-- An interval bounds a scalar carrier value exactly when it holds its
observation. -/
theorem lawBounds_iff :
    {ty : Ty} →
      (scalar : Scalar ty) →
      (range : Range.Interval.Range) →
      (value : (Meaning.Space.Types.space ty).Carrier) →
      (range.LawBounds ty value ↔ range.Holds (scalar.readLaw value))
  | _, .real _, _, _ => Iff.rfl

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

theorem below_le :
    (bound : Bound) →
      {low : Rat} →
      bound.value? = some low →
      {value : Carrier} →
      bound.Below value →
      le (selection.ofRat low) value
  | .closed _, _, known, _, below => by cases known; exact below
  | .strict _, _, known, _, below => by cases known; exact le_of_lt below

theorem above_le :
    (bound : Bound) →
      {high : Rat} →
      bound.value? = some high →
      {value : Carrier} →
      bound.Above value →
      le value (selection.ofRat high)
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
  | _, .atoms scalar points =>
      fun value => ∃ point, point ∈ points ∧ scalar.read value = selection.ofRat point
  | _, .interval scalar low high =>
      fun value => low.Below (scalar.read value) ∧ high.Above (scalar.read value)
  | _, .pair left right => fun value => left.denote value.1 ∧ right.denote value.2
  | _, .union left right => Set.union left.denote right.denote

/-- Membership in an existing region at any higher-order carrier. -/
def lawDenote : {ty : Ty} → Region ty → (Meaning.Space.Types.space ty).Carrier → Prop
  | _, .whole, _ => True
  | _, .empty, _ => False
  | _, .atoms scalar points, value =>
      ∃ point, point ∈ points ∧ scalar.readLaw value = selection.ofRat point
  | _, .interval scalar low high, value =>
      low.Below (scalar.readLaw value) ∧ high.Above (scalar.readLaw value)
  | _, .pair left right, value => left.lawDenote value.1 ∧ right.lawDenote value.2
  | _, .union left right, value => left.lawDenote value ∨ right.lawDenote value

/-- At first-order endpoints semantic membership is the existing region. -/
theorem lawDenote_toAtomic :
    {ty : Ty} →
      (region : Region ty) →
      (result : FirstOrder ty) →
      (value : (Meaning.Space.Types.space ty).Carrier) →
      (region.lawDenote value ↔ region.denote (Meaning.Space.Comparison.toAtomic result value))
  | _, .whole, _, _ => Iff.rfl
  | _, .empty, _, _ => Iff.rfl
  | _, .atoms scalar points, result, value => by
      simp only [lawDenote, denote, Scalar.readLaw_toAtomic scalar result value]
  | _, .interval scalar low high, result, value => by
      simp only [lawDenote, denote, Scalar.readLaw_toAtomic scalar result value]
  | _, .pair left right, result, value =>
      and_congr (left.lawDenote_toAtomic result.product_left value.1)
        (right.lawDenote_toAtomic result.product_right value.2)
  | _, .union left right, result, value =>
      or_congr (left.lawDenote_toAtomic result value) (right.lawDenote_toAtomic result value)

/-- Carrying a concrete endpoint into its law carrier preserves membership. -/
theorem lawDenote_ofAtomic {ty : Ty} (region : Region ty) (result : FirstOrder ty)
    (value : ty.denote base) :
    region.lawDenote (Meaning.Space.Comparison.ofAtomic result value) ↔ region.denote value := by
  rw [region.lawDenote_toAtomic result, Meaning.Space.Comparison.toAtomic_ofAtomic]

/-- The number of pieces a union joins. -/
def pieces : {ty : Ty} → Region ty → Nat
  | _, .union left right => left.pieces + right.pieces
  | _, _ => 1

/-- The closed rational interval enclosing an interval region or a union of
them, where one exists. -/
def range? : {ty : Ty} → Region ty → Option Range.Interval.Range
  | _, .interval _ low high =>
      do
        let lower ← low.value?
        let upper ← high.value?
        pure ⟨lower, upper⟩
  | _, .union left right =>
      do
        let leftRange ← left.range?
        let rightRange ← right.range?
        pure (leftRange.hull rightRange)
  | _, _ => none

private theorem atoms_measurable {β : Type} {source : Space β} {read : β → Carrier}
    (measurable : MeasurableMap source borel read) :
    (points : List Rat) →
      source.Measurable (fun value => ∃ point, point ∈ points ∧ read value = selection.ofRat point)
  | [] => by
      have none : (fun value : β =>
            ∃ point, point ∈ ([] : List Rat) ∧ read value = selection.ofRat point) = Set.empty :=
        Set.ext fun _ => ⟨fun ⟨_, member, _⟩ => (nomatch member), fun absurd => (nomatch absurd)⟩
      rw [none]
      exact source.empty
  | point :: rest => by
      have split : (fun value : β =>
            ∃ other, other ∈ point :: rest ∧ read value = selection.ofRat other) =
          Set.union (fun value => read value = selection.ofRat point)
            (fun value => ∃ other, other ∈ rest ∧ read value = selection.ofRat other) :=
        Set.ext fun _ =>
          ⟨fun ⟨other, member, equal⟩ => by
              cases member with
              | head => exact Or.inl equal
              | tail _ inner => exact Or.inr ⟨other, inner, equal⟩,
            fun found =>
              found.elim (fun equal => ⟨point, List.Mem.head _, equal⟩)
                (fun ⟨other, inner, equal⟩ => ⟨other, List.Mem.tail _ inner, equal⟩)⟩
      rw [split]
      exact source.union (measurable_eq measurable (MeasurableMap.constant source borel _))
        (atoms_measurable measurable rest)

/-- Every region of a first-order type denotes a measurable set. -/
theorem measurable :
    {ty : Ty} →
      (result : FirstOrder ty) →
      (region : Region ty) →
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
theorem range?_sound :
    {ty : Ty} →
      (region : Region ty) →
      {range : Range.Interval.Range} →
      region.range? = some range →
      (value : ty.denote base) →
      region.denote value →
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
                  exact Range.Interval.Range.Bounds.widen
                    (Range.Interval.Range.within_hull_left _ _) _ _
                    (left.range?_sound leftKnown value inLeft)
              | inr inRight =>
                  exact Range.Interval.Range.Bounds.widen
                    (Range.Interval.Range.within_hull_right _ _) _ _
                    (right.range?_sound rightKnown value inRight)
  | _, .whole, _, known, _, _ => by simp [range?] at known
  | _, .empty, _, known, _, _ => by simp [range?] at known
  | _, .atoms _ _, _, known, _, _ => by simp [range?] at known
  | _, .pair _ _, _, known, _, _ => by simp [range?] at known

/-- A region of at most `budget` pieces, or its enclosing interval, or the
whole type. Widening only enlarges the set, so a widened cover stays a cover. -/
def widen {ty : Ty} (budget : Nat) (region : Region ty) : Region ty :=
  if region.pieces ≤ budget then region
  else
    match region.range?, Scalar.of? ty with
    | some range, some scalar => .interval scalar (.closed range.low) (.closed range.high)
    | _, _ => .whole

/-- The measurable space a type's quasi-Borel carrier induces. -/
noncomputable abbrev lawSpace (ty : Ty) : Space (Meaning.Space.Types.space ty).Carrier :=
  Probability.QuasiBorel.Space.toMeasurable (Meaning.Space.Types.space ty)

/-- Every region is a measurable set of its type's carrier, at every type:
scalar pieces read measurably, and pairs read through the product's
projections. -/
theorem lawMeasurable : {ty : Ty} → (region : Region ty) → (lawSpace ty).Measurable region.lawDenote
  | ty, .whole => (lawSpace ty).univ
  | ty, .empty => (lawSpace ty).empty
  | _, .atoms scalar points => atoms_measurable scalar.readLaw_measurable points
  | ty, .interval scalar low high =>
      (lawSpace ty).inter (low.below_measurable scalar.readLaw_measurable)
        (high.above_measurable scalar.readLaw_measurable)
  | .product leftTy rightTy, .pair left right =>
      (lawSpace (.product leftTy rightTy)).inter
        ((Probability.QuasiBorel.Space.first (Meaning.Space.Types.space leftTy)
            (Meaning.Space.Types.space rightTy)).toMeasurable
          (@lawMeasurable leftTy left))
        ((Probability.QuasiBorel.Space.second (Meaning.Space.Types.space leftTy)
            (Meaning.Space.Types.space rightTy)).toMeasurable
          (@lawMeasurable rightTy right))
  | ty, .union left right => (lawSpace ty).union (@lawMeasurable ty left) (@lawMeasurable ty right)

/-- The enclosing interval bounds every carrier value of the region. -/
theorem range?_law_sound :
    {ty : Ty} →
      (region : Region ty) →
      {range : Range.Interval.Range} →
      region.range? = some range →
      (value : (Meaning.Space.Types.space ty).Carrier) →
      region.lawDenote value →
      range.LawBounds ty value
  | _, .interval scalar low high, range, known, value, member => by
      cases lowKnown : low.value? with
      | none => simp [range?, lowKnown] at known
      | some lower =>
          cases highKnown : high.value? with
          | none => simp [range?, lowKnown, highKnown] at known
          | some upper =>
              simp [range?, lowKnown, highKnown] at known
              subst known
              exact (scalar.lawBounds_iff _ value).mpr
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
                  exact Range.Interval.Range.LawBounds.widen
                    (Range.Interval.Range.within_hull_left _ _) _ _
                    (left.range?_law_sound leftKnown value inLeft)
              | inr inRight =>
                  exact Range.Interval.Range.LawBounds.widen
                    (Range.Interval.Range.within_hull_right _ _) _ _
                    (right.range?_law_sound rightKnown value inRight)
  | _, .whole, _, known, _, _ => by simp [range?] at known
  | _, .empty, _, known, _, _ => by simp [range?] at known
  | _, .atoms _ _, _, known, _, _ => by simp [range?] at known
  | _, .pair _ _, _, known, _, _ => by simp [range?] at known

theorem widen_law_sound {ty : Ty} (budget : Nat) (region : Region ty)
    (value : (Meaning.Space.Types.space ty).Carrier) (member : region.lawDenote value) :
    (region.widen budget).lawDenote value := by
  unfold widen
  split
  · exact member
  · split
    · rename_i range scalar known scalarKnown
      exact (scalar.lawBounds_iff range value).mp (region.range?_law_sound known value member)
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

/-- The regions describe an environment of arbitrary higher-order values. -/
def LawHolds :
    {context : Ctx} → Regions context → (Meaning.Space.Types.environment context).Carrier → Prop
  | [], .nil, _ => True
  | _ :: _, .cons region rest, input => region.lawDenote input.1 ∧ rest.LawHolds input.2

/-- The semantic environment predicate specializes to every concrete input. -/
theorem lawHolds_ofAtomic :
    {context : Ctx} →
      (regions : Regions context) →
      (environment : FirstOrderContext context) →
      (input : Env base context) →
      (regions.LawHolds (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment input) ↔
        regions.Holds input)
  | [], .nil, _, _ => Iff.rfl
  | _ :: _, .cons region rest, environment, input =>
      and_congr (region.lawDenote_ofAtomic environment.1 input.1)
        (rest.lawHolds_ofAtomic environment.2 input.2)

theorem unknown_holds :
    (context : Ctx) → (environment : Env base context) → (unknown context).Holds environment
  | [], _ => True.intro
  | _ :: context, environment => ⟨True.intro, unknown_holds context environment.2⟩

/-- The region of one variable. -/
def get : {context : Ctx} → {ty : Ty} → Regions context → Var context ty → Region ty
  | _, _, .cons region _, .head => region
  | _, _, .cons _ rest, .tail boundVar => rest.get boundVar

theorem get_sound :
    {context : Ctx} →
      {ty : Ty} →
      (regions : Regions context) →
      (boundVar : Var context ty) →
      (environment : Env base context) →
      regions.Holds environment →
      (regions.get boundVar).denote (boundVar.get base environment)
  | _, _, .cons _ _, .head, _, holds => holds.1
  | _, _, .cons _ rest, .tail boundVar, environment, holds =>
      get_sound rest boundVar environment.2 holds.2

/-- The intervals `rangeOf` reads: each variable's enclosing interval. -/
def box : {context : Ctx} → Regions context → Range.Interval.Box context
  | [], .nil => .nil
  | _ :: _, .cons region rest => .cons region.range? rest.box

theorem box_holds :
    {context : Ctx} →
      (regions : Regions context) →
      (environment : Env base context) →
      regions.Holds environment →
      regions.box.Holds environment
  | [], .nil, _, _ => True.intro
  | _ :: _, .cons region rest, environment, holds =>
      ⟨fun _ known => region.range?_sound known environment.1 holds.1,
        box_holds rest environment.2 holds.2⟩

theorem get_law_sound :
    {context : Ctx} →
      {ty : Ty} →
      (regions : Regions context) →
      (boundVar : Var context ty) →
      (input : (Meaning.Space.Types.environment context).Carrier) →
      regions.LawHolds input →
      (regions.get boundVar).lawDenote (Meaning.Space.Types.lookup boundVar input)
  | _, _, .cons _ _, .head, _, holds => holds.1
  | _, _, .cons _ rest, .tail boundVar, input, holds => get_law_sound rest boundVar input.2 holds.2

theorem box_lawHolds :
    {context : Ctx} →
      (regions : Regions context) →
      (input : (Meaning.Space.Types.environment context).Carrier) →
      regions.LawHolds input →
      regions.box.LawHolds input
  | [], .nil, _, _ => True.intro
  | _ :: _, .cons region rest, input, holds =>
      ⟨fun _ known => region.range?_law_sound known input.1 holds.1,
        box_lawHolds rest input.2 holds.2⟩

end Regions

/-! ### Values -/

/-- What an analysis returns at each judgment: a region at a value. -/
@[reducible] def RegionAt : Judgment → Type
  | .val ty => Region ty
  | _ => PUnit

/-- The region an interval gives a scalar type, or the whole type. -/
def rangeRegion (ty : Ty) : Option Range.Interval.Range → Region ty
  | some range =>
      match Scalar.of? ty with
      | some scalar => .interval scalar (.closed range.low) (.closed range.high)
      | none => .whole
  | none => .whole

theorem rangeRegion_sound {ty : Ty} {found : Option Range.Interval.Range} {value : ty.denote base}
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
def regionOf :
    {context : Ctx} →
      {judgment : Judgment} →
      Phrase context judgment →
      Regions context →
      RegionAt judgment
  | _, _, .var boundVar, regions => regions.get boundVar
  | _, _, .ite _ left right, regions =>
      Region.union (regionOf left regions) (regionOf right regions)
  | _, _, .pair left right, regions => Region.pair (regionOf left regions) (regionOf right regions)
  | _, .val ty, phrase, regions => rangeRegion ty (Range.Interval.rangeOf phrase regions.box)
  | _, .code _ _, _, _ => PUnit.unit
  | _, .args _, _, _ => PUnit.unit

/-- What a region says of a phrase's denotation at one environment. -/
def RegionHolds {context : Ctx} :
    (judgment : Judgment) → RegionAt judgment → JDen base context judgment → Env base context → Prop
  | .val _, region, denotation, environment => region.denote (denotation environment)
  | _, _, _, _ => True

/-- The interval fallback is sound for every value phrase. -/
private theorem rangeRegion_holds {context : Ctx} {ty : Ty} (phrase : Phrase context (.val ty))
    (pure : Pure phrase) (regions : Regions context) (environment : Env base context)
    (holds : regions.Holds environment) :
    (rangeRegion ty (Range.Interval.rangeOf phrase regions.box)).denote
      (phrase.eval base pure environment) :=
  rangeRegion_sound fun range known =>
    Range.Interval.rangeOf_sound phrase pure regions.box environment
      (regions.box_holds environment holds) range known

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
      simp only [regionOf, phrase_eval]
      exact regions.get_sound boundVar environment holds
  | ite condition left right _ leftIH rightIH =>
      intro pure regions environment holds
      unfold RegionHolds
      simp only [regionOf, phrase_eval]
      split
      · exact Or.inl (leftIH (Pure.left (Pure.right pure)) regions environment holds)
      · exact Or.inr (rightIH (Pure.right (Pure.right pure)) regions environment holds)
  | pair left right leftIH rightIH =>
      intro pure regions environment holds
      simp only [phrase_eval]
      exact ⟨leftIH (Pure.left pure) regions environment holds,
        rightIH (Pure.right pure) regions environment holds⟩
  | _ =>
      intro pure regions environment holds
      first
        | exact True.intro
        | exact rangeRegion_holds _ pure regions environment holds

theorem rangeRegion_law_sound {ty : Ty} {found : Option Range.Interval.Range}
    {value : (Meaning.Space.Types.space ty).Carrier}
    (holds : ∀ range, found = some range → range.LawBounds ty value) :
    (rangeRegion ty found).lawDenote value := by
  unfold rangeRegion
  split
  · rename_i range
    split
    · rename_i scalar _
      exact (scalar.lawBounds_iff range value).mp (holds range rfl)
    · exact True.intro
  · exact True.intro

/-- What a region says of a phrase's meaning at one higher-order value. -/
def RegionLawHolds :
    (judgment : Judgment) →
      RegionAt judgment →
      (Meaning.Space.Values.judgmentSpace judgment).Carrier →
      Prop
  | .val _, region, value => region.lawDenote value
  | _, _, _ => True

/-- The region read off a value holds of its meaning at every point of a
region where the value is safe and the regions hold. The value need not be
pure, and neither it nor the environment need be first-order. -/
@[trust_claim] theorem regionOf_law_sound {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    ∀ (domain : Meaning.Safe.Region context) (safe : Meaning.Safe phrase domain)
      (regions : Regions context) (point : domain.space.Carrier),
      regions.LawHolds point.val →
        RegionLawHolds judgment (regionOf phrase regions)
          (Meaning.Safe.meaningOn phrase domain safe point) := by
  induction phrase with
  | var boundVar =>
      intro _ _ regions point holds
      exact (congrArg (RegionLawHolds _ (regionOf (Phrase.var boundVar) regions))
          (Meaning.Safe.varOn_apply boundVar _ point)).mpr
        (regions.get_law_sound boundVar point.val holds)
  | ite condition left right _ leftIH rightIH =>
      intro domain safe regions point holds
      cases tagged : Meaning.Safe.meaningOn condition domain safe.ite_condition point
      · have read : Meaning.Safe.meaningOn (Phrase.ite condition left right) domain safe point =
            Meaning.Safe.meaningOn right _ safe.ite_second
              ⟨point.val, point.property,
                fun inside => Bool.false_ne_true (tagged.symm.trans inside)⟩ :=
          Meaning.Safe.Region.iteOn_false condition left right safe safe.ite_condition
            safe.ite_second point tagged
        rw [read]
        exact Or.inr (rightIH _ safe.ite_second regions _ holds)
      · have read : Meaning.Safe.meaningOn (Phrase.ite condition left right) domain safe point =
            Meaning.Safe.meaningOn left _ safe.ite_first ⟨point.val, point.property, tagged⟩ :=
          Meaning.Safe.Region.iteOn_true condition left right safe safe.ite_condition safe.ite_first
            point tagged
        rw [read]
        exact Or.inl (leftIH _ safe.ite_first regions _ holds)
  | pair left right leftIH rightIH =>
      intro domain safe regions point holds
      exact (congrArg (RegionLawHolds _ (regionOf (Phrase.pair left right) regions))
          (Meaning.Safe.pairOn_apply left right safe safe.pair_first safe.pair_second point)).mpr
        ⟨leftIH domain safe.pair_first regions point holds,
          rightIH domain safe.pair_second regions point holds⟩
  | _ =>
      intro domain safe regions point holds
      first
        | exact True.intro
        | exact rangeRegion_law_sound fun range known =>
            Range.Interval.rangeOf_lawOn_sound _ domain safe regions.box point
              (regions.box_lawHolds point.val holds) range known

/-! ### Positivity -/

/-- Whether a binary operation is the strict comparison of reals. -/
def strictLess : {left right result : Ty} → BinaryOp left right result → Bool
  | _, _, _, .lt _ => true
  | _, _, _, _ => false

/-- Separated intervals decide a strict comparison. -/
def compareRanges : Option Range.Interval.Range → Option Range.Interval.Range → Option Bool
  | some left, some right =>
      if left.high < right.low then some true
      else if right.high ≤ left.low then some false
      else none
  | _, _ => none

/-- A Boolean guard the regions decide: a literal, or a strict comparison of
two reals whose intervals do not overlap. -/
def decideGuard :
    {context : Ctx} →
      {judgment : Judgment} →
      Phrase context judgment →
      Regions context →
      Option Bool
  | _, _, .literal form value, _ => form.bool? value
  | _, _, .binary op left right, regions =>
      if strictLess op then
        compareRanges (Range.Interval.rangeOf left regions.box)
          (Range.Interval.rangeOf right regions.box)
      else none
  | _, _, _, _ => none

/-- A decided guard evaluates to its decision in every environment the regions
describe. -/
@[trust_claim] theorem decideGuard_sound {context : Ctx} (guard : context ⊢ 𝔹) (pure : Pure guard)
    (regions : Regions context) {decision : Bool}
    (decided : decideGuard guard regions = some decision) (environment : Env base context)
    (holds : regions.Holds environment) : guard.eval base pure environment = decision := by
  have box := regions.box_holds environment holds
  cases guard with
  | literal form value =>
      cases form with
      | bool =>
          simp only [decideGuard, LiteralForm.bool?, Option.some.injEq] at decided
          subst decided
          simp only [phrase_eval]
          rfl
      | _ => simp [decideGuard, LiteralForm.bool?] at decided
  | binary op left right =>
      cases op
      case lt domain =>
        simp only [decideGuard, strictLess, ite_true] at decided
        change compareRanges (Range.Interval.rangeOf left regions.box) (Range.Interval.rangeOf right regions.box) =
          some decision at decided
        cases leftKnown : Range.Interval.rangeOf left regions.box with
        | none => rw [leftKnown] at decided; cases decided
        | some leftRange =>
          cases rightKnown : Range.Interval.rangeOf right regions.box with
          | none => rw [leftKnown, rightKnown] at decided; cases decided
          | some rightRange =>
            rw [leftKnown, rightKnown] at decided
            have leftHolds : leftRange.Holds (left.eval base (Pure.left pure) environment).val :=
              Range.Interval.rangeOf_sound left (Pure.left pure) regions.box environment box leftRange leftKnown
            have rightHolds : rightRange.Holds (right.eval base (Pure.right pure) environment).val :=
              Range.Interval.rangeOf_sound right (Pure.right pure) regions.box environment box rightRange
                rightKnown
            simp only [phrase_eval, BinaryOp.eval]
            change boolIndicator
              (fun value => lt value (right.eval base (Pure.right pure) environment).val)
              (left.eval base (Pure.left pure) environment).val = decision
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
def PositiveHolds {context : Ctx} :
    (judgment : Judgment) → JDen base context judgment → Env base context → Prop
  | .val ty, denotation, environment =>
      ∀ scalar, Scalar.of? ty = some scalar → lt zero (scalar.read (denotation environment))
  | _, _, _ => True

/-- Whether an interval lies above zero. -/
def rangePositive : Option Range.Interval.Range → Bool
  | some range => decide (0 < range.low)
  | none => false

/-- Whether a value is positive at every environment the regions describe,
read from its shape. -/
def positiveOf :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Regions context → Bool
  | _, _, .literal form value, _ => (form.rat? value).any (decide <| 0 < ·)
  | _, _, .unary (.widen (d := d) (e := e) inclusion) child, regions =>
      if d = .positive ∧ e = .nonneg then true
      else rangePositive (Range.Interval.rangeOf (.unary (.widen inclusion) child) regions.box)
  | _, _, .unary .clamp child, regions => positiveOf child regions
  | _, _, .binary (.add (d := d) (e := e) (r := r) row) left right, regions =>
      if d = .nonneg ∧ e = .nonneg ∧ r = .nonneg then
        positiveOf left regions || positiveOf right regions
      else rangePositive (Range.Interval.rangeOf (.binary (.add row) left right) regions.box)
  | _, _, .binary (.mul (d := d) (e := e) (r := r) row) left right, regions =>
      if d = .nonneg ∧ e = .nonneg ∧ r = .nonneg then
        positiveOf left regions && positiveOf right regions
      else rangePositive (Range.Interval.rangeOf (.binary (.mul row) left right) regions.box)
  | _, _, .ite guard left right, regions =>
      match decideGuard guard regions with
      | some true => positiveOf left regions
      | some false => positiveOf right regions
      | none => positiveOf left regions && positiveOf right regions
  | _, .val _, phrase, regions => rangePositive (Range.Interval.rangeOf phrase regions.box)
  | _, _, _, _ => false

private theorem above_zero {low : Rat} {value : Carrier} (positive : 0 < low)
    (below : le (selection.ofRat low) value) : lt zero value := by
  rw [← ofRat_zero]
  exact lt_of_lt_of_le ((ofRat_lt_iff _ _).mpr positive) below

/-- The interval fallback of `positiveOf` is sound for every value phrase. -/
private theorem rangePositive_holds {context : Ctx} {ty : Ty} (phrase : Phrase context (.val ty))
    (pure : Pure phrase) (regions : Regions context) (environment : Env base context)
    (holds : regions.Holds environment)
    (accepted : rangePositive (Range.Interval.rangeOf phrase regions.box) = true) :
    PositiveHolds (.val ty) (phrase.eval base pure) environment := by
  intro scalar _
  cases known : Range.Interval.rangeOf phrase regions.box with
  | none => rw [known] at accepted; cases accepted
  | some range =>
      rw [known] at accepted
      have positive : 0 < range.low := of_decide_eq_true accepted
      have bounds := Range.Interval.rangeOf_sound phrase pure regions.box environment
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
theorem PositiveHolds.nnreal_ne_zero {context : Ctx} {weight : Env base context → NNReal}
    {environment : Env base context}
    (holds : PositiveHolds (.val (.real .nonneg)) weight environment) :
    weight environment ≠ NNReal.zero :=
  (NNReal.zero_lt_iff_ne_zero _).mp (holds (.real .nonneg) rfl)

/-- A weight `positiveOf` accepts is positive in every environment the regions
describe. -/
@[trust_claim] theorem positiveOf_sound {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    ∀ (pure : Pure phrase) (regions : Regions context),
      positiveOf phrase regions = true →
        ∀ environment,
          regions.Holds environment →
            PositiveHolds judgment (phrase.eval base pure) environment := by
  induction phrase with
  | literal form value =>
      intro pure regions accepted environment holds
      apply rangePositive_holds _ pure regions environment holds
      cases form <;> exact accepted
  | unary op child childIH =>
      intro pure regions accepted environment holds
      cases op
      case widen source target inclusion =>
        by_cases shape : source = .positive ∧ target = .nonneg
        · obtain ⟨rfl, rfl⟩ := shape
          intro scalar known
          cases known
          simp only [Scalar.read, phrase_eval, UnaryOp.eval]
          change lt zero (child.eval base pure environment).val
          exact (child.eval base pure environment).property
        · simp only [positiveOf, shape, ite_false] at accepted
          exact rangePositive_holds _ pure regions environment holds accepted
      case clamp =>
        intro scalar known
        cases known
        simp only [positiveOf] at accepted
        have positive : lt zero (child.eval base pure environment).val :=
          childIH pure regions accepted environment holds (.real .all) rfl
        simp only [phrase_eval, UnaryOp.eval]
        change lt zero (NNReal.toReal (NNReal.ofReal (child.eval base pure environment).val))
        rw [NNReal.toReal_ofReal (le_of_lt positive)]
        exact positive
      all_goals
        simp only [positiveOf] at accepted
        exact rangePositive_holds _ pure regions environment holds accepted
  | binary op left right leftIH rightIH =>
      intro pure regions accepted environment holds
      cases op
      case add source target result row =>
        by_cases shape : source = .nonneg ∧ target = .nonneg ∧ result = .nonneg
        · obtain ⟨rfl, rfl, rfl⟩ := shape
          intro scalar known
          cases known
          simp only [positiveOf, and_self, ite_true, Bool.or_eq_true] at accepted
          apply (NNReal.zero_lt_iff_ne_zero _).mpr
          simp only [phrase_eval, BinaryOp.eval]
          change NNReal.add (left.eval base (Pure.left pure) environment)
            (right.eval base (Pure.right pure) environment) ≠ NNReal.zero
          intro sumZero
          obtain ⟨leftZero, rightZero⟩ := NNReal.add_eq_zero_iff.mp sumZero
          cases accepted with
          | inl leftAccepted =>
            exact PositiveHolds.nnreal_ne_zero
              (leftIH (Pure.left pure) regions leftAccepted environment holds) leftZero
          | inr rightAccepted =>
            exact PositiveHolds.nnreal_ne_zero
              (rightIH (Pure.right pure) regions rightAccepted environment holds) rightZero
        · simp only [positiveOf, shape, ite_false] at accepted
          exact rangePositive_holds _ pure regions environment holds accepted
      case mul source target result row =>
        by_cases shape : source = .nonneg ∧ target = .nonneg ∧ result = .nonneg
        · obtain ⟨rfl, rfl, rfl⟩ := shape
          intro scalar known
          cases known
          simp only [positiveOf, and_self, ite_true, Bool.and_eq_true] at accepted
          simp only [Scalar.read, phrase_eval, BinaryOp.eval]
          change NNReal.lt NNReal.zero (NNReal.mul
            (left.eval base (Pure.left pure) environment)
            (right.eval base (Pure.right pure) environment))
          exact NNReal.mul_positive
            (leftIH (Pure.left pure) regions accepted.1 environment holds (.real .nonneg) rfl)
            (rightIH (Pure.right pure) regions accepted.2 environment holds (.real .nonneg) rfl)
        · simp only [positiveOf, shape, ite_false] at accepted
          exact rangePositive_holds _ pure regions environment holds accepted
      all_goals
        simp only [positiveOf] at accepted
        exact rangePositive_holds _ pure regions environment holds accepted
  | ite guard left right _ leftIH rightIH =>
      intro pure regions accepted environment holds
      simp only [positiveOf] at accepted
      have taken : ∀ decision : Bool,
          guard.eval base (Pure.left pure) environment = decision →
            (Phrase.ite guard left right).eval base pure environment =
              cond decision (left.eval base (Pure.left (Pure.right pure)) environment)
                (right.eval base (Pure.right (Pure.right pure)) environment) := by
        intro decision evaluated
        simp only [phrase_eval, evaluated]
        cases decision <;> rfl
      cases decided : decideGuard guard regions with
      | some decision =>
          have evaluated :=
            decideGuard_sound guard (Pure.left pure) regions decided environment holds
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
def supportOf (budget : Nat) :
    {context : Ctx} →
      {judgment : Judgment} →
      Phrase context judgment →
      Regions context →
      Option (SupportAt judgment)
  | _, _, .ret value, regions => some ((regionOf value regions).widen budget)
  | _, _, .prim _ _, _ => some Region.whole
  | _, _, .score _, _ => some Region.whole
  | _, _, .lift (result := result) source, regions =>
      @supportOf budget _ (.code .prob result) source regions
  | _, _, .promote (result := result) source, regions =>
      @supportOf budget _ (.code .sfin result) source regions
  | _, _, .bind (right := right) (result := result) source continuation, regions =>
      match supportOf budget source regions with
      | some first => @supportOf budget _ (.code right result) continuation (.cons first regions)
      | none => none
  | _, _, .sumCases _ first second, regions =>
      match @supportOf budget _ _ first (.cons .whole regions), @supportOf budget _ _ second (.cons .whole regions) with
      | some left, some right => some ((Region.union left right).widen budget)
      | _, _ => none
  | _, _, _, _ => none

/-- What a cover says of a program: at every point of a region where the
program is safe and the regions hold, the program's law, read as an s-finite
law, puts no mass outside it. Neither the environment nor any value the program
binds on the way need be first-order: a bound function or thunk that the rest
ignores is covered like any other value. -/
def SupportHolds {context : Ctx} :
    (judgment : Judgment) → Phrase context judgment → SupportAt judgment → Regions context → Prop
  | .code grade ty, code, region, regions =>
      ∀ (domain : Meaning.Safe.Region context) (safe : Meaning.Safe code domain)
        (point : domain.space.Carrier),
        regions.LawHolds point.val →
          (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty)
              (Meaning.Safe.meaningOn code domain safe point)).val.AE
            region.lawDenote
  | _, _, _, _ => True

/-- A Dirac measure lies in every measurable set that holds its point. -/
private theorem dirac_ae {β : Type} {space : Space β} {holds : β → Prop}
    (measurable : space.Measurable holds) (point : β) (here : holds point) :
    (Measure.dirac space point).AE holds :=
  Measure.dirac_apply_of_not_mem space point (space.complement measurable) fun outside =>
    outside here

/-- The cover read off a program holds of its law at every higher-order
environment the regions describe. -/
@[trust_claim] theorem supportOf_sound (budget : Nat) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    ∀ (regions : Regions context) (region : SupportAt judgment),
      supportOf budget phrase regions = some region →
        SupportHolds judgment phrase region regions := by
  induction phrase with
  | ret value =>
      intro regions region found domain safe point holds
      simp only [supportOf, Option.some.injEq] at found
      subst found
      have member := Region.widen_law_sound budget (regionOf value regions)
        (Meaning.Safe.meaningOn value domain safe.ret_value point)
        (regionOf_law_sound value domain safe.ret_value regions point holds)
      rw [Meaning.Safe.ret_apply, Meaning.Space.Laws.embed_unit,
        Probability.QuasiBorel.SFinite.pure_val]
      exact dirac_ae (@Region.lawMeasurable _ (Region.widen budget (regionOf value regions))) _
        member
  | prim primitive arguments =>
      intro _ _ found _ _ _ _
      simp only [supportOf, Option.some.injEq] at found
      subst found
      exact Measure.ae_of_forall fun _ => True.intro
  | score weight =>
      intro _ _ found _ _ _ _
      simp only [supportOf, Option.some.injEq] at found
      subst found
      exact Measure.ae_of_forall fun _ => True.intro
  | lift source sourceIH =>
      intro regions region found domain safe point holds
      simp only [supportOf] at found
      exact (congrArg
          (fun law => (Meaning.Space.Monad.Laws.embed .sfin _ law).val.AE region.lawDenote)
          (Meaning.Safe.lift_apply source safe point)).mpr
        (sourceIH regions region found domain safe.lift_body point holds)
  | promote source sourceIH =>
      intro regions region found domain safe point holds
      simp only [supportOf] at found
      change (Probability.QuasiBorel.SFinite.ofProbability
        (Meaning.Safe.meaningOn (Phrase.promote source) domain safe point)).val.AE _
      rw [Meaning.Safe.promoteOn_apply source safe safe.promote_body point]
      exact sourceIH regions region found domain safe.promote_body point holds
  | bind source continuation sourceIH continuationIH =>
      intro regions region found domain safe point holds
      cases sourceFound : supportOf budget source regions with
      | none => simp only [supportOf, sourceFound] at found; cases found
      | some first =>
          simp only [supportOf, sourceFound] at found
          obtain ⟨measurable, bodySafe, mass⟩ := Classical.choose_spec
            (Meaning.Safe.FirstOrder.FirstOrderInterpretation.witnessed (Meaning.Safe.bind_safe_witness safe))
          rw [Meaning.Safe.Meaning.bind_glue source continuation safe safe.bind_source measurable
              bodySafe mass point,
            Probability.QuasiBorel.SFinite.glue_val]
          exact Measure.ae_bind (Space.complement (Region.lawSpace _) (Region.lawMeasurable region))
            (Measure.AE.and (sourceIH regions first sourceFound domain safe.bind_source point holds)
              (mass point))
            fun value inside => by
              show (Probability.QuasiBorel.SFinite.extendZero measurable _ (point, value)).val.AE _
              rw [Probability.QuasiBorel.SFinite.extendZero_inside measurable _ (point, value)
                  inside.2]
              exact continuationIH (.cons first regions) region found _ bodySafe
                ⟨(value, point.val), inside.2⟩ ⟨inside.1, holds⟩
  | sumCases scrutinee first second _ firstIH secondIH =>
      intro regions region found domain safe point holds
      cases firstFound : supportOf budget first (.cons .whole regions) with
      | none => simp only [supportOf, firstFound] at found; cases found
      | some left =>
          cases secondFound : supportOf budget second (.cons .whole regions) with
          | none => simp only [supportOf, firstFound, secondFound] at found; cases found
          | some right =>
              simp only [supportOf, firstFound, secondFound, Option.some.injEq] at found
              subst found
              cases tagged : Meaning.Safe.meaningOn scrutinee domain safe.sumCases_scrutinee point with
              | inl value =>
                  have read : Meaning.Safe.meaningOn (Phrase.sumCases scrutinee first second) domain
                        safe point =
                      Meaning.Safe.meaningOn first _ safe.sumCases_first
                        ⟨(value, point.val), point.property, tagged⟩ :=
                    Meaning.Safe.Region.sumCasesOn_left scrutinee first second safe
                      safe.sumCases_scrutinee safe.sumCases_first point tagged
                  rw [read]
                  exact Measure.AE.mono
                    (firstIH _ left firstFound _ safe.sumCases_first _ ⟨True.intro, holds⟩)
                    fun point member => Region.widen_law_sound budget _ point (Or.inl member)
              | inr value =>
                  have read : Meaning.Safe.meaningOn (Phrase.sumCases scrutinee first second) domain
                        safe point =
                      Meaning.Safe.meaningOn second _ safe.sumCases_second
                        ⟨(value, point.val), point.property, tagged⟩ :=
                    Meaning.Safe.Region.sumCasesOn_right scrutinee first second safe
                      safe.sumCases_scrutinee safe.sumCases_second point tagged
                  rw [read]
                  exact Measure.AE.mono
                    (secondIH _ right secondFound _ safe.sumCases_second _ ⟨True.intro, holds⟩)
                    fun point member => Region.widen_law_sound budget _ point (Or.inr member)
  | _ =>
      intro regions region found
      first
        | exact True.intro
        | (simp [supportOf] at found)

/-- A cover `supportOf` finds is a support cover of a first-order program's
kernel at every input the regions describe, under every safe reading. Only the
endpoints are read on first-order carriers; what the program binds in between
is not. -/
@[trust_claim] theorem supportOf_cover {context : Ctx} {grade : Grade} {ty : Ty}
    {code : Code context grade ty} {budget : Nat} {regions : Regions context} {region : Region ty}
    (found : supportOf budget code regions = some region) {environment : FirstOrderContext context}
    {result : FirstOrder ty}
    (model : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result code)
    (input : Env base context) (holds : regions.Holds input) :
    SupportCover (model.kernel input) region.denote := by
  refine ⟨Region.measurable result region, ?_⟩
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply model input,
    Meaning.FirstOrder.Values.lawMeasure_eq]
  refine (Measure.ae_map_iff (Meaning.Space.Comparison.toAtomic result)
      (Meaning.FirstOrder.Values.toAtomic_measurable result) (Region.measurable result region)).mpr
    ?_
  simp only [Meaning.Safe.Meaning.meaning_eq_comp]
  exact Measure.AE.mono
    (supportOf_sound budget code regions region found Probability.Measure.Set.univ model.safe
      (Meaning.Safe.Region.everywhere context
        (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment input))
      ((regions.lawHolds_ofAtomic environment input).mpr holds))
    fun value member => (region.lawDenote_toAtomic result value).mp member

/-! ### Charged regions -/

/-- `ChargedRegion.ofPositive` at a safe reading of the prior. -/
@[trust_claim] def _root_.RePPL.Inference.Density.Likelihood.ChargedRegion.ofPositive {context : Ctx}
    {ty : Ty} {environment : FirstOrderContext context} {result : FirstOrder ty}
    {prior : context ⊢ Prob ty}
    {priorInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
      prior}
    {likelihood : (context, ty) ⊢ ℝ≥0} {pure : Pure likelihood} (region : Region ty)
    (accepted : positiveOn likelihood region (Regions.unknown context) = true)
    (charged : ∀ input, ENNReal.lt ENNReal.zero (priorInterpretation.kernel input region.denote)) :
    Likelihood.ChargedRegion priorInterpretation likelihood pure where
  region := fun _ => region.denote
  charged := charged
  positive := fun input sampled member =>
    (NNReal.zero_lt_iff_ne_zero _).mpr (positiveOn_sound likelihood pure region _ accepted input
      (Regions.unknown_holds context input) sampled member)

end RePPL.Inference.Density.Support

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
