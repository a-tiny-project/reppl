module

public import Probability.Measure.Kernel.Pi.Recursive
import Probability.Measure.Integral.Lebesgue.Transport
import Probability.Measure.Integral.Lebesgue.Algebra
import Probability.Measure.Kernel.Pi.Recursive.Transport
import Probability.Measure.Kernel.Product
import Probability.Measure.Equivalence.Preserving

set_option autoImplicit false

/-!
# The residual law of a partly drawn recursive table

A clamp is a masked table: a key it shows is fixed to that value, a hidden key
is drawn from the body. The clamped body draws each fixed key as a point mass
and each free key as the body does, and the residual of a clamp is the layered
law of that clamped body (`residual`). The empty clamp gives the table law.

A residual sees a clamp only through the keys it shows (`lintegral_residual_congr`),
the table below a rank only through the clamp below it
(`lintegral_residual_lower`), and is unchanged when its own table below a rank
is clamped back into it (`residual_reclamp`). A free key whose lower keys are
all fixed is drawn once from the body and then fixed (`residual_unfold`).
Together these split the residual at any free key into the table below it, the
key's draw, and the residual above, which reads the clamp only at or above the
key's rank (`lintegral_residual_split`, `lintegral_residual_pin`).

A clamp answers the body at a free key when the body's law there is one measure
at every table agreeing with the clamp. The residual is then that measure's
draw followed by the residual with the key fixed (`residual_answered`). The
lower keys need not be fixed, only whatever of them the body reads.
-/

namespace Probability.Measure.Kernel
public section
open Probability.Real Probability.Measure.Real

universe u v w x y z
variable {α : Type u} {κ : Type v} {β : Type w} {ι : Type x}
  {source : Space α} {keySpace : Space κ} {target : Space β}

attribute [local instance] Classical.propDecidable

namespace Residual

/-- Inputs of a clamped body: the outer input and a clamp. -/
abbrev ClampSource (source : Space α) (κ : Type v) (target : Space β) :
    Space (α × Masked κ β) :=
  Space.product source (maskedSpace κ target)

theorem elim_measurable {γ : Type y} {δ : Type z} {domain : Space γ} {result : Space δ}
    {tag : γ → Sum Unit δ}
    (tagMeasurable : MeasurableMap domain (Space.sum (Space.discrete Unit) result) tag)
    {free : γ → δ} (freeMeasurable : MeasurableMap domain result free) :
    MeasurableMap domain result
      (fun point => Sum.elim (fun _ => free point) (fun value => value) (tag point)) := by
  intro set setMeasurable
  let hidden : Set (Sum Unit δ) := fun shown => shown.isLeft = true
  let shown : Set (Sum Unit δ) := fun entry => Sum.elim (fun _ => False) set entry
  have hiddenMeasurable : (Space.sum (Space.discrete Unit) result).Measurable hidden := by
    refine ⟨Space.discrete_measurable _, ?_⟩
    have empty : Set.preimage Sum.inr hidden = (Set.empty : Set δ) :=
      Set.ext fun value => ⟨fun member => Bool.false_ne_true member, False.elim⟩
    rw [empty]
    exact result.empty
  have shownMeasurable : (Space.sum (Space.discrete Unit) result).Measurable shown := by
    refine ⟨Space.discrete_measurable _, ?_⟩
    exact setMeasurable
  have equal : Set.preimage
      (fun point => Sum.elim (fun _ => free point) (fun value => value) (tag point)) set =
      Set.union (Set.inter (Set.preimage tag hidden) (Set.preimage free set))
        (Set.preimage tag shown) := by
    apply Set.ext
    intro point
    change set (Sum.elim (fun _ => free point) (fun value => value) (tag point)) ↔
      (hidden (tag point) ∧ set (free point)) ∨ shown (tag point)
    cases tag point with
    | inl _ => exact ⟨fun member => Or.inl ⟨rfl, member⟩,
        fun member => member.elim (fun both => both.2) False.elim⟩
    | inr value => exact ⟨fun member => Or.inr member,
        fun member => member.elim (fun both => (Bool.false_ne_true both.1).elim) id⟩
  rw [equal]
  exact domain.union (domain.inter (tagMeasurable hiddenMeasurable)
    (freeMeasurable setMeasurable)) (tagMeasurable shownMeasurable)

/-- A countable key space whose points are measurable. -/
structure Keyed (keySpace : Space κ) where
  encode : κ → Nat
  injective : Function.Injective encode
  singletons : ∀ key, keySpace.Measurable (Set.singleton key)

/-- A family of measurable maps chosen by a measurable key is measurable. -/
theorem Keyed.cases_measurable (keyed : Keyed keySpace) {γ : Type y} {δ : Type z}
    {domain : Space γ} {range : Space δ} {keyOf : γ → κ}
    (keyMeasurable : MeasurableMap domain keySpace keyOf) {family : κ → γ → δ}
    (each : ∀ key, MeasurableMap domain range (family key)) :
    MeasurableMap domain range (fun point => family (keyOf point) point) := by
  intro set setMeasurable
  let piece : Nat → Set γ := fun index => fun point =>
    keyed.encode (keyOf point) = index ∧ set (family (keyOf point) point)
  have pieceMeasurable : ∀ index, domain.Measurable (piece index) := by
    intro index
    by_cases found : ∃ key, keyed.encode key = index
    · obtain ⟨key, coded⟩ := found
      have equal : piece index = Set.inter (Set.preimage keyOf (Set.singleton key))
          (Set.preimage (family key) set) := by
        apply Set.ext
        intro point
        constructor
        · rintro ⟨same, member⟩
          have keyEqual : keyOf point = key := keyed.injective (same.trans coded.symm)
          refine ⟨keyEqual, ?_⟩
          change set (family key point)
          rw [← keyEqual]
          exact member
        · rintro ⟨keyEqual, member⟩
          change keyOf point = key at keyEqual
          refine ⟨by rw [keyEqual]; exact coded, ?_⟩
          change set (family (keyOf point) point)
          rw [keyEqual]
          exact member
      rw [equal]
      exact domain.inter (keyMeasurable (keyed.singletons key)) (each key setMeasurable)
    · have equal : piece index = Set.empty :=
        Set.ext fun point => ⟨fun member => found ⟨keyOf point, member.1⟩, False.elim⟩
      rw [equal]
      exact domain.empty
  have equal : Set.preimage (fun point => family (keyOf point) point) set =
      Set.iUnion piece :=
    Set.ext fun point => ⟨fun member => ⟨keyed.encode (keyOf point), rfl, member⟩,
      fun member => by obtain ⟨_, _, inside⟩ := member; exact inside⟩
  rw [equal]
  exact domain.iUnion pieceMeasurable

variable {body : Kernel (RecSource keySpace source target) target}

/-- The value a clamp fixes at the key, or the body's draw from the seed. -/
@[expose] noncomputable def clampedFunction (selection : Randomizer body)
    (point : (κ × Masked κ β × (α × Masked κ β)) × UnitInterval) : β :=
  Sum.elim (fun _ => selection.function ((point.1.1, point.1.2.1, point.1.2.2.1), point.2))
    (fun value => value) (point.1.2.2.2 point.1.1)

theorem clampedFunction_measurable (keyed : Keyed keySpace) (selection : Randomizer body) :
    MeasurableMap
      (Space.product (RecSource keySpace (ClampSource source κ target) target) unitBorel) target
      (clampedFunction selection) := by
  let domain := Space.product (RecSource keySpace (ClampSource source κ target) target) unitBorel
  have keyMeasurable : MeasurableMap domain keySpace
      (fun point : (κ × Masked κ β × (α × Masked κ β)) × UnitInterval => point.1.1) :=
    MeasurableMap.comp (Space.first_measurable _ _) (Space.first_measurable _ _)
  have clampMeasurable : MeasurableMap domain (maskedSpace κ target)
      (fun point : (κ × Masked κ β × (α × Masked κ β)) × UnitInterval => point.1.2.2.2) :=
    MeasurableMap.comp (Space.second_measurable _ _) (MeasurableMap.comp (Space.second_measurable _ _)
      (MeasurableMap.comp (Space.second_measurable _ _) (Space.first_measurable _ _)))
  have freeMeasurable : MeasurableMap domain target
      (fun point : (κ × Masked κ β × (α × Masked κ β)) × UnitInterval =>
        selection.function ((point.1.1, point.1.2.1, point.1.2.2.1), point.2)) :=
    MeasurableMap.comp selection.measurable
      (Space.pair_measurable
        (Space.pair_measurable keyMeasurable
          (Space.pair_measurable
            (MeasurableMap.comp (Space.first_measurable _ _)
              (MeasurableMap.comp (Space.second_measurable _ _) (Space.first_measurable _ _)))
            (MeasurableMap.comp (Space.first_measurable _ _) (MeasurableMap.comp
              (Space.second_measurable _ _)
              (MeasurableMap.comp (Space.second_measurable _ _) (Space.first_measurable _ _))))))
        (Space.second_measurable _ _))
  show MeasurableMap domain target (fun point =>
    Sum.elim (fun _ => selection.function ((point.1.1, point.1.2.1, point.1.2.2.1), point.2))
      (fun value => value) (point.1.2.2.2 point.1.1))
  exact keyed.cases_measurable keyMeasurable (family := fun key point =>
      Sum.elim (fun _ => selection.function ((point.1.1, point.1.2.1, point.1.2.2.1), point.2))
        (fun value => value) (point.1.2.2.2 key))
    fun key => elim_measurable
      (MeasurableMap.comp (Space.coordinate_measurable _ key) clampMeasurable) freeMeasurable

theorem map_congr_function {γ : Type y} {δ : Type z} {domain : Space γ} {range : Space δ}
    (measure : Measure domain) {first second : γ → δ} (firstMeasurable : MeasurableMap domain range first)
    (secondMeasurable : MeasurableMap domain range second) (same : first = second) :
    measure.map first firstMeasurable = measure.map second secondMeasurable := by
  subst same
  rfl

/-- The clamped body: a point mass at a fixed key, the body at a free one. -/
@[expose] noncomputable def clampedBody (keyed : Keyed keySpace) (selection : Randomizer body) :
    Kernel (RecSource keySpace (ClampSource source κ target) target) target :=
  ((Kernel.const _ uniform01).attach
    (Kernel.IsSFinite.const _ (Measure.SFinite.ofFinite uniform01_isProbability.to_finite))).map
    (clampedFunction selection) (clampedFunction_measurable keyed selection)

/-- The clamped body is randomized by `clampedFunction`. -/
@[expose] noncomputable def clampedSelection (keyed : Keyed keySpace) (selection : Randomizer body) :
    Randomizer (clampedBody keyed selection) where
  function := clampedFunction selection
  measurable := clampedFunction_measurable keyed selection
  law := by
    intro input
    change _ = (uniform01.map (fun seed => (input, seed)) _).map (clampedFunction selection) _
    rw [Measure.map_comp]

theorem clampedBody_eq (keyed : Keyed keySpace) (selection : Randomizer body)
    (point : κ × Masked κ β × (α × Masked κ β)) :
    clampedBody keyed selection point =
      uniform01.map (fun seed => clampedFunction selection (point, seed))
        (MeasurableMap.comp (clampedFunction_measurable keyed selection) (Space.pair_measurable
          (MeasurableMap.constant unitBorel _ point) (MeasurableMap.identity unitBorel))) :=
  ((clampedSelection keyed selection).law point).symm

/-- A clamped body reads its clamp only at its own key. -/
theorem clampedBody_congr (keyed : Keyed keySpace) (selection : Randomizer body) (key : κ) (lower : Masked κ β)
    (input : α) {first second : Masked κ β} (same : first key = second key) :
    clampedBody keyed selection (key, lower, (input, first)) =
      clampedBody keyed selection (key, lower, (input, second)) := by
  rw [clampedBody_eq, clampedBody_eq]
  apply map_congr_function
  funext seed
  change Sum.elim _ _ (first key) = Sum.elim _ _ (second key)
  rw [same]

/-- At a free key the clamped body is the body. -/
theorem clampedBody_free (keyed : Keyed keySpace) (selection : Randomizer body) (key : κ) (lower : Masked κ β)
    (input : α) {clamp : Masked κ β} (free : clamp key = Sum.inl ()) :
    clampedBody keyed selection (key, lower, (input, clamp)) = body (key, lower, input) := by
  rw [clampedBody_eq, ← selection.law]
  apply map_congr_function
  funext seed
  change Sum.elim _ _ (clamp key) = _
  rw [free]
  rfl

/-- At a fixed key the clamped body integrates every test to its value there. -/
theorem lintegral_clampedBody_fixed (keyed : Keyed keySpace) (selection : Randomizer body) (key : κ)
    (lower : Masked κ β) (input : α) {clamp : Masked κ β} {value : β}
    (fixed : clamp key = Sum.inr value) {function : β → ENNReal}
    (measurable : ENNRealMeasurable target function) :
    lintegral (clampedBody keyed selection (key, lower, (input, clamp))) function = function value := by
  rw [clampedBody_eq, lintegral_map _ _ _ measurable]
  have same : (fun seed => function (clampedFunction selection ((key, lower, (input, clamp)), seed))) =
      fun _ => function value := by
    funext seed
    change function (Sum.elim _ _ (clamp key)) = _
    rw [fixed]
    rfl
  rw [same, lintegral_const, uniform01_isProbability.univ_eq_one, ENNReal.mul_one]

/-- At a fixed key the clamped body is the point mass at the fixed value. -/
theorem clampedBody_fixed (keyed : Keyed keySpace) (selection : Randomizer body) (key : κ)
    (lower : Masked κ β) (input : α) {clamp : Masked κ β} {value : β}
    (fixed : clamp key = Sum.inr value) :
    clampedBody keyed selection (key, lower, (input, clamp)) =
      uniform01.map (fun _ => value) (MeasurableMap.constant unitBorel target value) := by
  rw [clampedBody_eq]
  apply map_congr_function
  funext seed
  change Sum.elim _ _ (clamp key) = value
  rw [fixed]
  rfl

/-- Clamped bodies agree where their bodies agree, whatever randomizes them. -/
theorem clampedBody_congr_body {γ : Type y} {other : Space γ}
    {right : Kernel (RecSource keySpace other target) target}
    (keyed : Keyed keySpace) (selection : Randomizer body) (rightSelection : Randomizer right)
    (key : κ) (lower : Masked κ β) {input : α} {rightInput : γ} (clamp : Masked κ β)
    (equal : body (key, lower, input) = right (key, lower, rightInput)) :
    clampedBody keyed selection (key, lower, (input, clamp)) =
      clampedBody keyed rightSelection (key, lower, (rightInput, clamp)) := by
  cases shown : clamp key with
  | inl _ => rw [clampedBody_free keyed selection key lower input shown,
      clampedBody_free keyed rightSelection key lower rightInput shown, equal]
  | inr value => rw [clampedBody_fixed keyed selection key lower input shown,
      clampedBody_fixed keyed rightSelection key lower rightInput shown]

/-- A kernel read at the image of a measurable map. -/
@[expose] noncomputable def pullback {γ : Type y} {δ : Type z} {domain : Space γ}
    {middle : Space δ} {σ : Type u} {range : Space σ} (kernel : Kernel middle range)
    (function : γ → δ) (measurable : MeasurableMap domain middle function) : Kernel domain range where
  toFun := fun point => kernel (function point)
  measurable := fun setMeasurable => ENNRealMeasurable.comp (kernel.measurable setMeasurable) measurable

variable (order : WellOrder ι) (rank : κ → ι)

/-- The residual of a clamp: the layered law of the clamped body. -/
@[expose] noncomputable def residual (keyed : Keyed keySpace) (selection : Randomizer body) :
    Kernel (ClampSource source κ target) (Space.pi fun _ : κ => target) :=
  piRec order rank keyed.encode (clampedSelection keyed selection)

theorem residual_probability (keyed : Keyed keySpace) (selection : Randomizer body)
    (input : α × Masked κ β) : (residual order rank keyed selection input).IsProbability :=
  piRec_probability order rank keyed.encode _ input

theorem residual_isLayered (keyed : Keyed keySpace) (selection : Randomizer body)
    (input : α × Masked κ β) :
    IsLayered order rank (clampedBody keyed selection) input (residual order rank keyed selection input) :=
  piRec_isLayered order rank keyed.encode keyed.injective _ input

/-- A table agrees with a clamp at every key the clamp fixes. -/
@[expose] def Agrees (clamp : Masked κ β) (table : κ → β) : Prop :=
  ∀ key value, clamp key = Sum.inr value → table key = value

theorem recTable_agrees (keyed : Keyed keySpace) (selection : Randomizer body) (input : α)
    (clamp : Masked κ β) (seeds : Nat → UnitInterval) :
    Agrees clamp (recTable order rank keyed.encode (clampedSelection keyed selection)
      ((input, clamp), seeds)) := by
  intro key value fixed
  rw [recTable_unfold]
  show Sum.elim _ (fun value => value) (clamp key) = value
  rw [fixed]
  rfl

/-- Below a bound, the table reads the clamp only below the bound. -/
theorem recTable_lower_congr (keyed : Keyed keySpace) (selection : Randomizer body) (input : α)
    (bound : ι) {first second : Masked κ β}
    (same : ∀ key, order.lt (rank key) bound → first key = second key)
    (seeds : Nat → UnitInterval) (key : κ) (below : order.lt (rank key) bound) :
    recTable order rank keyed.encode (clampedSelection keyed selection) ((input, first), seeds) key =
      recTable order rank keyed.encode (clampedSelection keyed selection) ((input, second), seeds) key := by
  refine (InvImage.wf rank order.wf).induction
    (C := fun key => order.lt (rank key) bound →
      recTable order rank keyed.encode (clampedSelection keyed selection) ((input, first), seeds) key =
        recTable order rank keyed.encode (clampedSelection keyed selection) ((input, second), seeds) key)
    key ?_ below
  intro key previous below
  have lower : lowerTable order rank (rank key)
      (recTable order rank keyed.encode (clampedSelection keyed selection) ((input, first), seeds)) =
      lowerTable order rank (rank key)
        (recTable order rank keyed.encode (clampedSelection keyed selection) ((input, second), seeds)) := by
    funext entry
    by_cases under : order.lt (rank entry) (rank key)
    · rw [lowerTable_below under, lowerTable_below under]
      exact congrArg Sum.inr (previous entry under (order.trans under below))
    · rw [lowerTable_above under, lowerTable_above under]
  rw [recTable_unfold, recTable_unfold]
  show Sum.elim (fun _ => selection.function ((key, lowerTable order rank (rank key)
      (recTable order rank keyed.encode (clampedSelection keyed selection) ((input, first), seeds)),
      input), seeds (keyed.encode key))) (fun value => value) (first key) =
    Sum.elim (fun _ => selection.function ((key, lowerTable order rank (rank key)
      (recTable order rank keyed.encode (clampedSelection keyed selection) ((input, second), seeds)),
      input), seeds (keyed.encode key))) (fun value => value) (second key)
  rw [lower, same key below]

theorem lowerTable_recTable_congr (keyed : Keyed keySpace) (selection : Randomizer body) (input : α)
    (bound : ι) {first second : Masked κ β}
    (same : ∀ key, order.lt (rank key) bound → first key = second key)
    (seeds : Nat → UnitInterval) :
    lowerTable order rank bound
        (recTable order rank keyed.encode (clampedSelection keyed selection) ((input, first), seeds)) =
      lowerTable order rank bound
        (recTable order rank keyed.encode (clampedSelection keyed selection) ((input, second), seeds)) := by
  funext key
  by_cases below : order.lt (rank key) bound
  · rw [lowerTable_below below, lowerTable_below below]
    exact congrArg Sum.inr
      (recTable_lower_congr order rank keyed selection input bound same seeds key below)
  · rw [lowerTable_above below, lowerTable_above below]

theorem lintegral_residual (keyed : Keyed keySpace) (selection : Randomizer body) (input : α)
    (clamp : Masked κ β) {function : (κ → β) → ENNReal}
    (measurable : ENNRealMeasurable (Space.pi fun _ : κ => target) function) :
    lintegral (residual order rank keyed selection (input, clamp)) function =
      lintegral Memo.uniformSequence (fun seeds => function
        (recTable order rank keyed.encode (clampedSelection keyed selection) ((input, clamp), seeds))) := by
  rw [residual, piRec_apply, lintegral_map _ _ _ measurable]

/-- Tests that agree on every table agreeing with the clamp integrate alike. -/
theorem lintegral_residual_congr (keyed : Keyed keySpace) (selection : Randomizer body)
    (input : α) (clamp : Masked κ β) {first second : (κ → β) → ENNReal}
    (firstMeasurable : ENNRealMeasurable (Space.pi fun _ : κ => target) first)
    (secondMeasurable : ENNRealMeasurable (Space.pi fun _ : κ => target) second)
    (same : ∀ table, Agrees clamp table → first table = second table) :
    lintegral (residual order rank keyed selection (input, clamp)) first =
      lintegral (residual order rank keyed selection (input, clamp)) second := by
  rw [lintegral_residual order rank keyed selection input clamp firstMeasurable,
    lintegral_residual order rank keyed selection input clamp secondMeasurable]
  exact lintegral_congr _ fun seeds => same _ (recTable_agrees order rank keyed selection input clamp seeds)

/-- The table below a bound sees the clamp only below the bound. -/
theorem lintegral_residual_lower (keyed : Keyed keySpace) (selection : Randomizer body)
    (input : α) (bound : ι) {first second : Masked κ β}
    (same : ∀ key, order.lt (rank key) bound → first key = second key)
    {function : Masked κ β → ENNReal} (measurable : ENNRealMeasurable (maskedSpace κ target) function) :
    lintegral (residual order rank keyed selection (input, first))
        (fun table => function (lowerTable order rank bound table)) =
      lintegral (residual order rank keyed selection (input, second))
        (fun table => function (lowerTable order rank bound table)) := by
  have composed := measurable.comp (lowerTable_measurable (target := target) order rank bound)
  rw [lintegral_residual order rank keyed selection input first composed,
    lintegral_residual order rank keyed selection input second composed]
  exact lintegral_congr _ fun seeds =>
    congrArg function (lowerTable_recTable_congr order rank keyed selection input bound same seeds)

/-- The clamp with the keys below a bound fixed as a lower table shows them. -/
@[expose] noncomputable def overlay (bound : ι) (clamp lower : Masked κ β) : Masked κ β :=
  fun key => if order.lt (rank key) bound then lower key else clamp key

theorem overlay_measurable (bound : ι) (clamp : Masked κ β) :
    MeasurableMap (maskedSpace κ target) (maskedSpace κ target) (overlay order rank bound clamp) := by
  refine Space.pi_measurable fun key => ?_
  by_cases below : order.lt (rank key) bound
  · have same : (fun lower : Masked κ β => overlay order rank bound clamp lower key) =
        fun lower => lower key := funext fun lower => ite_eq_left below
    have inner : MeasurableMap (maskedSpace κ target) (Space.sum (Space.discrete Unit) target)
        (fun lower : Masked κ β => overlay order rank bound clamp lower key) := by
      rw [same]
      exact Space.coordinate_measurable (fun _ : κ => Space.sum (Space.discrete Unit) target) key
    exact inner
  · have same : (fun lower : Masked κ β => overlay order rank bound clamp lower key) =
        fun _ => clamp key := funext fun lower => ite_eq_right below
    have inner : MeasurableMap (maskedSpace κ target) (Space.sum (Space.discrete Unit) target)
        (fun lower : Masked κ β => overlay order rank bound clamp lower key) := by
      rw [same]
      exact MeasurableMap.constant _ _ _
    exact inner

theorem agrees_overlay {bound : ι} {clamp : Masked κ β} {table other : κ → β}
    (agrees : Agrees (overlay order rank bound clamp (lowerTable order rank bound table)) other)
    {key : κ} (below : order.lt (rank key) bound) : other key = table key :=
  agrees key (table key) ((ite_eq_left below).trans (lowerTable_below below table))

theorem lowerTable_overlay {bound lower : ι} {clamp : Masked κ β} {table other : κ → β}
    (agrees : Agrees (overlay order rank bound clamp (lowerTable order rank bound table)) other)
    (within : ∀ key, order.lt (rank key) lower → order.lt (rank key) bound) :
    lowerTable order rank lower other = lowerTable order rank lower table := by
  funext key
  by_cases below : order.lt (rank key) lower
  · rw [lowerTable_below below, lowerTable_below below,
      agrees_overlay order rank agrees (within key below)]
  · rw [lowerTable_above below, lowerTable_above below]

/-- The residual at the clamp overlaid with a table's lower part. -/
@[expose] noncomputable def reclamp (keyed : Keyed keySpace) (selection : Randomizer body)
    (bound : ι) (input : α) (clamp : Masked κ β) :
    Kernel (Space.pi fun _ : κ => target) (Space.pi fun _ : κ => target) :=
  pullback (residual order rank keyed selection)
    (fun table => (input, overlay order rank bound clamp (lowerTable order rank bound table)))
    (Space.pair_measurable (MeasurableMap.constant _ _ input)
      (MeasurableMap.comp (overlay_measurable order rank bound clamp)
        (lowerTable_measurable order rank bound)))

theorem layer_measurable (keyed : Keyed keySpace) (selection : Randomizer body)
    (input : α × Masked κ β) (bound : ι) (keys : List κ) {functions : κ → β → ENNReal}
    (measurable : ∀ key ∈ keys, ENNRealMeasurable target (functions key))
    {test : Masked κ β → ENNReal} (testMeasurable : ENNRealMeasurable (maskedSpace κ target) test) :
    ENNRealMeasurable (Space.pi fun _ : κ => target)
        (fun table => ENNReal.mul (test (lowerTable order rank bound table))
          (Pi.massProduct keys fun key => functions key (table key))) ∧
      ENNRealMeasurable (Space.pi fun _ : κ => target)
        (fun table => ENNReal.mul (test (lowerTable order rank bound table))
          (Pi.massProduct keys fun key =>
            lintegral (clampedBody keyed selection (key, lowerTable order rank bound table, input))
              (functions key))) :=
  ⟨ENNRealMeasurable.mul (testMeasurable.comp (lowerTable_measurable order rank bound))
      (Pi.massProduct_measurable keys fun key member =>
        (measurable key member).comp (Space.coordinate_measurable (fun _ : κ => target) key)),
    ENNRealMeasurable.mul (testMeasurable.comp (lowerTable_measurable order rank bound))
      (Pi.massProduct_measurable keys fun key member =>
        (Kernel.lintegral_measurable (clampedBody keyed selection) (measurable key member)).comp
          (Space.pair_measurable (MeasurableMap.constant _ keySpace key)
            (Space.pair_measurable (lowerTable_measurable order rank bound)
              (MeasurableMap.constant _ _ input))))⟩

/-- Clamping a residual's own lower table back into its clamp keeps its law. -/
theorem residual_reclamp (keyed : Keyed keySpace) (selection : Randomizer body) (bound : ι)
    (input : α) (clamp : Masked κ β) :
    residual order rank keyed selection (input, clamp) =
      (residual order rank keyed selection (input, clamp)).bind
        (reclamp order rank keyed selection bound input clamp) := by
  refine (IsLayered.ext ?_ (residual_isLayered order rank keyed selection (input, clamp))
    ((residual_probability order rank keyed selection (input, clamp)).bind _
      fun table => residual_probability order rank keyed selection _)
    (residual_probability order rank keyed selection (input, clamp))).symm
  intro level keys distinctKeys leveled functions measurable test testMeasurable
  obtain ⟨leftMeasurable, rightMeasurable⟩ :=
    layer_measurable order rank keyed selection (input, clamp) level keys measurable testMeasurable
  rw [Measure.lintegral_bind _ _ leftMeasurable, Measure.lintegral_bind _ _ rightMeasurable]
  by_cases under : order.lt level bound
  · have collapse : ∀ (function : (κ → β) → ENNReal)
        (functionMeasurable : ENNRealMeasurable (Space.pi fun _ : κ => target) function)
        (reads : ∀ table other, Agrees (overlay order rank bound clamp
          (lowerTable order rank bound table)) other → function other = function table) table,
        lintegral (reclamp order rank keyed selection bound input clamp table) function =
          function table := by
      intro function functionMeasurable reads table
      show lintegral (residual order rank keyed selection
        (input, overlay order rank bound clamp (lowerTable order rank bound table))) function = _
      rw [lintegral_residual_congr order rank keyed selection input _ functionMeasurable
        (ENNRealMeasurable.constant _ (function table)) (reads table),
        lintegral_const, (residual_probability order rank keyed selection _).univ_eq_one,
        ENNReal.mul_one]
    have lower : ∀ table other, Agrees (overlay order rank bound clamp
        (lowerTable order rank bound table)) other →
        lowerTable order rank level other = lowerTable order rank level table :=
      fun table other agrees => lowerTable_overlay order rank agrees
        fun key below => order.trans below under
    have left := collapse _ leftMeasurable (fun table other agrees => by
      rw [lower table other agrees]
      congr 1
      exact Pi.massProduct_congr fun key member => by
        rw [agrees_overlay order rank agrees (by rw [leveled key member]; exact under)])
    have right := collapse _ rightMeasurable (fun table other agrees => by
      rw [lower table other agrees])
    rw [show (fun table => lintegral (reclamp order rank keyed selection bound input clamp table) _) =
        _ from funext left,
      show (fun table => lintegral (reclamp order rank keyed selection bound input clamp table) _) =
        _ from funext right]
    exact residual_isLayered order rank keyed selection (input, clamp) level keys distinctKeys
      leveled functions measurable test testMeasurable
  · refine lintegral_congr _ fun table => ?_
    show lintegral (residual order rank keyed selection
        (input, overlay order rank bound clamp (lowerTable order rank bound table))) _ =
      lintegral (residual order rank keyed selection
        (input, overlay order rank bound clamp (lowerTable order rank bound table))) _
    rw [residual_isLayered order rank keyed selection _ level keys distinctKeys leveled functions
      measurable test testMeasurable]
    refine lintegral_congr _ fun other => ?_
    congr 1
    refine Pi.massProduct_congr fun key member => ?_
    rw [clampedBody_congr keyed selection key _ input (first := overlay order rank bound clamp
      (lowerTable order rank bound table)) (second := clamp)
      (ite_eq_right (by rw [leveled key member]; exact under))]

/-- Integrating a product in which one factor varies integrates that factor. -/
theorem lintegral_massProduct_single {γ : Type y} {space : Space γ} (measure : Measure space)
    (probability : measure.IsProbability) (keys : List κ) (distinct : keys.Nodup) (key : κ)
    {function : γ → ENNReal} (measurable : key ∈ keys → ENNRealMeasurable space function)
    (constants : κ → ENNReal) :
    lintegral measure (fun point => Pi.massProduct keys fun other =>
        if other = key then function point else constants other) =
      Pi.massProduct keys fun other =>
        if other = key then lintegral measure function else constants other := by
  induction keys with
  | nil =>
      show lintegral measure (fun _ => ENNReal.one) = ENNReal.one
      rw [lintegral_const, probability.univ_eq_one, ENNReal.mul_one]
  | cons head rest induction =>
      obtain ⟨absent, restDistinct⟩ := List.nodup_cons.mp distinct
      have restMeasurable : ENNRealMeasurable space (fun point => Pi.massProduct rest fun other =>
          if other = key then function point else constants other) :=
        Pi.massProduct_measurable rest fun other member => by
          by_cases same : other = key
          · simp only [same, ↓reduceIte]
            exact measurable (same ▸ List.Mem.tail _ member)
          · simp only [same, ↓reduceIte]
            exact ENNRealMeasurable.constant _ _
      by_cases same : head = key
      · subst same
        have restConstant : ∀ point, (Pi.massProduct rest fun other =>
            if other = head then function point else constants other) =
            Pi.massProduct rest constants := fun point =>
          Pi.massProduct_congr fun other member =>
            ite_eq_right fun (equal : other = head) => absent (equal ▸ member)
        have restConstant' : (Pi.massProduct rest fun other =>
            if other = head then lintegral measure function else constants other) =
            Pi.massProduct rest constants :=
          Pi.massProduct_congr fun other member =>
            ite_eq_right fun (equal : other = head) => absent (equal ▸ member)
        simp only [Pi.massProduct_cons, ↓reduceIte, restConstant, restConstant']
        have commuted : (fun point => ENNReal.mul (function point) (Pi.massProduct rest constants)) =
            fun point => ENNReal.mul (Pi.massProduct rest constants) (function point) :=
          funext fun point => ENNReal.mul_comm _ _
        rw [commuted, lintegral_smul _ _ (measurable (List.Mem.head _)), ENNReal.mul_comm]
      · simp only [Pi.massProduct_cons, same, ↓reduceIte]
        rw [lintegral_smul _ _ restMeasurable,
          induction restDistinct fun member => measurable (List.Mem.tail _ member)]

/-- The clamp with one key fixed to a value. -/
@[expose] noncomputable def pin (key : κ) (value : β) (clamp : Masked κ β) : Masked κ β :=
  fun other => if other = key then Sum.inr value else clamp other

theorem pin_measurable (key : κ) (clamp : Masked κ β) :
    MeasurableMap target (maskedSpace κ target) (fun value => pin key value clamp) := by
  refine Space.pi_measurable fun other => ?_
  by_cases same : other = key
  · have equal : (fun value => pin key value clamp other) = fun value => Sum.inr value :=
      funext fun value => ite_eq_left same
    have inner : MeasurableMap target (Space.sum (Space.discrete Unit) target)
        (fun value => pin key value clamp other) := by
      rw [equal]
      exact MeasurableMap.inr _ _
    exact inner
  · have equal : (fun value => pin key value clamp other) = fun _ => clamp other :=
      funext fun value => ite_eq_right same
    have inner : MeasurableMap target (Space.sum (Space.discrete Unit) target)
        (fun value => pin key value clamp other) := by
      rw [equal]
      exact MeasurableMap.constant _ _ _
    exact inner

theorem pin_other {key other : κ} (different : other ≠ key) (value : β) (clamp : Masked κ β) :
    pin key value clamp other = clamp other :=
  ite_eq_right different

theorem pin_same (key : κ) (value : β) (clamp : Masked κ β) :
    pin key value clamp key = Sum.inr value :=
  ite_eq_left rfl

/-- The clamp's keys below a bound, as a lower table. -/
@[expose] noncomputable def lowerClamp (bound : ι) (clamp : Masked κ β) : Masked κ β :=
  fun key => if order.lt (rank key) bound then clamp key else Sum.inl ()

/-- The residual at the clamp with one key fixed, as a kernel of the value. -/
@[expose] noncomputable def pinned (keyed : Keyed keySpace) (selection : Randomizer body)
    (input : α) (key : κ) (clamp : Masked κ β) :
    Kernel target (Space.pi fun _ : κ => target) :=
  pullback (residual order rank keyed selection) (fun value => (input, pin key value clamp))
    (Space.pair_measurable (MeasurableMap.constant _ _ input) (pin_measurable key clamp))

/-- A table agreeing with a clamp fixed below a bound shows that clamp below it. -/
theorem lowerTable_agrees {bound : ι} {clamp : Masked κ β} {table : κ → β}
    (agrees : Agrees clamp table)
    (fixedBelow : ∀ other, order.lt (rank other) bound → ∃ value, clamp other = Sum.inr value) :
    lowerTable order rank bound table = lowerClamp order rank bound clamp := by
  funext other
  by_cases below : order.lt (rank other) bound
  · obtain ⟨value, fixed⟩ := fixedBelow other below
    rw [lowerTable_below below, agrees other value fixed]
    exact (fixed.symm.trans (ite_eq_left below).symm)
  · rw [lowerTable_above below]
    exact (ite_eq_right below).symm

theorem agrees_pin_below {key : κ} {value : β} {clamp : Masked κ β} {table : κ → β}
    (agrees : Agrees (pin key value clamp) table) {other : κ} {shown : β}
    (fixed : clamp other = Sum.inr shown) (different : other ≠ key) : table other = shown :=
  agrees other shown ((pin_other different value clamp).trans fixed)

/-- A free key whose lower keys are all fixed is drawn once from the body, then fixed. -/
theorem residual_unfold (keyed : Keyed keySpace) (selection : Randomizer body) (input : α)
    (clamp : Masked κ β) (key : κ) (free : clamp key = Sum.inl ())
    (fixedBelow : ∀ other, order.lt (rank other) (rank key) → ∃ value, clamp other = Sum.inr value) :
    residual order rank keyed selection (input, clamp) =
      (body (key, lowerClamp order rank (rank key) clamp, input)).bind
        (pinned order rank keyed selection input key clamp) := by
  refine (IsLayered.ext ?_ (residual_isLayered order rank keyed selection (input, clamp))
    ((selection.isProbability _).bind _
      fun value => residual_probability order rank keyed selection _)
    (residual_probability order rank keyed selection (input, clamp))).symm
  intro level keys distinctKeys leveled functions measurable test testMeasurable
  obtain ⟨leftMeasurable, rightMeasurable⟩ :=
    layer_measurable order rank keyed selection (input, clamp) level keys measurable testMeasurable
  rw [Measure.lintegral_bind _ _ leftMeasurable, Measure.lintegral_bind _ _ rightMeasurable]
  have pinnedFixed : ∀ value other, order.lt (rank other) (rank key) →
      ∃ shown, pin key value clamp other = Sum.inr shown := fun value other below => by
    obtain ⟨shown, fixed⟩ := fixedBelow other below
    exact ⟨shown, (pin_other (fun same => order.irrefl _ (same ▸ below)) value clamp).trans fixed⟩
  by_cases under : order.lt level (rank key)
  · refine lintegral_congr _ fun value => ?_
    show lintegral (residual order rank keyed selection (input, pin key value clamp)) _ =
      lintegral (residual order rank keyed selection (input, pin key value clamp)) _
    refine lintegral_residual_congr order rank keyed selection input _ leftMeasurable
      rightMeasurable fun table agrees => ?_
    congr 1
    refine Pi.massProduct_congr fun other member => ?_
    have below : order.lt (rank other) (rank key) := by rw [leveled other member]; exact under
    obtain ⟨shown, fixed⟩ := fixedBelow other below
    have different : other ≠ key := fun same => order.irrefl _ (same ▸ below)
    rw [lintegral_clampedBody_fixed keyed selection other _ input fixed (measurable other member),
      agrees_pin_below agrees fixed different]
  · by_cases atKey : level = rank key
    · subst atKey
      let lower := lowerClamp order rank (rank key) clamp
      let constants : κ → ENNReal := fun other =>
        lintegral (clampedBody keyed selection (other, lower, (input, clamp))) (functions other)
      have lowered : ∀ value table, Agrees (pin key value clamp) table →
          lowerTable order rank (rank key) table = lower := fun value table agrees => by
        rw [lowerTable_agrees order rank agrees (pinnedFixed value)]
        funext other
        by_cases below : order.lt (rank other) (rank key)
        · show (if order.lt (rank other) (rank key) then pin key value clamp other else _) =
            (if order.lt (rank other) (rank key) then clamp other else _)
          rw [ite_eq_left below, ite_eq_left below,
            pin_other (fun same => order.irrefl _ (same ▸ below))]
        · show (if order.lt (rank other) (rank key) then pin key value clamp other else _) =
            (if order.lt (rank other) (rank key) then clamp other else _)
          rw [ite_eq_right below, ite_eq_right below]
      have factor : ∀ value other, other ∈ keys →
          lintegral (clampedBody keyed selection (other, lower, (input, pin key value clamp)))
            (functions other) =
            if other = key then functions key value else constants other := by
        intro value other member
        by_cases same : other = key
        · subst same
          rw [ite_eq_left rfl, lintegral_clampedBody_fixed keyed selection other _ input
            (pin_same other value clamp) (measurable other member)]
        · rw [ite_eq_right same, clampedBody_congr keyed selection other _ input
            (pin_other same value clamp)]
      have left : ∀ value, lintegral (pinned order rank keyed selection input key clamp value)
          (fun table => ENNReal.mul (test (lowerTable order rank (rank key) table))
            (Pi.massProduct keys fun other => functions other (table other))) =
          ENNReal.mul (test lower) (Pi.massProduct keys fun other =>
            if other = key then functions key value else constants other) := by
        intro value
        show lintegral (residual order rank keyed selection (input, pin key value clamp)) _ = _
        rw [residual_isLayered order rank keyed selection _ (rank key) keys distinctKeys leveled
          functions measurable test testMeasurable,
          lintegral_residual_congr order rank keyed selection input _
            (layer_measurable order rank keyed selection (input, pin key value clamp) (rank key) keys
              measurable testMeasurable).2
            (ENNRealMeasurable.constant _ (ENNReal.mul (test lower) (Pi.massProduct keys fun other =>
              if other = key then functions key value else constants other)))
            (fun table agrees => by
              rw [lowered value table agrees]
              congr 1
              exact Pi.massProduct_congr fun other member => factor value other member),
          lintegral_const, (residual_probability order rank keyed selection _).univ_eq_one,
          ENNReal.mul_one]
      have right : ∀ value, lintegral (pinned order rank keyed selection input key clamp value)
          (fun table => ENNReal.mul (test (lowerTable order rank (rank key) table))
            (Pi.massProduct keys fun other =>
              lintegral (clampedBody keyed selection
                (other, lowerTable order rank (rank key) table, (input, clamp))) (functions other))) =
          ENNReal.mul (test lower) (Pi.massProduct keys constants) := by
        intro value
        show lintegral (residual order rank keyed selection (input, pin key value clamp)) _ = _
        rw [lintegral_residual_congr order rank keyed selection input _ rightMeasurable
            (ENNRealMeasurable.constant _ (ENNReal.mul (test lower) (Pi.massProduct keys constants)))
            (fun table agrees => by rw [lowered value table agrees]),
          lintegral_const, (residual_probability order rank keyed selection _).univ_eq_one,
          ENNReal.mul_one]
      rw [show (fun value => lintegral (pinned order rank keyed selection input key clamp value) _) =
          _ from funext left,
        show (fun value => lintegral (pinned order rank keyed selection input key clamp value) _) =
          _ from funext right,
        lintegral_smul _ _ (Pi.massProduct_measurable keys fun other member => by
          by_cases same : other = key
          · simp only [same, ↓reduceIte]
            exact measurable key (same ▸ member)
          · simp only [same, ↓reduceIte]
            exact ENNRealMeasurable.constant _ _),
        lintegral_massProduct_single _ (selection.isProbability _) keys distinctKeys key
          (fun member => measurable key member) constants,
        lintegral_const, (selection.isProbability _).univ_eq_one, ENNReal.mul_one]
      congr 1
      refine Pi.massProduct_congr fun other member => ?_
      by_cases same : other = key
      · subst same
        rw [ite_eq_left rfl]
        show _ = lintegral (clampedBody keyed selection (other, lower, (input, clamp))) _
        rw [clampedBody_free keyed selection other lower input free]
      · exact ite_eq_right same
    · refine lintegral_congr _ fun value => ?_
      show lintegral (residual order rank keyed selection (input, pin key value clamp)) _ =
        lintegral (residual order rank keyed selection (input, pin key value clamp)) _
      rw [residual_isLayered order rank keyed selection _ level keys distinctKeys leveled functions
        measurable test testMeasurable]
      refine lintegral_congr _ fun table => ?_
      congr 1
      refine Pi.massProduct_congr fun other member => ?_
      have different : other ≠ key := fun same => atKey (by rw [← leveled other member, same])
      rw [clampedBody_congr keyed selection other _ input (pin_other different value clamp)]

theorem pin_overlay_measurable (key : κ) (bound : ι) (clamp : Masked κ β) :
    MeasurableMap (Space.product (maskedSpace κ target) target) (maskedSpace κ target)
      (fun point => pin key point.2 (overlay order rank bound clamp point.1)) := by
  refine Space.pi_measurable fun other => ?_
  by_cases same : other = key
  · have equal : (fun point : Masked κ β × β => pin key point.2 (overlay order rank bound clamp point.1) other) =
        fun point => Sum.inr point.2 := funext fun point => ite_eq_left same
    have inner : MeasurableMap (Space.product (maskedSpace κ target) target)
        (Space.sum (Space.discrete Unit) target)
        (fun point : Masked κ β × β => pin key point.2 (overlay order rank bound clamp point.1) other) := by
      rw [equal]
      exact MeasurableMap.comp (MeasurableMap.inr _ _) (Space.second_measurable _ _)
    exact inner
  · have equal : (fun point : Masked κ β × β => pin key point.2 (overlay order rank bound clamp point.1) other) =
        fun point => overlay order rank bound clamp point.1 other := funext fun point => ite_eq_right same
    have inner : MeasurableMap (Space.product (maskedSpace κ target) target)
        (Space.sum (Space.discrete Unit) target)
        (fun point : Masked κ β × β => pin key point.2 (overlay order rank bound clamp point.1) other) := by
      rw [equal]
      exact MeasurableMap.comp (MeasurableMap.comp (Space.coordinate_measurable
        (fun _ : κ => Space.sum (Space.discrete Unit) target) other)
        (overlay_measurable order rank bound clamp)) (Space.first_measurable _ _)
    exact inner

/-- The residual above a key: the clamp's own keys at or above the key's rank,
a lower table below it, and the key fixed to a value. -/
@[expose] noncomputable def upper (keyed : Keyed keySpace) (selection : Randomizer body)
    (input : α) (key : κ) (clamp : Masked κ β) :
    Kernel (Space.product (maskedSpace κ target) target) (Space.pi fun _ : κ => target) :=
  pullback (residual order rank keyed selection)
    (fun point => (input, pin key point.2 (overlay order rank (rank key) clamp point.1)))
    (Space.pair_measurable (MeasurableMap.constant _ _ input)
      (pin_overlay_measurable order rank key (rank key) clamp))

theorem lowerClamp_overlay (key : κ) (clamp : Masked κ β) (table : κ → β) :
    lowerClamp order rank (rank key)
        (overlay order rank (rank key) clamp (lowerTable order rank (rank key) table)) =
      lowerTable order rank (rank key) table := by
  funext other
  by_cases below : order.lt (rank other) (rank key)
  · show (if order.lt (rank other) (rank key) then
        (if order.lt (rank other) (rank key) then lowerTable order rank (rank key) table other
          else clamp other) else Sum.inl ()) = _
    rw [ite_eq_left below, ite_eq_left below]
  · show (if order.lt (rank other) (rank key) then _ else Sum.inl ()) = _
    rw [ite_eq_right below, lowerTable_above below]

/-- SPLIT. At a free key the residual is its table below the key, the body's
draw at the key from that table, and the residual above. -/
theorem lintegral_residual_split (keyed : Keyed keySpace) (selection : Randomizer body)
    (input : α) (clamp : Masked κ β) (key : κ) (free : clamp key = Sum.inl ())
    {test : β × (κ → β) → ENNReal}
    (measurable : ENNRealMeasurable (Space.product target (Space.pi fun _ : κ => target)) test) :
    lintegral (residual order rank keyed selection (input, clamp))
        (fun table => test (table key, table)) =
      lintegral (residual order rank keyed selection (input, clamp)) (fun table =>
        lintegral (body (key, lowerTable order rank (rank key) table, input)) (fun value =>
          lintegral (upper order rank keyed selection input key clamp
            (lowerTable order rank (rank key) table, value)) (fun other => test (value, other)))) := by
  have keyed' : ENNRealMeasurable (Space.pi fun _ : κ => target) (fun table => test (table key, table)) :=
    measurable.comp (Space.pair_measurable (Space.coordinate_measurable (fun _ : κ => target) key)
      (MeasurableMap.identity (Space.pi fun _ : κ => target)))
  have reclamped := congrArg (fun law => lintegral law (fun table => test (table key, table)))
    (residual_reclamp order rank keyed selection (rank key) input clamp)
  refine reclamped.trans ?_
  rw [Measure.lintegral_bind _ _ keyed']
  refine lintegral_congr _ fun table => ?_
  let lowered := overlay order rank (rank key) clamp (lowerTable order rank (rank key) table)
  have freeHere : lowered key = Sum.inl () := (ite_eq_right (order.irrefl _)).trans free
  have fixedBelow : ∀ other, order.lt (rank other) (rank key) →
      ∃ value, lowered other = Sum.inr value := fun other below =>
    ⟨table other, (ite_eq_left below).trans (lowerTable_below below table)⟩
  show lintegral (residual order rank keyed selection (input, lowered)) _ = _
  rw [residual_unfold order rank keyed selection input lowered key freeHere fixedBelow,
    Measure.lintegral_bind _ _ keyed', lowerClamp_overlay]
  refine lintegral_congr _ fun value => ?_
  show lintegral (residual order rank keyed selection (input, pin key value lowered)) _ =
    lintegral (residual order rank keyed selection (input, pin key value lowered)) _
  exact lintegral_residual_congr order rank keyed selection input _ keyed'
    (measurable.comp (Space.pair_measurable (MeasurableMap.constant _ _ value)
      (MeasurableMap.identity _)))
    fun other agrees => by rw [agrees key value (pin_same key value lowered)]

/-- PIN. Fixing a free key in a clamp that agrees with another at and above the
key's rank leaves the residual above the key as the other clamp's. -/
theorem lintegral_residual_pin (keyed : Keyed keySpace) (selection : Randomizer body)
    (input : α) (clamp other : Masked κ β) (key : κ)
    (same : ∀ entry, ¬order.lt (rank entry) (rank key) → other entry = clamp entry) (value : β)
    {test : (κ → β) → ENNReal} (measurable : ENNRealMeasurable (Space.pi fun _ : κ => target) test) :
    lintegral (residual order rank keyed selection (input, pin key value other)) test =
      lintegral (residual order rank keyed selection (input, other)) (fun table =>
        lintegral (upper order rank keyed selection input key clamp
          (lowerTable order rank (rank key) table, value)) test) := by
  have reclamped := congrArg (fun law => lintegral law test)
    (residual_reclamp order rank keyed selection (rank key) input (pin key value other))
  refine reclamped.trans ?_
  rw [Measure.lintegral_bind _ _ measurable]
  have overlaid : ∀ lower, overlay order rank (rank key) (pin key value other) lower =
      pin key value (overlay order rank (rank key) clamp lower) := fun lower => by
    funext entry
    by_cases below : order.lt (rank entry) (rank key)
    · have different : entry ≠ key := fun equal => order.irrefl _ (equal ▸ below)
      show (if order.lt (rank entry) (rank key) then lower entry else pin key value other entry) =
        pin key value (overlay order rank (rank key) clamp lower) entry
      rw [ite_eq_left below, pin_other different]
      exact (ite_eq_left below).symm
    · show (if order.lt (rank entry) (rank key) then lower entry else pin key value other entry) =
        pin key value (overlay order rank (rank key) clamp lower) entry
      rw [ite_eq_right below]
      by_cases equal : entry = key
      · subst equal
        rw [pin_same, pin_same]
      · rw [pin_other equal, pin_other equal, same entry below]
        exact (ite_eq_right below).symm
  have reads : (fun table => lintegral (reclamp order rank keyed selection (rank key) input
      (pin key value other) table) test) =
      fun table => (fun lower => lintegral (upper order rank keyed selection input key clamp
        (lower, value)) test) (lowerTable order rank (rank key) table) := by
    funext table
    show lintegral (residual order rank keyed selection
        (input, overlay order rank (rank key) (pin key value other) (lowerTable order rank (rank key) table))) test =
      lintegral (residual order rank keyed selection
        (input, pin key value (overlay order rank (rank key) clamp (lowerTable order rank (rank key) table)))) test
    rw [overlaid]
  rw [reads]
  exact lintegral_residual_lower order rank keyed selection input (rank key)
    (fun entry below => pin_other (fun equal => order.irrefl _ (equal ▸ below)) value other)
    ((Kernel.lintegral_measurable _ measurable).comp
      (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ value)))

include order rank in
/-- Some table agrees with any clamp. -/
theorem exists_agrees (keyed : Keyed keySpace) (selection : Randomizer body) (input : α)
    (clamp : Masked κ β) : ∃ table : κ → β, Agrees clamp table := by
  obtain ⟨seeds⟩ := Memo.uniformSequence_probability.nonempty
  exact ⟨_, recTable_agrees order rank keyed selection input clamp seeds⟩

/-- UNFOLD. A free key at which the clamp answers the body is drawn once from
that answer, then fixed. -/
theorem residual_answered (keyed : Keyed keySpace) (selection : Randomizer body) (input : α)
    (clamp : Masked κ β) (key : κ) (free : clamp key = Sum.inl ()) {answer : Measure target}
    (answers : ∀ table, Agrees clamp table →
      body (key, lowerTable order rank (rank key) table, input) = answer) :
    residual order rank keyed selection (input, clamp) =
      answer.bind (pinned order rank keyed selection input key clamp) := by
  obtain ⟨witness, witnessAgrees⟩ := exists_agrees order rank keyed selection input clamp
  have probability : answer.IsProbability := answers witness witnessAgrees ▸ selection.isProbability _
  refine Measure.ext_of_lintegral fun test measurable => ?_
  have paired : ENNRealMeasurable (Space.product target (Space.pi fun _ : κ => target))
      (fun point : β × (κ → β) => test point.2) :=
    measurable.comp (Space.second_measurable _ _)
  rw [Measure.lintegral_bind _ _ measurable]
  refine (lintegral_residual_split order rank keyed selection input clamp key free paired).trans ?_
  let above : Masked κ β × β → ENNReal := fun point =>
    lintegral (upper order rank keyed selection input key clamp point) test
  have aboveMeasurable : ENNRealMeasurable (Space.product (maskedSpace κ target) target) above :=
    Kernel.lintegral_measurable _ measurable
  let drawn : Kernel (maskedSpace κ target) target :=
    pullback body (fun lower => (key, lower, input))
      (Space.pair_measurable (MeasurableMap.constant _ keySpace key)
        (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ source input)))
  let fixed : Kernel (maskedSpace κ target) target :=
    pullback body (fun _ => (key, lowerTable order rank (rank key) witness, input))
      (MeasurableMap.constant _ _ _)
  have finite : ∀ kernel : Kernel (maskedSpace κ target) target,
      (∀ lower, (kernel lower).IsProbability) → IsSFinite kernel := fun kernel each =>
    IsFinite.toSFinite ⟨ENNReal.one, True.intro, fun lower => by
      rw [(each lower).univ_eq_one]
      exact ENNReal.le_refl _⟩
  have lowered : MeasurableMap (Space.pi fun _ : κ => target) (maskedSpace κ target)
      (lowerTable order rank (rank key)) := lowerTable_measurable order rank (rank key)
  have leftMeasurable : ENNRealMeasurable (Space.pi fun _ : κ => target) (fun table =>
      lintegral (body (key, lowerTable order rank (rank key) table, input)) (fun value =>
        above (lowerTable order rank (rank key) table, value))) :=
    (Kernel.lintegral_measurable_joint drawn (finite drawn fun _ => selection.isProbability _)
      (function := fun lower value => above (lower, value)) aboveMeasurable).comp lowered
  have rightMeasurable : ENNRealMeasurable (Space.pi fun _ : κ => target) (fun table =>
      lintegral answer (fun value => above (lowerTable order rank (rank key) table, value))) :=
    answers witness witnessAgrees ▸
      (Kernel.lintegral_measurable_joint fixed (finite fixed fun _ => selection.isProbability _)
        (function := fun lower value => above (lower, value)) aboveMeasurable).comp lowered
  refine (lintegral_residual_congr order rank keyed selection input clamp leftMeasurable rightMeasurable
    fun table agrees => by rw [answers table agrees]).trans ?_
  refine (lintegral_lintegral_swap _ answer
    (Measure.SFinite.ofFinite (residual_probability order rank keyed selection _).to_finite)
    (Measure.SFinite.ofFinite probability.to_finite)
    (function := fun point : (κ → β) × β => above (lowerTable order rank (rank key) point.1, point.2))
    (aboveMeasurable.comp (Space.pair_measurable
      (MeasurableMap.comp lowered (Space.first_measurable _ _)) (Space.second_measurable _ _)))).trans ?_
  exact lintegral_congr _ fun value =>
    (lintegral_residual_pin order rank keyed selection input clamp clamp key (fun _ _ => rfl) value
      measurable).symm

/-- Residuals agree where their bodies agree at every key and lower table. -/
theorem residual_apply_congr {γ : Type y} {other : Space γ}
    {right : Kernel (RecSource keySpace other target) target}
    (keyed : Keyed keySpace) (selection : Randomizer body) (rightSelection : Randomizer right)
    {input : α} {rightInput : γ} (clamp : Masked κ β)
    (equal : ∀ key lower, body (key, lower, input) = right (key, lower, rightInput)) :
    residual order rank keyed selection (input, clamp) =
      residual order rank keyed rightSelection (rightInput, clamp) :=
  piRec_apply_congr order rank keyed.encode keyed.injective _ _ fun key lower =>
    clampedBody_congr_body keyed selection rightSelection key lower clamp (equal key lower)

/-- The residual of the empty clamp is every layered probability law of the body. -/
theorem residual_free (keyed : Keyed keySpace) (selection : Randomizer body) (input : α)
    {measure : Measure (Space.pi fun _ : κ => target)} (probability : measure.IsProbability)
    (layered : IsLayered order rank body input measure) :
    residual order rank keyed selection (input, fun _ => Sum.inl ()) = measure := by
  refine IsLayered.ext (residual_isLayered order rank keyed selection _) ?_
    (residual_probability order rank keyed selection _) probability
  intro level keys distinctKeys leveled functions measurable test testMeasurable
  rw [layered level keys distinctKeys leveled functions measurable test testMeasurable]
  refine lintegral_congr _ fun table => ?_
  congr 1
  exact Pi.massProduct_congr fun key _ =>
    by rw [clampedBody_free keyed selection key _ input (clamp := fun _ => Sum.inl ()) rfl]

end Residual

end
end Probability.Measure.Kernel
