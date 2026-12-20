module

public import Probability.QuasiBorel.Domain.Powerdomain.Laws
public import Probability.QuasiBorel.Domain.Powerdomain.Probability
public import Probability.QuasiBorel.Measurable.Sum
public import Probability.Measure.Extended.Order
public import Probability.Measure.Extended.Ratio
public import Probability.QuasiBorel.Measurable.Positive

/-!
# The evidence-retaining normalizer

`N D = ⊥ + ((0, ∞) × P D) + ⊤`, with evidence in the positive reals
`Measure.Real.Positive`, carries the coproduct and product quasi-Borel
structure and the weighted-law order of VKS (arXiv v3, 29 July 2021, §4.5):
top is above every point, and the other points compare by their weighted laws
in `T D`, zero at bottom and `z p` at `(z, p)`. The order is not the product
order on evidence and posterior. A chain with a top stage has supremum top;
otherwise its supremum normalizes the supremum of its weighted laws, so a
constant bottom chain stays bottom and a chain of finite masses increasing to
infinity reaches top.

`normalize D : T D → N D` sends a law of mass zero to bottom, a law of infinite
mass to top, and a law of finite positive mass `z` to `(z, u / z)`, its
evidence read off the weights by `Positive.ofWeight`. It is continuous and
quasi-Borel: the mass fibers are measurable, `1 / z` is measurable on finite
positive weights, and the evidence is random because its weight is. Inversion
is not claimed continuous.

The random families of `N D` are its coproduct families, by name
(`normalized_random_iff`).

The laws of §3.2 hold: positive finite scaling multiplies evidence, scaling by
zero gives bottom and scaling a nonzero law by infinity gives top, a law of mass
one normalizes to evidence one and itself, and normalization after bind is
normalization of the evidence times the posterior's bind.

Not claimed: a bind on `N D`. `∞δ_a` and `∞δ_b` both normalize to top, and a
continuation with `k a = 0` and `k b = δ_e` separates their binds
(`no_normalized_bind`), so `normalize` is not a monad morphism.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Powerdomain

public section

open Probability.Domain
open Probability.Measure hiding Space
open Probability.Measure.Real (borel Carrier volume Positive)
open Probability.Real (ENNReal)
open Probability.QuasiBorel.SFinite (realSource weightSpace)
open Probability.QuasiBorel.Domain.Predomain hiding kleisli strength

universe v w

variable {D : Predomain.{0, v} realSource} {E : Predomain.{0, w} realSource}

/-! ### The space -/

/-- The space of `N D = ⊥ + ((0, ∞) × P D) + ⊤`. -/
@[expose] noncomputable def normalizedSpace (D : Predomain.{0, v} realSource) :
    Space realSource :=
  Space.sum (Space.terminal realSource)
    (Space.sum (Space.product (positiveSpace borel) (probability D).space)
      (Space.terminal realSource))

/-- The random families of `N D`, by name: the coproduct families. -/
theorem normalized_random_iff (family : Carrier → (normalizedSpace D).Carrier) :
    (normalizedSpace D).Random family ↔
      SumRandom (Space.terminal realSource)
        (Space.sum (Space.product (positiveSpace borel) (probability D).space)
          (Space.terminal realSource)) family :=
  Iff.rfl

namespace Normalized

/-! ### Points and weighted laws -/

/-- No evidence: the normalization of a law of mass zero. -/
@[expose] def bottom (D : Predomain.{0, v} realSource) : (normalizedSpace D).Carrier :=
  Sum.inl ()

/-- Infinite evidence: the normalization of a law of infinite mass. -/
@[expose] def top (D : Predomain.{0, v} realSource) : (normalizedSpace D).Carrier :=
  Sum.inr (Sum.inr ())

/-- Finite positive evidence `z` and a posterior `p`. -/
@[expose] def ordinary (evidence : Positive)
    (posterior : (probability D).space.Carrier) : (normalizedSpace D).Carrier :=
  Sum.inr (Sum.inl (evidence, posterior))

theorem bottom_ne_top : bottom D ≠ top D := by
  intro equal
  cases equal

theorem ordinary_ne_top (evidence : Positive)
    (posterior : (probability D).space.Carrier) : ordinary evidence posterior ≠ top D := by
  intro equal
  cases equal

/-- The weighted law `z p` of an ordinary point, a quasi-Borel morphism. -/
@[expose] noncomputable def ordinaryLaw (D : Predomain.{0, v} realSource) :
    QuasiBorel.Hom (Space.product (positiveSpace borel) (probability D).space)
      (powerdomain D).space :=
  QuasiBorel.Hom.comp (scale D).val
    (Space.pair
      (QuasiBorel.Hom.comp (positiveWeight borel)
        (Space.first (positiveSpace borel) (probability D).space))
      (QuasiBorel.Hom.comp (forget (powerdomain D) (massOne D)).val
        (Space.second (positiveSpace borel) (probability D).space)))

/-- The weighted law of a point below top: zero at bottom and `z p` at `(z, p)`.
Top has no weighted law; it reads as zero, and the order treats it apart. It is
a quasi-Borel morphism and not monotone at top. -/
@[expose] noncomputable def law (D : Predomain.{0, v} realSource) :
    QuasiBorel.Hom (normalizedSpace D) (powerdomain D).space :=
  Space.copair (QuasiBorel.Hom.constant (Space.terminal realSource) (powerdomain D).space (zero D))
    (Space.copair (ordinaryLaw D)
      (QuasiBorel.Hom.constant (Space.terminal realSource) (powerdomain D).space (zero D)))

theorem law_bottom : law D (bottom D) = zero D :=
  rfl

theorem law_top : law D (top D) = zero D :=
  rfl

theorem law_ordinary (evidence : Positive)
    (posterior : (probability D).space.Carrier) :
    law D (ordinary evidence posterior) = scale D (evidence.weight, posterior.val) :=
  congrArg (fun weight => scale D (weight, posterior.val)) (positiveWeight_apply borel evidence)

theorem mass_law_ordinary (evidence : Positive)
    (posterior : (probability D).space.Carrier) :
    mass D (law D (ordinary evidence posterior)) = evidence.weight := by
  rw [law_ordinary]
  exact (mass_scale evidence.weight posterior.val).trans
    ((congrArg (ENNReal.mul evidence.weight)
      ((massOne_holds D posterior.val).mp posterior.property)).trans
      (ENNReal.mul_one evidence.weight))

theorem mass_law_finite (point : (normalizedSpace D).Carrier) :
    ENNReal.Finite (mass D (law D point)) := by
  match point with
  | Sum.inl _ => exact (functional_zero (Hom.constant D weight ENNReal.one)) ▸ True.intro
  | Sum.inr (Sum.inl (evidence, posterior)) =>
      exact (mass_law_ordinary evidence posterior) ▸ evidence.weight_finite
  | Sum.inr (Sum.inr _) => exact (functional_zero (Hom.constant D weight ENNReal.one)) ▸ True.intro

/-! ### The order -/

/-- The weighted-law order: top is above every point, and points below top
compare by their weighted laws in `T D`. -/
def le (left right : (normalizedSpace D).Carrier) : Prop :=
  right = top D ∨ (left ≠ top D ∧ (powerdomain D).order.le (law D left) (law D right))

theorem le_of_ne_top {left right : (normalizedSpace D).Carrier} (below : le left right)
    (notTop : right ≠ top D) :
    left ≠ top D ∧ (powerdomain D).order.le (law D left) (law D right) :=
  below.resolve_left notTop

/-! ### Normalization -/

/-- The posterior point `(z, u / z)` of a law of finite positive mass `z`. -/
noncomputable def ordinaryOf (point : (powerdomain D).space.Carrier)
    (nonzero : mass D point ≠ ENNReal.zero) (finite : ENNReal.Finite (mass D point)) :
    (normalizedSpace D).Carrier :=
  ordinary (Positive.ofWeight (mass D point) nonzero finite)
    ⟨scale D (ENNReal.densityRatio ENNReal.one (mass D point), point),
      (massOne_holds D _).mpr
        ((mass_scale _ point).trans (ENNReal.densityRatio_one_mul finite nonzero))⟩

theorem ordinaryOf_congr {left right : (powerdomain D).space.Carrier} (equal : left = right)
    (leftNonzero : mass D left ≠ ENNReal.zero) (leftFinite : ENNReal.Finite (mass D left))
    (rightNonzero : mass D right ≠ ENNReal.zero) (rightFinite : ENNReal.Finite (mass D right)) :
    ordinaryOf left leftNonzero leftFinite = ordinaryOf right rightNonzero rightFinite := by
  subst equal
  rfl

open Classical in
/-- Normalization: bottom at mass zero, top at infinite mass, and otherwise the
mass with the law scaled by its reciprocal. -/
@[expose] noncomputable def normalizeValue (D : Predomain.{0, v} realSource)
    (point : (powerdomain D).space.Carrier) : (normalizedSpace D).Carrier :=
  if empty : mass D point = ENNReal.zero then bottom D
  else if infinite : mass D point = ENNReal.top then top D
  else ordinaryOf point empty (ENNReal.finite_iff_ne_top.mpr infinite)

theorem normalizeValue_of_zero {point : (powerdomain D).space.Carrier}
    (empty : mass D point = ENNReal.zero) : normalizeValue D point = bottom D :=
  dite_eq_left empty

theorem normalizeValue_of_top {point : (powerdomain D).space.Carrier}
    (infinite : mass D point = ENNReal.top) : normalizeValue D point = top D := by
  have notZero : mass D point ≠ ENNReal.zero := fun equal => by
    rw [infinite] at equal
    cases equal
  unfold normalizeValue
  rw [dite_eq_right notZero, dite_eq_left infinite]

theorem normalizeValue_of_ordinary {point : (powerdomain D).space.Carrier}
    (nonzero : mass D point ≠ ENNReal.zero) (finite : ENNReal.Finite (mass D point)) :
    normalizeValue D point = ordinaryOf point nonzero finite := by
  unfold normalizeValue
  rw [dite_eq_right nonzero, dite_eq_right (ENNReal.finite_iff_ne_top.mp finite)]

theorem normalizeValue_eq_top_iff (point : (powerdomain D).space.Carrier) :
    normalizeValue D point = top D ↔ mass D point = ENNReal.top := by
  constructor
  · intro equal
    by_cases empty : mass D point = ENNReal.zero
    · rw [normalizeValue_of_zero empty] at equal
      exact (bottom_ne_top equal).elim
    · by_cases infinite : mass D point = ENNReal.top
      · exact infinite
      · rw [normalizeValue_of_ordinary empty (ENNReal.finite_iff_ne_top.mpr infinite)] at equal
        exact (ordinary_ne_top _ _ equal).elim
  · exact normalizeValue_of_top

/-! ### Normalization and weighted laws -/

/-- Normalization loses nothing below infinite mass. -/
theorem law_normalizeValue (point : (powerdomain D).space.Carrier)
    (finite : mass D point ≠ ENNReal.top) : law D (normalizeValue D point) = point := by
  by_cases empty : mass D point = ENNReal.zero
  · rw [normalizeValue_of_zero empty, law_bottom]
    exact (eq_zero_of_mass_zero point empty).symm
  · rw [normalizeValue_of_ordinary empty (ENNReal.finite_iff_ne_top.mpr finite)]
    unfold ordinaryOf
    refine (law_ordinary _ _).trans ?_
    rw [Positive.weight_ofWeight]
    exact scale_densityRatio (ENNReal.finite_iff_ne_top.mpr finite) empty point

/-- A point below top is the normalization of its weighted law. -/
theorem normalizeValue_law (point : (normalizedSpace D).Carrier) (notTop : point ≠ top D) :
    normalizeValue D (law D point) = point := by
  match point with
  | Sum.inl () => exact normalizeValue_of_zero (functional_zero _)
  | Sum.inr (Sum.inl (evidence, posterior)) =>
      have massEqual := mass_law_ordinary evidence posterior
      rw [normalizeValue_of_ordinary (massEqual ▸ evidence.weight_ne_zero)
        (massEqual ▸ evidence.weight_finite)]
      show ordinary _ _ = ordinary evidence posterior
      have evidenceEqual : Positive.ofWeight (mass D (law D (ordinary evidence posterior)))
          (massEqual ▸ evidence.weight_ne_zero) (massEqual ▸ evidence.weight_finite) = evidence :=
        Positive.weight_injective ((Positive.weight_ofWeight _ _ _).trans massEqual)
      refine congrArg Sum.inr (congrArg Sum.inl (Prod.ext evidenceEqual (Subtype.ext ?_)))
      show scale D (ENNReal.densityRatio ENNReal.one (mass D (law D (ordinary evidence posterior))),
        law D (ordinary evidence posterior)) = posterior.val
      rw [massEqual, law_ordinary, scale_scale, ENNReal.densityRatio_one_mul evidence.weight_finite
        evidence.weight_ne_zero, scale_one]
  | Sum.inr (Sum.inr ()) => exact (notTop rfl).elim

/-! ### The predomain laws -/

theorem le_refl (point : (normalizedSpace D).Carrier) : le point point := by
  by_cases isTop : point = top D
  · exact Or.inl isTop
  · exact Or.inr ⟨isTop, (powerdomain D).order.refl _⟩

theorem le_trans {first second third : (normalizedSpace D).Carrier}
    (lower : le first second) (upper : le second third) : le first third := by
  by_cases thirdTop : third = top D
  · exact Or.inl thirdTop
  · have upperLaw := le_of_ne_top upper thirdTop
    have lowerLaw := le_of_ne_top lower upperLaw.1
    exact Or.inr ⟨lowerLaw.1, (powerdomain D).order.trans lowerLaw.2 upperLaw.2⟩

/-- Equal weighted laws have equal masses, so equal evidence and posterior. -/
theorem le_antisymm {left right : (normalizedSpace D).Carrier}
    (below : le left right) (above : le right left) : left = right := by
  by_cases rightTop : right = top D
  · by_cases leftTop : left = top D
    · rw [leftTop, rightTop]
    · exact ((le_of_ne_top above leftTop).1 rightTop).elim
  · have belowLaw := le_of_ne_top below rightTop
    have equal := (powerdomain D).order.antisymm belowLaw.2 (le_of_ne_top above belowLaw.1).2
    rw [← normalizeValue_law left belowLaw.1, ← normalizeValue_law right rightTop, equal]

open Classical in
/-- The supremum of a chain: top if a stage is top, and otherwise the
normalization of the supremum of the weighted laws. -/
noncomputable def sup (chain : Nat → (normalizedSpace D).Carrier)
    (increasing : ∀ i j, i ≤ j → le (chain i) (chain j)) : (normalizedSpace D).Carrier :=
  if reached : ∃ index, chain index = top D then top D
  else
    normalizeValue D ((powerdomain D).order.sup (fun index => law D (chain index))
      (fun i j below => (le_of_ne_top (increasing i j below)
        (fun equal => reached ⟨j, equal⟩)).2))

theorem le_sup (chain : Nat → (normalizedSpace D).Carrier)
    (increasing : ∀ i j, i ≤ j → le (chain i) (chain j)) (index : Nat) :
    le (chain index) (sup chain increasing) := by
  unfold sup
  split
  · exact Or.inl rfl
  · rename_i reached
    generalize hsup : (powerdomain D).order.sup _ _ = total
    by_cases infinite : mass D total = ENNReal.top
    · exact Or.inl (normalizeValue_of_top infinite)
    · refine Or.inr ⟨fun equal => reached ⟨index, equal⟩, ?_⟩
      rw [law_normalizeValue total infinite, ← hsup]
      exact (powerdomain D).order.below_sup (fun index => law D (chain index)) _ index

theorem sup_le (chain : Nat → (normalizedSpace D).Carrier)
    (increasing : ∀ i j, i ≤ j → le (chain i) (chain j)) (bound : (normalizedSpace D).Carrier)
    (upper : ∀ index, le (chain index) bound) : le (sup chain increasing) bound := by
  by_cases boundTop : bound = top D
  · exact Or.inl boundTop
  · have notReached : ¬ ∃ index, chain index = top D :=
      fun ⟨index, equal⟩ => (le_of_ne_top (upper index) boundTop).1 equal
    unfold sup
    rw [dite_eq_right notReached]
    generalize hsup : (powerdomain D).order.sup _ _ = total
    have below : (powerdomain D).order.le total (law D bound) := by
      rw [← hsup]
      exact (powerdomain D).order.sup_least _ _ _ (fun index => (le_of_ne_top (upper index) boundTop).2)
    have finite : mass D total ≠ ENNReal.top := fun infinite => by
      have massBelow : ENNReal.le (mass D total) (mass D (law D bound)) :=
        (mass D).property.monotone below
      rw [infinite] at massBelow
      exact ENNReal.finite_iff_ne_top.mp (mass_law_finite bound)
        (ENNReal.le_antisymm (ENNReal.le_top _) massBelow)
    refine Or.inr ⟨fun equal => finite ((normalizeValue_eq_top_iff total).mp equal), ?_⟩
    rw [law_normalizeValue total finite]
    exact below

/-- The weighted-law order and its suprema. -/
@[expose] noncomputable def order (D : Predomain.{0, v} realSource) :
    CPO (normalizedSpace D).Carrier where
  le := le
  refl := le_refl
  trans := le_trans
  antisymm := le_antisymm
  sup := sup
  below_sup := le_sup
  sup_least := sup_le

/-! ### Continuity of normalization -/

theorem normalize_monotone {left right : (powerdomain D).space.Carrier}
    (below : (powerdomain D).order.le left right) :
    le (normalizeValue D left) (normalizeValue D right) := by
  by_cases infinite : mass D right = ENNReal.top
  · exact Or.inl (normalizeValue_of_top infinite)
  · have leftFinite : mass D left ≠ ENNReal.top := fun leftInfinite => by
      have massBelow : ENNReal.le (mass D left) (mass D right) := (mass D).property.monotone below
      rw [leftInfinite] at massBelow
      exact infinite (ENNReal.le_antisymm (ENNReal.le_top _) massBelow)
    refine Or.inr ⟨fun equal => leftFinite ((normalizeValue_eq_top_iff left).mp equal), ?_⟩
    rw [law_normalizeValue left leftFinite, law_normalizeValue right infinite]
    exact below

/-- `normalize_chain`, Pro §3.1: normalization preserves chain suprema. -/
theorem normalize_chain (chain : Nat → (powerdomain D).space.Carrier)
    (increasing : (powerdomain D).order.Chain chain) :
    normalizeValue D ((powerdomain D).order.sup chain increasing) =
      sup (fun index => normalizeValue D (chain index))
        (fun i j below => normalize_monotone (increasing i j below)) := by
  unfold sup
  split
  · rename_i reached
    obtain ⟨index, isTop⟩ := reached
    apply normalizeValue_of_top
    have massBelow : ENNReal.le (mass D (chain index))
        (mass D ((powerdomain D).order.sup chain increasing)) :=
      (mass D).property.monotone ((powerdomain D).order.below_sup chain increasing index)
    rw [(normalizeValue_eq_top_iff _).mp isTop] at massBelow
    exact ENNReal.le_antisymm (ENNReal.le_top _) massBelow
  · rename_i reached
    apply congrArg (normalizeValue D)
    apply CPO.sup_congr
    funext index
    exact (law_normalizeValue (chain index)
      (fun infinite => reached ⟨index, normalizeValue_of_top infinite⟩)).symm

/-! ### Random families -/

theorem top_measurable {family : Carrier → (normalizedSpace D).Carrier}
    (accepted : (normalizedSpace D).Random family) :
    borel.Measurable (fun seed => family seed = top D) := by
  have inner : (Space.sum (Space.product (positiveSpace borel) (probability D).space)
      (Space.terminal realSource)).toMeasurable.Measurable
      (fun point => point = Sum.inr ()) := by
    intro random innerAccepted
    have region : (Probability.Measure.Space.sum
        (Space.product (positiveSpace borel) (probability D).space).toMeasurable
        (Space.terminal realSource).toMeasurable).Measurable
        (fun point : Sum (Positive × (probability D).space.Carrier) Unit =>
          point = Sum.inr ()) := by
      constructor
      · have empty : Set.preimage Sum.inl
            (fun point : Sum (Positive × (probability D).space.Carrier) Unit =>
              point = Sum.inr ()) = Set.empty :=
          Set.ext (fun _ => ⟨fun equal => (by cases equal), False.elim⟩)
        rw [empty]
        exact Probability.Measure.Space.empty _
      · have whole : Set.preimage Sum.inr
            (fun point : Sum (Positive × (probability D).space.Carrier) Unit =>
              point = Sum.inr ()) = Set.univ :=
          Set.ext (fun _ => ⟨fun _ => True.intro, fun _ => rfl⟩)
        rw [whole]
        exact Probability.Measure.Space.univ _
    exact SumRandom.measurable innerAccepted region
  have outer : (Probability.Measure.Space.sum (Space.terminal realSource).toMeasurable
      (Space.sum (Space.product (positiveSpace borel) (probability D).space)
        (Space.terminal realSource)).toMeasurable).Measurable
      (fun point : (normalizedSpace D).Carrier => point = top D) := by
    constructor
    · have empty : Set.preimage Sum.inl
          (fun point : (normalizedSpace D).Carrier => point = top D) = Set.empty :=
        Set.ext (fun _ => ⟨fun equal => (by cases equal), False.elim⟩)
      rw [empty]
      exact Probability.Measure.Space.empty _
    · have same : Set.preimage Sum.inr
          (fun point : (normalizedSpace D).Carrier => point = top D) =
          (fun point => point = Sum.inr ()) :=
        Set.ext (fun _ => ⟨fun equal => Sum.inr.inj equal, fun equal => equal ▸ rfl⟩)
      rw [same]
      exact @inner
  exact SumRandom.measurable accepted outer

open Classical in
/-- Normalization is quasi-Borel: measurable mass fibers, measurable `1 / z`
on finite positive weights, and scaling of accepted pairs. -/
theorem normalize_random {family : Carrier → (powerdomain D).space.Carrier}
    (accepted : (powerdomain D).space.Random family) :
    (normalizedSpace D).Random (fun seed => normalizeValue D (family seed)) := by
  have massRandom : weightSpace.Random (fun seed => mass D (family seed)) :=
    (mass D).val.map_random accepted
  have massMeasurable := ENNRealMeasurable.of_measurableMap massRandom
  have zeroMeasurable : borel.Measurable (fun seed => mass D (family seed) = ENNReal.zero) :=
    massMeasurable.singleton ENNReal.zero
  have topMeasurable : borel.Measurable (fun seed => mass D (family seed) = ENNReal.top) :=
    massMeasurable.singleton ENNReal.top
  let good := fun point : (powerdomain D).space.Carrier =>
    mass D point ≠ ENNReal.zero ∧ mass D point ≠ ENNReal.top
  have regionMeasurable : borel.Measurable (fun seed => good (family seed)) :=
    borel.inter (borel.complement zeroMeasurable) (borel.complement topMeasurable)
  have glue : ∀ ordinaryFamily : Carrier → (normalizedSpace D).Carrier,
      (normalizedSpace D).Random ordinaryFamily →
      (∀ seed (empty : mass D (family seed) ≠ ENNReal.zero)
        (infinite : mass D (family seed) ≠ ENNReal.top),
        ordinaryOf (family seed) empty (ENNReal.finite_iff_ne_top.mpr infinite) =
          ordinaryFamily seed) →
      (normalizedSpace D).Random (fun seed => normalizeValue D (family seed)) := by
    intro ordinaryFamily ordinaryRandom agree
    have shape : (fun seed => normalizeValue D (family seed)) = fun seed =>
        if mass D (family seed) = ENNReal.zero then bottom D
        else if mass D (family seed) = ENNReal.top then top D else ordinaryFamily seed := by
      funext seed
      by_cases empty : mass D (family seed) = ENNReal.zero
      · rw [ite_eq_left empty, normalizeValue_of_zero empty]
      · by_cases infinite : mass D (family seed) = ENNReal.top
        · rw [ite_eq_right empty, ite_eq_left infinite, normalizeValue_of_top infinite]
        · rw [ite_eq_right empty, ite_eq_right infinite,
            normalizeValue_of_ordinary empty (ENNReal.finite_iff_ne_top.mpr infinite)]
          exact agree seed empty infinite
    rw [shape]
    exact Space.ite_random zeroMeasurable ((normalizedSpace D).constant _)
      (Space.ite_random topMeasurable ((normalizedSpace D).constant _) ordinaryRandom)
  by_cases somewhere : ∃ seed, good (family seed)
  · obtain ⟨anchor, anchorGood⟩ := somewhere
    let moved : Carrier → (powerdomain D).space.Carrier :=
      fun seed => if good (family seed) then family seed else family anchor
    have movedRandom : (powerdomain D).space.Random moved :=
      Space.ite_random regionMeasurable accepted ((powerdomain D).space.constant (family anchor))
    have movedGood : ∀ seed, good (moved seed) := by
      intro seed
      show good (if good (family seed) then family seed else family anchor)
      split
      · assumption
      · exact anchorGood
    have movedMass : weightSpace.Random (fun seed => mass D (moved seed)) :=
      (mass D).val.map_random movedRandom
    have ratioRandom : weightSpace.Random
        (fun seed => ENNReal.densityRatio ENNReal.one (mass D (moved seed))) :=
      (ENNRealMeasurable.densityRatio (ENNRealMeasurable.constant borel ENNReal.one)
        (ENNRealMeasurable.of_measurableMap movedMass)).measurableMap
    have posteriorRandom : (powerdomain D).space.Random
        (fun seed => scale D (ENNReal.densityRatio ENNReal.one (mass D (moved seed)), moved seed)) :=
      (scale D).val.map_random (random := fun seed =>
        (ENNReal.densityRatio ENNReal.one (mass D (moved seed)), moved seed))
        ⟨ratioRandom, movedRandom⟩
    have evidenceRandom : (positiveSpace borel).Random (fun seed =>
        Positive.ofWeight (mass D (moved seed)) (movedGood seed).1
          (ENNReal.finite_iff_ne_top.mpr (movedGood seed).2)) := by
      apply (positiveSpace_random_iff_weight borel _).mpr
      have weights : (fun seed => (Positive.ofWeight (mass D (moved seed)) (movedGood seed).1
          (ENNReal.finite_iff_ne_top.mpr (movedGood seed).2)).weight) =
          fun seed => mass D (moved seed) :=
        funext fun seed => Positive.weight_ofWeight _ _ _
      rw [weights]
      exact @movedMass
    let ordinaryFamily : Carrier → (normalizedSpace D).Carrier := fun seed =>
      ordinaryOf (moved seed) (movedGood seed).1
        (ENNReal.finite_iff_ne_top.mpr (movedGood seed).2)
    have ordinaryRandom : (normalizedSpace D).Random ordinaryFamily :=
      SumRandom.inr (SumRandom.inl
        (left := Space.product (positiveSpace borel) (probability D).space)
        (right := Space.terminal realSource)
        (random := fun seed =>
          (Positive.ofWeight (mass D (moved seed)) (movedGood seed).1
              (ENNReal.finite_iff_ne_top.mpr (movedGood seed).2),
            (⟨scale D (ENNReal.densityRatio ENNReal.one (mass D (moved seed)), moved seed),
              (massOne_holds D _).mpr ((mass_scale _ (moved seed)).trans
                (ENNReal.densityRatio_one_mul
                  (ENNReal.finite_iff_ne_top.mpr (movedGood seed).2) (movedGood seed).1))⟩ :
              (probability D).space.Carrier)))
        ⟨evidenceRandom, posteriorRandom⟩)
    exact glue ordinaryFamily ordinaryRandom (fun seed empty infinite =>
      ordinaryOf_congr (ite_eq_left (⟨empty, infinite⟩ : good (family seed))).symm _ _ _ _)
  · exact glue (fun _ => bottom D) ((normalizedSpace D).constant _)
      (fun seed empty infinite => (somewhere ⟨seed, empty, infinite⟩).elim)

theorem normalizeValue_eq_bottom_iff (point : (powerdomain D).space.Carrier) :
    normalizeValue D point = bottom D ↔ mass D point = ENNReal.zero := by
  constructor
  · intro equal
    by_cases empty : mass D point = ENNReal.zero
    · exact empty
    · by_cases infinite : mass D point = ENNReal.top
      · rw [normalizeValue_of_top infinite] at equal
        exact (bottom_ne_top equal.symm).elim
      · rw [normalizeValue_of_ordinary empty (ENNReal.finite_iff_ne_top.mpr infinite)] at equal
        cases equal
  · exact normalizeValue_of_zero

open Classical in
/-- `random_sup`: top on the measurable set where some stage is top, and
elsewhere the normalized random supremum of the weighted laws, extended by zero
on that set. -/
theorem normalized_random_sup (chain : Nat → Carrier → (normalizedSpace D).Carrier)
    (increasing : ∀ seed, (order D).Chain (fun index => chain index seed))
    (accepted : ∀ index, (normalizedSpace D).Random (chain index)) :
    (normalizedSpace D).Random
      (fun seed => (order D).sup (fun index => chain index seed) (increasing seed)) := by
  let reached := fun seed => ∃ index, chain index seed = top D
  have reachedMeasurable : borel.Measurable reached :=
    borel.iUnion (fun index => top_measurable (accepted index))
  let stage := fun index seed => if reached seed then zero D else law D (chain index seed)
  have stageRandom : ∀ index, (powerdomain D).space.Random (stage index) := fun index =>
    Space.ite_random reachedMeasurable ((powerdomain D).space.constant (zero D))
      ((law D).map_random (accepted index))
  have stageChain : ∀ seed, (powerdomain D).order.Chain (fun index => stage index seed) := by
    intro seed first second below
    by_cases isReached : reached seed
    · show (powerdomain D).order.le (if reached seed then zero D else law D (chain first seed))
        (if reached seed then zero D else law D (chain second seed))
      rw [ite_eq_left isReached, ite_eq_left isReached]
      exact (powerdomain D).order.refl _
    · show (powerdomain D).order.le (if reached seed then zero D else law D (chain first seed))
        (if reached seed then zero D else law D (chain second seed))
      rw [ite_eq_right isReached, ite_eq_right isReached]
      exact (le_of_ne_top (increasing seed first second below)
        (fun equal => isReached ⟨second, equal⟩)).2
  have normalRandom := normalize_random ((powerdomain D).random_sup stage stageChain stageRandom)
  have shape : (fun seed => (order D).sup (fun index => chain index seed) (increasing seed)) =
      fun seed => if reached seed then top D else
        normalizeValue D ((powerdomain D).order.sup (fun index => stage index seed) (stageChain seed)) := by
    funext seed
    show sup (fun index => chain index seed) (increasing seed) = _
    unfold sup
    by_cases isReached : reached seed
    · rw [dite_eq_left isReached, ite_eq_left isReached]
    · rw [dite_eq_right isReached, ite_eq_right isReached]
      apply congrArg (normalizeValue D)
      apply CPO.sup_congr
      funext index
      exact (ite_eq_right isReached).symm
  rw [shape]
  exact Space.ite_random reachedMeasurable ((normalizedSpace D).constant _) normalRandom

end Normalized

end

end Probability.QuasiBorel.Domain.Powerdomain

namespace Probability.QuasiBorel.Domain.Predomain

public section

open Probability.QuasiBorel.SFinite (realSource)

universe v

/-- `N D = ⊥ + ((0, ∞) × P D) + ⊤`, the evidence-retaining result object, with
the weighted-law order. -/
@[expose] noncomputable def normalized (D : Predomain.{0, v} realSource) : Predomain realSource where
  space := Powerdomain.normalizedSpace D
  order := Powerdomain.Normalized.order D
  random_sup := Powerdomain.Normalized.normalized_random_sup

end

end Probability.QuasiBorel.Domain.Predomain

namespace Probability.QuasiBorel.Domain.Powerdomain

public section

open Probability.Domain
open Probability.Measure.Real (Positive)
open Probability.Real (ENNReal)
open Probability.QuasiBorel.SFinite (realSource)
open Probability.QuasiBorel.Domain.Predomain hiding kleisli strength

universe v w

variable {D : Predomain.{0, v} realSource} {E : Predomain.{0, w} realSource}

/-- Normalization `T D → N D`, continuous and quasi-Borel. -/
@[expose] noncomputable def normalize (D : Predomain.{0, v} realSource) :
    Hom (powerdomain D) (normalized D) :=
  ⟨{ toFun := Normalized.normalizeValue D
     map_random := fun accepted => Normalized.normalize_random accepted },
   { monotone := Normalized.normalize_monotone
     preserves := Normalized.normalize_chain }⟩

theorem normalize_apply (point : (powerdomain D).space.Carrier) :
    normalize D point = Normalized.normalizeValue D point :=
  rfl

/-! ### The order, read on named points -/

theorem Normalized.bottom_le (point : (normalized D).space.Carrier) :
    (normalized D).order.le (Normalized.bottom D) point := by
  by_cases isTop : point = Normalized.top D
  · exact Or.inl isTop
  · exact Or.inr ⟨Normalized.bottom_ne_top, (pointed D).below _⟩

theorem Normalized.le_top (point : (normalized D).space.Carrier) :
    (normalized D).order.le point (Normalized.top D) :=
  Or.inl rfl

theorem Normalized.top_le_iff (point : (normalized D).space.Carrier) :
    (normalized D).order.le (Normalized.top D) point ↔ point = Normalized.top D :=
  ⟨fun below => below.elim id (fun law => (law.1 rfl).elim), Or.inl⟩

theorem Normalized.ordinary_not_le_bottom (evidence : Positive)
    (posterior : (probability D).space.Carrier) :
    ¬ (normalized D).order.le (Normalized.ordinary evidence posterior) (Normalized.bottom D) := by
  intro below
  have lawBelow := (Normalized.le_of_ne_top below Normalized.bottom_ne_top).2
  have massBelow : ENNReal.le (mass D (Normalized.law D (Normalized.ordinary evidence posterior)))
      (mass D (Normalized.law D (Normalized.bottom D))) := (mass D).property.monotone lawBelow
  rw [Normalized.mass_law_ordinary, Normalized.law_bottom,
    show mass D (zero D) = ENNReal.zero from functional_zero _] at massBelow
  exact evidence.weight_ne_zero (ENNReal.le_antisymm massBelow (ENNReal.zero_le _))

theorem Normalized.ordinary_le_ordinary_iff (leftEvidence rightEvidence : Positive)
    (leftPosterior rightPosterior : (probability D).space.Carrier) :
    (normalized D).order.le (Normalized.ordinary leftEvidence leftPosterior)
        (Normalized.ordinary rightEvidence rightPosterior) ↔
      (powerdomain D).order.le (scale D (leftEvidence.weight, leftPosterior.val))
        (scale D (rightEvidence.weight, rightPosterior.val)) := by
  rw [← Normalized.law_ordinary, ← Normalized.law_ordinary]
  exact ⟨fun below => (Normalized.le_of_ne_top below (Normalized.ordinary_ne_top _ _)).2,
   fun below => Or.inr ⟨Normalized.ordinary_ne_top _ _, below⟩⟩

/-! ### The laws of §3.2 -/

theorem normalize_scale_zero (point : (powerdomain D).space.Carrier) :
    normalize D (scale D (ENNReal.zero, point)) = Normalized.bottom D :=
  Normalized.normalizeValue_of_zero ((mass_scale _ point).trans (ENNReal.zero_mul _))

theorem normalize_scale_top (point : (powerdomain D).space.Carrier)
    (nonzero : mass D point ≠ ENNReal.zero) :
    normalize D (scale D (ENNReal.top, point)) = Normalized.top D :=
  Normalized.normalizeValue_of_top ((mass_scale _ point).trans (ENNReal.top_mul_of_ne_zero nonzero))

theorem normalize_scale_bottom (factor : Positive) (point : (powerdomain D).space.Carrier)
    (empty : normalize D point = Normalized.bottom D) :
    normalize D (scale D (factor.weight, point)) = Normalized.bottom D :=
  Normalized.normalizeValue_of_zero ((mass_scale _ point).trans
    ((congrArg (ENNReal.mul factor.weight)
      ((Normalized.normalizeValue_eq_bottom_iff point).mp empty)).trans (ENNReal.mul_zero _)))

theorem normalize_scale_infinite (factor : Positive)
    (point : (powerdomain D).space.Carrier) (infinite : normalize D point = Normalized.top D) :
    normalize D (scale D (factor.weight, point)) = Normalized.top D :=
  Normalized.normalizeValue_of_top ((mass_scale _ point).trans
    ((congrArg (ENNReal.mul factor.weight)
      ((Normalized.normalizeValue_eq_top_iff point).mp infinite)).trans
        (ENNReal.mul_top_of_ne_zero factor.weight_ne_zero)))

/-- A point that normalizes to `(z, p)` is `z p`. -/
theorem eq_scale_of_normalize {point : (powerdomain D).space.Carrier}
    {evidence : Positive} {posterior : (probability D).space.Carrier}
    (equal : normalize D point = Normalized.ordinary evidence posterior) :
    point = scale D (evidence.weight, posterior.val) := by
  have finite : mass D point ≠ ENNReal.top := fun infinite =>
    Normalized.ordinary_ne_top evidence posterior
      (equal.symm.trans (Normalized.normalizeValue_of_top infinite))
  exact ((Normalized.law_normalizeValue point finite).symm.trans
    (congrArg (Normalized.law D) equal)).trans (Normalized.law_ordinary evidence posterior)

theorem normalize_scale_ordinary (factor evidence : Positive)
    (posterior : (probability D).space.Carrier) (point : (powerdomain D).space.Carrier)
    (equal : normalize D point = Normalized.ordinary evidence posterior) :
    normalize D (scale D (factor.weight, point)) =
      Normalized.ordinary (Positive.mul factor evidence) posterior := by
  rw [eq_scale_of_normalize equal, scale_scale, ← Positive.weight_mul, ← Normalized.law_ordinary]
  exact Normalized.normalizeValue_law (Normalized.ordinary (Positive.mul factor evidence)
    posterior) (Normalized.ordinary_ne_top _ _)

/-- `z p` normalizes to `(z, p)`. -/
theorem normalize_scale_probability (evidence : Positive)
    (posterior : (probability D).space.Carrier) :
    normalize D (scale D (evidence.weight, posterior.val)) =
      Normalized.ordinary evidence posterior := by
  rw [← Normalized.law_ordinary]
  exact Normalized.normalizeValue_law (Normalized.ordinary evidence posterior)
    (Normalized.ordinary_ne_top _ _)

/-- A law of mass one normalizes to evidence one and itself. With
`forget_refine`, `include (promote u) = u`. -/
theorem normalize_probability (point : (probability D).space.Carrier) :
    normalize D point.val = Normalized.ordinary Positive.one point := by
  have equal := normalize_scale_probability Positive.one point
  rw [Positive.weight_one, scale_one] at equal
  exact equal

/-- The bind interaction: linearity of bind, then normalization. -/
theorem normalize_bind (point : (powerdomain D).space.Carrier) (evidence : Positive)
    (posterior : (probability D).space.Carrier) (continuation : Hom D (powerdomain E))
    (equal : normalize D point = Normalized.ordinary evidence posterior) :
    normalize E (bind D E (point, continuation)) =
      normalize E (scale E (evidence.weight, bind D E (posterior.val, continuation))) := by
  rw [eq_scale_of_normalize equal, scale_bind]

/-- With a continuation that keeps mass one on the posterior, the evidence
passes through. -/
theorem normalize_bind_probability (evidence : Positive)
    (posterior : (probability D).space.Carrier) (continuation : Hom D (powerdomain E))
    (holds : mass E (bind D E (posterior.val, continuation)) = ENNReal.one) :
    normalize E (bind D E (scale D (evidence.weight, posterior.val), continuation)) =
      Normalized.ordinary evidence ⟨bind D E (posterior.val, continuation),
        (massOne_holds E _).mpr holds⟩ := by
  rw [scale_bind]
  exact normalize_scale_probability evidence
    ⟨bind D E (posterior.val, continuation), (massOne_holds E _).mpr holds⟩

/-! ### No bind on normalized results -/

/-- No map on normalized results reproduces unnormalized bind: `∞δ_a` and
`∞δ_b` both normalize to top, and `k a = 0`, `k b = δ_e` send their binds to
bottom and to top. -/
theorem no_normalized_bind (left right : D.space.Carrier) (value : E.space.Carrier)
    (continuation : Hom D (powerdomain E)) (atLeft : continuation left = zero E)
    (atRight : continuation right = pure E value) :
    ¬ ∃ bindNormalized : (normalized D).space.Carrier → (normalized E).space.Carrier,
      ∀ point, normalize E (bind D E (point, continuation)) =
        bindNormalized (normalize D point) := by
  rintro ⟨bindNormalized, reads⟩
  have infinite : ∀ point : D.space.Carrier,
      normalize D (scale D (ENNReal.top, pure D point)) = Normalized.top D := fun point =>
    Normalized.normalizeValue_of_top ((mass_scale _ _).trans (ENNReal.mul_one ENNReal.top))
  have leftBind : normalize E (bind D E (scale D (ENNReal.top, pure D left), continuation)) =
      Normalized.bottom E := by
    rw [scale_bind, pure_bind, atLeft]
    exact Normalized.normalizeValue_of_zero ((mass_scale _ _).trans
      ((congrArg (ENNReal.mul ENNReal.top) (functional_zero _)).trans (ENNReal.mul_zero _)))
  have rightBind : normalize E (bind D E (scale D (ENNReal.top, pure D right), continuation)) =
      Normalized.top E := by
    rw [scale_bind, pure_bind, atRight]
    exact Normalized.normalizeValue_of_top ((mass_scale _ _).trans (ENNReal.mul_one ENNReal.top))
  exact Normalized.bottom_ne_top (leftBind.symm.trans ((reads _).trans
    ((congrArg bindNormalized ((infinite left).trans (infinite right).symm)).trans
      ((reads _).symm.trans rightBind))))

/-- The continuation `false ↦ 0`, `true ↦ δ_*` from the booleans into `T 1`. -/
noncomputable def separating : Hom (boolean realSource) (powerdomain (terminal realSource)) :=
  ⟨Space.copair
      (QuasiBorel.Hom.constant (Space.terminal realSource) (powerdomain (terminal realSource)).space
        (zero (terminal realSource)))
      (QuasiBorel.Hom.constant (Space.terminal realSource) (powerdomain (terminal realSource)).space
        (pure (terminal realSource) ())),
    CPO.continuous_from_discrete _ _⟩

/-- The counterexample at the booleans: no map on normalized results reproduces
bind against `separating`. -/
theorem no_normalized_bind_boolean :
    ¬ ∃ bindNormalized : (normalized (boolean realSource)).space.Carrier →
        (normalized (terminal realSource)).space.Carrier,
      ∀ point, normalize (terminal realSource)
          (bind (boolean realSource) (terminal realSource) (point, separating)) =
        bindNormalized (normalize (boolean realSource) point) :=
  no_normalized_bind (Sum.inl ()) (Sum.inr ()) () separating rfl rfl

end

end Probability.QuasiBorel.Domain.Powerdomain
