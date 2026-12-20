module

public import Probability.Analysis.Real.Sided
import Probability.Real.Grind

set_option autoImplicit false

namespace Probability.Analysis.Real

open Probability.Real.Construction.Dedekind

noncomputable section

open Classical in
@[expose] public def strictSplice (threshold : selection.Carrier)
    (below above : selection.Carrier → selection.Carrier)
    (parameter : selection.Carrier) : selection.Carrier :=
  if lt threshold parameter then above parameter else below parameter

open Classical in
@[expose] public def weakSplice (threshold : selection.Carrier)
    (below above : selection.Carrier → selection.Carrier)
    (parameter : selection.Carrier) : selection.Carrier :=
  if le threshold parameter then above parameter else below parameter

@[expose] public def HasLeftDerivative (function : selection.Carrier → selection.Carrier)
    (point slope : selection.Carrier) : Prop :=
  HasDerivativeOn .right (fun value => function (neg value)) (neg point) (neg slope)

public theorem secant_reflect (function : selection.Carrier → selection.Carrier)
    (point step : selection.Carrier) :
    secant (fun value => function (neg value)) (neg point) step =
      neg (secant function point (neg step)) := by
  simp only [secant, neg_add, neg_neg, div_eq_mul_inverse, inverse_neg, mul_neg]

public theorem HasDerivativeOn.unique {side : Side}
    {function : selection.Carrier → selection.Carrier}
    {point first second : selection.Carrier}
    (firstDerivative : HasDerivativeOn side function point first)
    (secondDerivative : HasDerivativeOn side function point second) : first = second :=
  approaches_unique firstDerivative secondDerivative

public theorem HasLeftDerivative.unique
    {function : selection.Carrier → selection.Carrier}
    {point first second : selection.Carrier}
    (firstDerivative : HasLeftDerivative function point first)
    (secondDerivative : HasLeftDerivative function point second) : first = second := by
  have negated : neg first = neg second :=
    HasDerivativeOn.unique firstDerivative secondDerivative
  rw [← neg_neg first, negated, neg_neg]

public theorem HasDerivative.left {function : selection.Carrier → selection.Carrier}
    {point slope : selection.Carrier} (differentiable : HasDerivative function point slope) :
    HasLeftDerivative function point slope := by
  intro epsilon positive
  obtain ⟨radius, radiusPositive, close⟩ := differentiable epsilon positive
  refine ⟨radius, radiusPositive, fun displacement nonzero small => ?_⟩
  have reflectedNonzero : neg (abs displacement) ≠ zero := fun vanished =>
    nonzero (abs_eq_zero_iff.mp (by rw [← neg_neg (abs displacement), vanished, neg_zero]))
  have reflectedSmall : lt (abs (neg (abs displacement))) radius := by
    rw [abs_neg, abs_of_nonnegative (abs_nonnegative displacement)]
    exact small
  have bound := close (neg (abs displacement)) reflectedNonzero reflectedSmall
  show lt (abs (sub (secant (fun value => function (neg value)) (neg point)
    (abs displacement)) (neg slope))) epsilon
  rw [secant_reflect, ← neg_sub_distrib, abs_neg]
  exact bound

public theorem hasDerivative_of_left_right
    {function : selection.Carrier → selection.Carrier} {point slope : selection.Carrier}
    (left : HasLeftDerivative function point slope)
    (right : HasDerivativeOn .right function point slope) :
    HasDerivative function point slope := by
  classical
  intro epsilon positive
  obtain ⟨rightRadius, rightPositive, rightClose⟩ := right epsilon positive
  obtain ⟨leftRadius, leftPositive, leftClose⟩ := left epsilon positive
  obtain ⟨radius, radiusPositive, belowRight, belowLeft⟩ :=
    small_positive rightPositive leftPositive
  refine ⟨radius, radiusPositive, fun displacement nonzero small => ?_⟩
  by_cases nonnegative : le zero displacement
  · have close := rightClose displacement nonzero (lt_of_lt_of_le small belowRight)
    simpa only [Side.along, abs_of_nonnegative nonnegative] using close
  · have nonpositive : le displacement zero := le_of_lt (lt_of_not_le nonnegative)
    have close := leftClose displacement nonzero (lt_of_lt_of_le small belowLeft)
    have reflected : neg (abs displacement) = displacement := by
      rw [abs_of_nonpositive nonpositive, neg_neg]
    change lt (abs (sub (secant (fun value => function (neg value)) (neg point)
      (abs displacement)) (neg slope))) epsilon at close
    rw [secant_reflect, reflected, ← neg_sub_distrib, abs_neg] at close
    exact close

public theorem hasDerivative_iff_left_right
    {function : selection.Carrier → selection.Carrier} {point slope : selection.Carrier} :
    HasDerivative function point slope ↔
      HasLeftDerivative function point slope ∧ HasDerivativeOn .right function point slope :=
  ⟨fun differentiable => ⟨differentiable.left, differentiable.atSide .right⟩,
    fun sides => hasDerivative_of_left_right sides.1 sides.2⟩

private theorem abs_abs_lt {displacement radius : selection.Carrier}
    (small : lt (abs displacement) radius) : lt (abs (abs displacement)) radius := by
  rw [abs_of_nonnegative (abs_nonnegative displacement)]
  exact small

public theorem value_eq_of_right_germ
    {function right : selection.Carrier → selection.Carrier} {point slope : selection.Carrier}
    (germ : NearZero fun step =>
      lt zero step → function (add point step) = right (add point step))
    (continuous : Approaches (fun displacement => right (add point (abs displacement)))
      (right point))
    (differentiable : HasDerivativeOn .right function point slope) :
    right point = function point := by
  obtain ⟨radius, radiusPositive, agree⟩ := germ
  exact approaches_unique continuous
    (approaches_congr_near radiusPositive
      (fun displacement nonzero small =>
        agree (abs displacement) (abs_abs_lt small) (abs_positive_of_nonzero nonzero))
      differentiable.continuous)

public theorem hasDerivativeOn_right_iff_of_germ
    {function right : selection.Carrier → selection.Carrier}
    {point rightSlope slope : selection.Carrier}
    (germ : NearZero fun step =>
      lt zero step → function (add point step) = right (add point step))
    (rightDerivative : HasDerivativeOn .right right point rightSlope) :
    HasDerivativeOn .right function point slope ↔
      right point = function point ∧ slope = rightSlope := by
  obtain ⟨radius, radiusPositive, agree⟩ := germ
  have secants : right point = function point → ∀ displacement : selection.Carrier,
      displacement ≠ zero → lt (abs displacement) radius →
        secant function point (abs displacement) = secant right point (abs displacement) := by
    intro value displacement nonzero small
    unfold secant
    rw [agree (abs displacement) (abs_abs_lt small) (abs_positive_of_nonzero nonzero), value]
  constructor
  · intro differentiable
    have value := value_eq_of_right_germ ⟨radius, radiusPositive, agree⟩
      rightDerivative.continuous differentiable
    have transported : HasDerivativeOn .right right point slope :=
      approaches_congr_near radiusPositive (secants value) differentiable
    exact ⟨value, transported.unique rightDerivative⟩
  · rintro ⟨value, rfl⟩
    exact approaches_congr_near radiusPositive
      (fun displacement nonzero small => (secants value displacement nonzero small).symm)
      rightDerivative

public theorem hasLeftDerivative_iff_of_germ
    {function left : selection.Carrier → selection.Carrier}
    {point leftSlope slope : selection.Carrier}
    (germ : NearZero fun step =>
      lt step zero → function (add point step) = left (add point step))
    (leftDerivative : HasLeftDerivative left point leftSlope) :
    HasLeftDerivative function point slope ↔
      left point = function point ∧ slope = leftSlope := by
  have reflected : NearZero fun step => lt zero step →
      (fun value => function (neg value)) (add (neg point) step) =
        (fun value => left (neg value)) (add (neg point) step) := by
    obtain ⟨radius, radiusPositive, agree⟩ := germ
    refine ⟨radius, radiusPositive, fun step small positive => ?_⟩
    have moved : neg (add (neg point) step) = add point (neg step) := by
      rw [neg_add, neg_neg]
    show function (neg (add (neg point) step)) = left (neg (add (neg point) step))
    rw [moved]
    exact agree (neg step) (by rw [abs_neg]; exact small) (by real_grind)
  have sided := hasDerivativeOn_right_iff_of_germ
    (function := fun value => function (neg value)) (right := fun value => left (neg value))
    (slope := neg slope) reflected leftDerivative
  constructor
  · intro differentiable
    obtain ⟨value, slopes⟩ := sided.mp differentiable
    have atPoint : left (neg (neg point)) = function (neg (neg point)) := value
    rw [neg_neg] at atPoint
    exact ⟨atPoint, by rw [← neg_neg slope, slopes, neg_neg]⟩
  · rintro ⟨value, rfl⟩
    refine sided.mpr ⟨?_, rfl⟩
    show left (neg (neg point)) = function (neg (neg point))
    rw [neg_neg]
    exact value

public theorem hasDerivative_iff_of_germs
    {function left right : selection.Carrier → selection.Carrier}
    {point leftSlope rightSlope slope : selection.Carrier}
    (leftGerm : NearZero fun step =>
      lt step zero → function (add point step) = left (add point step))
    (rightGerm : NearZero fun step =>
      lt zero step → function (add point step) = right (add point step))
    (leftDerivative : HasLeftDerivative left point leftSlope)
    (rightDerivative : HasDerivativeOn .right right point rightSlope) :
    HasDerivative function point slope ↔
      left point = function point ∧ right point = function point ∧
        slope = leftSlope ∧ slope = rightSlope := by
  rw [hasDerivative_iff_left_right, hasLeftDerivative_iff_of_germ leftGerm leftDerivative,
    hasDerivativeOn_right_iff_of_germ rightGerm rightDerivative]
  exact ⟨fun ⟨⟨leftValue, leftEqual⟩, rightValue, rightEqual⟩ =>
      ⟨leftValue, rightValue, leftEqual, rightEqual⟩,
    fun ⟨leftValue, rightValue, leftEqual, rightEqual⟩ =>
      ⟨⟨leftValue, leftEqual⟩, rightValue, rightEqual⟩⟩

public theorem differentiable_iff_of_germs
    {function left right : selection.Carrier → selection.Carrier}
    {point leftSlope rightSlope : selection.Carrier}
    (leftGerm : NearZero fun step =>
      lt step zero → function (add point step) = left (add point step))
    (rightGerm : NearZero fun step =>
      lt zero step → function (add point step) = right (add point step))
    (leftDerivative : HasLeftDerivative left point leftSlope)
    (rightDerivative : HasDerivativeOn .right right point rightSlope) :
    (∃ slope, HasDerivative function point slope) ↔
      left point = function point ∧ right point = function point ∧
        leftSlope = rightSlope := by
  have gluing := fun slope => hasDerivative_iff_of_germs (slope := slope)
    leftGerm rightGerm leftDerivative rightDerivative
  exact ⟨fun ⟨slope, differentiable⟩ =>
      let ⟨leftValue, rightValue, leftEqual, rightEqual⟩ := (gluing slope).mp differentiable
      ⟨leftValue, rightValue, leftEqual.symm.trans rightEqual⟩,
    fun ⟨leftValue, rightValue, slopes⟩ =>
      ⟨leftSlope, (gluing leftSlope).mpr ⟨leftValue, rightValue, rfl, slopes⟩⟩⟩

variable {threshold : selection.Carrier} {below above : selection.Carrier → selection.Carrier}

public theorem strictSplice_of_lt {parameter : selection.Carrier}
    (past : lt threshold parameter) :
    strictSplice threshold below above parameter = above parameter := by
  unfold strictSplice
  exact ite_eq_left past

public theorem strictSplice_of_le {parameter : selection.Carrier}
    (within : le parameter threshold) :
    strictSplice threshold below above parameter = below parameter := by
  unfold strictSplice
  exact ite_eq_right fun past => past.right within

public theorem strictSplice_threshold :
    strictSplice threshold below above threshold = below threshold :=
  strictSplice_of_le (le_refl threshold)

public theorem weakSplice_of_le {parameter : selection.Carrier}
    (reached : le threshold parameter) :
    weakSplice threshold below above parameter = above parameter := by
  unfold weakSplice
  exact ite_eq_left reached

public theorem weakSplice_of_lt {parameter : selection.Carrier}
    (before : lt parameter threshold) :
    weakSplice threshold below above parameter = below parameter := by
  unfold weakSplice
  exact ite_eq_right before.right

public theorem weakSplice_threshold :
    weakSplice threshold below above threshold = above threshold :=
  weakSplice_of_le (le_refl threshold)

private theorem strictSplice_rightGerm : NearZero fun step => lt zero step →
    strictSplice threshold below above (add threshold step) = above (add threshold step) :=
  NearZero.of_forall fun step positive => strictSplice_of_lt (by real_grind)

private theorem weakSplice_leftGerm : NearZero fun step => lt step zero →
    weakSplice threshold below above (add threshold step) = below (add threshold step) :=
  NearZero.of_forall fun step negative => weakSplice_of_lt (by real_grind)

public theorem hasLeftDerivative_strictSplice_iff {slope : selection.Carrier} :
    HasLeftDerivative (strictSplice threshold below above) threshold slope ↔
      HasLeftDerivative below threshold slope := by
  have agree : ∀ displacement : selection.Carrier,
      secant (fun value => strictSplice threshold below above (neg value)) (neg threshold)
          (abs displacement) =
        secant (fun value => below (neg value)) (neg threshold) (abs displacement) := by
    intro displacement
    have within : le (neg (add (neg threshold) (abs displacement))) threshold := by
      have nonnegative := abs_nonnegative displacement
      real_grind
    simp only [secant]
    rw [strictSplice_of_le within, neg_neg, strictSplice_threshold]
  exact ⟨approaches_congr_near one_positive fun displacement _ _ => agree displacement,
    approaches_congr_near one_positive fun displacement _ _ => (agree displacement).symm⟩

public theorem hasDerivativeOn_right_weakSplice_iff {slope : selection.Carrier} :
    HasDerivativeOn .right (weakSplice threshold below above) threshold slope ↔
      HasDerivativeOn .right above threshold slope := by
  have agree : ∀ displacement : selection.Carrier,
      secant (weakSplice threshold below above) threshold (abs displacement) =
        secant above threshold (abs displacement) := by
    intro displacement
    have reached : le threshold (add threshold (abs displacement)) := by
      have nonnegative := abs_nonnegative displacement
      real_grind
    unfold secant
    rw [weakSplice_of_le reached, weakSplice_threshold]
  exact ⟨approaches_congr_near one_positive fun displacement _ _ => agree displacement,
    approaches_congr_near one_positive fun displacement _ _ => (agree displacement).symm⟩

public theorem strictSplice_value_of_right {slope : selection.Carrier}
    (continuous : Approaches (fun displacement => above (add threshold (abs displacement)))
      (above threshold))
    (right : HasDerivativeOn .right (strictSplice threshold below above) threshold slope) :
    above threshold = below threshold :=
  (value_eq_of_right_germ strictSplice_rightGerm continuous right).trans strictSplice_threshold

public theorem not_hasDerivativeOn_right_strictSplice_of_jump {slope : selection.Carrier}
    (continuous : Approaches (fun displacement => above (add threshold (abs displacement)))
      (above threshold))
    (jump : above threshold ≠ below threshold) :
    ¬HasDerivativeOn .right (strictSplice threshold below above) threshold slope :=
  fun right => jump (strictSplice_value_of_right continuous right)

public theorem not_hasDerivative_strictSplice_of_jump {slope : selection.Carrier}
    (continuous : Approaches (fun displacement => above (add threshold (abs displacement)))
      (above threshold))
    (jump : above threshold ≠ below threshold) :
    ¬HasDerivative (strictSplice threshold below above) threshold slope :=
  fun differentiable =>
    not_hasDerivativeOn_right_strictSplice_of_jump continuous jump (differentiable.atSide .right)

public theorem hasDerivativeOn_right_strictSplice_iff {aboveSlope slope : selection.Carrier}
    (aboveRight : HasDerivativeOn .right above threshold aboveSlope) :
    HasDerivativeOn .right (strictSplice threshold below above) threshold slope ↔
      above threshold = below threshold ∧ slope = aboveSlope := by
  rw [hasDerivativeOn_right_iff_of_germ strictSplice_rightGerm aboveRight, strictSplice_threshold]

public theorem hasLeftDerivative_weakSplice_iff {belowSlope slope : selection.Carrier}
    (belowLeft : HasLeftDerivative below threshold belowSlope) :
    HasLeftDerivative (weakSplice threshold below above) threshold slope ↔
      above threshold = below threshold ∧ slope = belowSlope := by
  rw [hasLeftDerivative_iff_of_germ weakSplice_leftGerm belowLeft, weakSplice_threshold]
  exact ⟨fun ⟨value, equal⟩ => ⟨value.symm, equal⟩, fun ⟨value, equal⟩ => ⟨value.symm, equal⟩⟩

public theorem hasDerivative_weakSplice_iff {belowSlope aboveSlope slope : selection.Carrier}
    (belowLeft : HasLeftDerivative below threshold belowSlope)
    (aboveRight : HasDerivativeOn .right above threshold aboveSlope) :
    HasDerivative (weakSplice threshold below above) threshold slope ↔
      above threshold = below threshold ∧ aboveSlope = belowSlope ∧ slope = belowSlope := by
  rw [hasDerivative_iff_left_right, hasLeftDerivative_weakSplice_iff belowLeft,
    hasDerivativeOn_right_weakSplice_iff]
  constructor
  · rintro ⟨⟨value, equal⟩, right⟩
    exact ⟨value, by rw [← equal]; exact (right.unique aboveRight).symm, equal⟩
  · rintro ⟨value, slopes, equal⟩
    exact ⟨⟨value, equal⟩, by rw [equal, ← slopes]; exact aboveRight⟩

public theorem hasDerivative_strictSplice_iff {belowSlope aboveSlope slope : selection.Carrier}
    (belowLeft : HasLeftDerivative below threshold belowSlope)
    (aboveRight : HasDerivativeOn .right above threshold aboveSlope) :
    HasDerivative (strictSplice threshold below above) threshold slope ↔
      above threshold = below threshold ∧ aboveSlope = belowSlope ∧ slope = belowSlope := by
  rw [hasDerivative_iff_left_right, hasLeftDerivative_strictSplice_iff,
    hasDerivativeOn_right_strictSplice_iff aboveRight]
  constructor
  · rintro ⟨left, value, equal⟩
    have slopeBelow := left.unique belowLeft
    exact ⟨value, by rw [← equal, slopeBelow], slopeBelow⟩
  · rintro ⟨value, slopes, equal⟩
    exact ⟨by rw [equal]; exact belowLeft, value, by rw [equal, slopes]⟩

public theorem hasDerivative_strictSplice {slope : selection.Carrier}
    (belowLeft : HasLeftDerivative below threshold slope)
    (aboveRight : HasDerivativeOn .right above threshold slope)
    (value : above threshold = below threshold) :
    HasDerivative (strictSplice threshold below above) threshold slope :=
  (hasDerivative_strictSplice_iff belowLeft aboveRight).mpr ⟨value, rfl, rfl⟩

public theorem not_hasDerivative_strictSplice_of_kink
    {belowSlope aboveSlope slope : selection.Carrier}
    (belowLeft : HasLeftDerivative below threshold belowSlope)
    (aboveRight : HasDerivativeOn .right above threshold aboveSlope)
    (kink : aboveSlope ≠ belowSlope) :
    ¬HasDerivative (strictSplice threshold below above) threshold slope :=
  fun differentiable =>
    kink ((hasDerivative_strictSplice_iff belowLeft aboveRight).mp differentiable).2.1

public theorem differentiable_strictSplice_iff {belowSlope aboveSlope : selection.Carrier}
    (belowDifferentiable : HasDerivative below threshold belowSlope)
    (aboveDifferentiable : HasDerivative above threshold aboveSlope) :
    (∃ slope, HasDerivative (strictSplice threshold below above) threshold slope) ↔
      above threshold = below threshold ∧ aboveSlope = belowSlope := by
  have gluing := fun slope => hasDerivative_strictSplice_iff (slope := slope)
    belowDifferentiable.left (aboveDifferentiable.atSide .right)
  exact ⟨fun ⟨slope, differentiable⟩ =>
      ⟨((gluing slope).mp differentiable).1, ((gluing slope).mp differentiable).2.1⟩,
    fun ⟨value, slopes⟩ => ⟨belowSlope, (gluing belowSlope).mpr ⟨value, slopes, rfl⟩⟩⟩

public theorem not_hasDerivative_strictSplice_const
    {belowValue aboveValue slope : selection.Carrier} (jump : aboveValue ≠ belowValue) :
    ¬HasDerivative (strictSplice threshold (fun _ => belowValue) (fun _ => aboveValue))
      threshold slope :=
  not_hasDerivative_strictSplice_of_jump (approaches_const aboveValue) jump

public theorem not_hasDerivative_ramp {slope : selection.Carrier} :
    ¬HasDerivative (strictSplice zero (fun _ => zero) fun value => value) zero slope :=
  not_hasDerivative_strictSplice_of_kink (hasDerivative_const zero zero).left
    ((hasDerivative_identity zero).atSide .right) one_ne_zero

public theorem strictSplice_near_of_lt {parameter : selection.Carrier}
    (past : lt threshold parameter) :
    IsNeighborhood (fun value => strictSplice threshold below above value = above value)
      parameter := by
  refine ⟨sub parameter threshold, by real_grind, fun step small => ?_⟩
  obtain ⟨lower, _⟩ := abs_lt.mp small
  exact strictSplice_of_lt (by real_grind)

public theorem strictSplice_near_of_gt {parameter : selection.Carrier}
    (before : lt parameter threshold) :
    IsNeighborhood (fun value => strictSplice threshold below above value = below value)
      parameter := by
  refine ⟨sub threshold parameter, by real_grind, fun step small => ?_⟩
  obtain ⟨_, upper⟩ := abs_lt.mp small
  exact strictSplice_of_le (by real_grind)

public theorem hasDerivative_strictSplice_of_lt {parameter slope : selection.Carrier}
    (past : lt threshold parameter) :
    HasDerivative (strictSplice threshold below above) parameter slope ↔
      HasDerivative above parameter slope :=
  ⟨HasDerivative.congr_near (strictSplice_near_of_lt past),
    HasDerivative.congr_near ((strictSplice_near_of_lt past).mono fun _ equal => equal.symm)⟩

public theorem hasDerivative_strictSplice_of_gt {parameter slope : selection.Carrier}
    (before : lt parameter threshold) :
    HasDerivative (strictSplice threshold below above) parameter slope ↔
      HasDerivative below parameter slope :=
  ⟨HasDerivative.congr_near (strictSplice_near_of_gt before),
    HasDerivative.congr_near ((strictSplice_near_of_gt before).mono fun _ equal => equal.symm)⟩

public theorem weakSplice_near_of_lt {parameter : selection.Carrier}
    (past : lt threshold parameter) :
    IsNeighborhood (fun value => weakSplice threshold below above value = above value)
      parameter := by
  refine ⟨sub parameter threshold, by real_grind, fun step small => ?_⟩
  obtain ⟨lower, _⟩ := abs_lt.mp small
  exact weakSplice_of_le (by real_grind)

public theorem weakSplice_near_of_gt {parameter : selection.Carrier}
    (before : lt parameter threshold) :
    IsNeighborhood (fun value => weakSplice threshold below above value = below value)
      parameter := by
  refine ⟨sub threshold parameter, by real_grind, fun step small => ?_⟩
  obtain ⟨_, upper⟩ := abs_lt.mp small
  exact weakSplice_of_lt (by real_grind)

public theorem hasDerivative_weakSplice_of_lt {parameter slope : selection.Carrier}
    (past : lt threshold parameter) :
    HasDerivative (weakSplice threshold below above) parameter slope ↔
      HasDerivative above parameter slope :=
  ⟨HasDerivative.congr_near (weakSplice_near_of_lt past),
    HasDerivative.congr_near ((weakSplice_near_of_lt past).mono fun _ equal => equal.symm)⟩

public theorem hasDerivative_weakSplice_of_gt {parameter slope : selection.Carrier}
    (before : lt parameter threshold) :
    HasDerivative (weakSplice threshold below above) parameter slope ↔
      HasDerivative below parameter slope :=
  ⟨HasDerivative.congr_near (weakSplice_near_of_gt before),
    HasDerivative.congr_near ((weakSplice_near_of_gt before).mono fun _ equal => equal.symm)⟩

public theorem hasDerivative_iff_of_agrees_strictSplice
    {function : selection.Carrier → selection.Carrier}
    {belowSlope aboveSlope slope : selection.Carrier}
    (agree : IsNeighborhood
      (fun value => function value = strictSplice threshold below above value) threshold)
    (belowLeft : HasLeftDerivative below threshold belowSlope)
    (aboveRight : HasDerivativeOn .right above threshold aboveSlope) :
    HasDerivative function threshold slope ↔
      above threshold = below threshold ∧ aboveSlope = belowSlope ∧ slope = belowSlope := by
  rw [← hasDerivative_strictSplice_iff belowLeft aboveRight]
  exact ⟨HasDerivative.congr_near agree,
    HasDerivative.congr_near (agree.mono fun _ equal => equal.symm)⟩

public theorem hasDerivative_add_mul_strictSplice_iff
    {smooth : selection.Carrier → selection.Carrier}
    {weight smoothSlope belowSlope aboveSlope slope : selection.Carrier}
    (smoothDifferentiable : HasDerivative smooth threshold smoothSlope)
    (weighted : weight ≠ zero)
    (belowLeft : HasLeftDerivative below threshold belowSlope)
    (aboveRight : HasDerivativeOn .right above threshold aboveSlope) :
    HasDerivative
        (fun parameter =>
          add (smooth parameter) (mul weight (strictSplice threshold below above parameter)))
        threshold slope ↔
      above threshold = below threshold ∧ aboveSlope = belowSlope ∧
        slope = add smoothSlope (mul weight belowSlope) := by
  constructor
  · intro differentiable
    have isolated := hasDerivative_smul (inverse weight)
      (hasDerivative_sub differentiable smoothDifferentiable)
    have recovered : (fun parameter => mul (inverse weight)
        (sub (add (smooth parameter)
          (mul weight (strictSplice threshold below above parameter))) (smooth parameter))) =
        strictSplice threshold below above := by
      funext parameter
      rw [add_sub_self, ← mul_assoc, inverse_mul_cancel weighted, one_mul]
    rw [recovered] at isolated
    obtain ⟨value, slopes, equal⟩ :=
      (hasDerivative_strictSplice_iff belowLeft aboveRight).mp isolated
    refine ⟨value, slopes, ?_⟩
    rw [← equal, ← mul_assoc, mul_inverse_cancel weighted, one_mul]
    real_grind
  · rintro ⟨value, slopes, rfl⟩
    exact hasDerivative_add smoothDifferentiable
      (hasDerivative_smul weight
        (hasDerivative_strictSplice belowLeft (slopes ▸ aboveRight) value))

end

end Probability.Analysis.Real
