module
public import RePPL.Ch.Syntax.Binding.Call

public import RePPL.Distributions.Geometric.Code
public import RePPL.Ch.Meaning.Measurable.ValueEvidence
public import RePPL.Ch.Meaning.Safe.Cast
public import RePPL.Ch.Meaning.Safe.Meaning
public import RePPL.Ch.Meaning.Safe.Promote
public import RePPL.Ch.Meaning.Safe.Build
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Meaning.Safe.Region
import RePPL.Ch.Meaning.Safe.Tactic
public import Probability.Measure.Kernel.Product.Transport
meta import Trust.Claim
meta import RePPL.Ch.Surface

@[expose] public section

/-! # Safe readings of the geometric source

The raw source is s-finite at every unit-interval parameter. Its law is zero
at zero success probability. At a positive parameter its law is the geometric
probability law, and its promotion is safe on each region of such parameters.
No probability reading of the promoted sampler is built on the full closed
unit interval. -/

set_option autoImplicit false

namespace RePPL.Distributions.Geometric.Kernel

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Carrier.Space
open Meaning.Space.Primitive (uniformLaw)
open Probability Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Logarithm

/-- The total mathematical count function. The sampler uses this function
only at positive success parameters, because its library extension at zero
differs from the raw sampler's zero law. -/
noncomputable def countValue (success point : UnitInterval) : Nat :=
  natFloor (div (logIntegral (sub one point.val)) (logIntegral (sub one success.val)))

theorem countValue_measurable (success : UnitInterval) :
    MeasurableMap unitBorel (Space.discrete Nat) (countValue success) :=
  MeasurableMap.comp natFloor_measurable
    (measurable_div
      (MeasurableMap.comp log_measurable
        (measurable_sub (MeasurableMap.constant _ borel one) unitInclusion_measurable))
      (MeasurableMap.constant _ borel _))

/-- `natFloor` is a floor on the naturals. -/
theorem natFloor_isFloor : Probability.Analysis.Count.Geometric.IsFloor natFloor :=
  fun value count => natFloor_eq_iff value count

/-- The uniform law pushed to the constant zero is the Dirac law at zero. -/
private theorem uniform01_map_zero
    (measurable : MeasurableMap unitBorel (Space.discrete Nat) (fun _ : UnitInterval => 0)) :
    uniform01.map (fun _ => 0) measurable = Measure.dirac _ 0 := by
  apply Probability.Analysis.Count.ext_singleton
  intro count
  rw [Measure.map_apply _ _ _ (Space.discrete_measurable _)]
  by_cases zero : count = 0
  · subst zero
    rw [Measure.dirac_apply_of_mem (Space.discrete Nat) 0 (set := fun value => value = 0)
        (Space.discrete_measurable _) rfl]
    have full : Set.preimage (fun _ : UnitInterval => 0) (fun value : Nat => value = 0) =
        Set.univ := Set.ext fun _ => ⟨fun _ => trivial, fun _ => rfl⟩
    rw [full, uniform01_univ]
  · rw [Measure.dirac_apply_of_not_mem (Space.discrete Nat) 0 (set := fun value => value = count)
        (Space.discrete_measurable _) (fun equal => zero equal.symm)]
    have empty : Set.preimage (fun _ : UnitInterval => 0) (fun value : Nat => value = count) =
        Set.empty := Set.ext fun _ => ⟨fun equal => zero equal.symm, fun member => member.elim⟩
    rw [empty, Measure.empty_apply]

/-- Where the logarithm of `1 - p` is zero, every draw counts zero. -/
private theorem countValue_degenerate {success : UnitInterval}
    (vanishing : logIntegral (sub one success.val) = zero) : countValue success = fun _ => 0 := by
  funext point
  unfold countValue
  rw [vanishing, div_zero, ← ofRat_zero, natFloor_ofRat]
  rfl

/-- The count at a success probability, as a quasi-Borel morphism of the
uniform draw. -/
noncomputable def countHom (success : UnitInterval) :
    QuasiBorel.Hom (Meaning.Space.Types.space (.real .unitInterval))
      (Meaning.Space.Types.space .nat) :=
  QuasiBorel.Hom.ofMeasurable (countValue_measurable success)

/-- The uniform law pushed through the total count function follows the
library's total geometric-law convention. This is an auxiliary map theorem,
not a probability claim for the sampler at zero success. -/
@[trust_claim] theorem uniform01_map_countValue (success : UnitInterval) :
    uniform01.map (countValue success) (countValue_measurable success) =
      Probability.Analysis.Count.Geometric.law success.val := by
  by_cases positive : lt zero success.val
  · by_cases belowOne : lt success.val one
    · have quotient : countValue success =
          fun point =>
            natFloor (Analysis.Gamma.exponentialQuantile
              (Probability.Analysis.Count.Geometric.rate success.val) point) := by
        funext point
        unfold countValue Analysis.Gamma.exponentialQuantile Probability.Analysis.Count.Geometric.rate
        rw [div_eq_mul_inverse, div_eq_mul_inverse, inverse_neg, neg_mul_neg]
      rw [Measure.map_congr_function uniform01 (countValue_measurable success)
          (MeasurableMap.comp natFloor_measurable (Analysis.Gamma.exponentialQuantile_measurable _))
          quotient,
        ← Measure.map_comp uniform01 _ _ (Analysis.Gamma.exponentialQuantile_measurable _)
          natFloor_measurable,
        Analysis.Gamma.uniform01_map_exponentialQuantile
          (Probability.Analysis.Count.Geometric.rate_positive positive belowOne)]
      exact Probability.Analysis.Count.Geometric.exponential_map_floor positive belowOne
        natFloor_isFloor natFloor_measurable
    · have unit : success.val = one := le_antisymm success.property.2 (not_lt_iff_le.mp belowOne)
      have vanishing : logIntegral (sub one success.val) = zero := by
        rw [unit, sub_self]
        exact log_of_nonpositive _ (le_refl zero)
      rw [Measure.map_congr_function uniform01 (countValue_measurable success)
          (MeasurableMap.constant _ _ 0) (countValue_degenerate vanishing),
        uniform01_map_zero, unit, Probability.Analysis.Count.Geometric.law_one]
  · have origin : success.val = zero := le_antisymm (not_lt_iff_le.mp positive) success.property.1
    have vanishing : logIntegral (sub one success.val) = zero := by
      rw [origin, sub_zero]
      exact log_one
    rw [Measure.map_congr_function uniform01 (countValue_measurable success)
        (MeasurableMap.constant _ _ 0) (countValue_degenerate vanishing),
      uniform01_map_zero, Probability.Analysis.Count.Geometric.law_of_nonpositive positive]

/-- The auxiliary count map read as a measure. The sampler invokes this
identity only at a positive success parameter. -/
theorem toGiry_count (success : UnitInterval) :
    (QuasiBorel.Probability.StandardBorel.toGiry (FirstOrder.standardBorel FirstOrder.nat)
        (QuasiBorel.Probability.bind uniformLaw
          (QuasiBorel.Hom.comp (QuasiBorel.Probability.unit _) (countHom success)))).val =
      Probability.Analysis.Count.Geometric.law success.val := by
  let first := FirstOrder.standardBorel (FirstOrder.real .unitInterval)
  let second := FirstOrder.standardBorel FirstOrder.nat
  have mapped := QuasiBorel.Probability.StandardBorel.ofGiry_map first second (countValue success)
    (countValue_measurable success) (QuasiBorel.Probability.StandardBorel.toGiry first uniformLaw)
  rw [QuasiBorel.Probability.StandardBorel.ofGiry_toGiry] at mapped
  have read : QuasiBorel.Probability.bind uniformLaw
        (QuasiBorel.Hom.comp (QuasiBorel.Probability.unit _) (countHom success)) =
      QuasiBorel.Probability.StandardBorel.ofGiry second
        (Giry.map (countValue success) (countValue_measurable success)
          (QuasiBorel.Probability.StandardBorel.toGiry first uniformLaw)) := mapped
  rw [read, QuasiBorel.Probability.StandardBorel.toGiry_ofGiry]
  change (QuasiBorel.Probability.StandardBorel.toGiry first uniformLaw).val.map
    (countValue success) (countValue_measurable success) = _
  rw [Meaning.Space.Primitive.uniformLaw_toGiry]
  exact uniform01_map_countValue success

/-! ### The sampler on the new core -/

open RePPL.Ch.Meaning (Safe)
open RePPL.Ch.Meaning.Safe (Region denoteOn)
open Probability.Real.Construction.Dedekind

/-- The gate on `0 < p < 1`: the right arm strictly between, the left arm at
`p = 0` and at `p = 1`. -/
@[reducible] ch def test (p : 𝕀) (u : 𝕀) ⊢ Unit ⊕ Unit :=
  if 0 < toReal p then
    (if toReal p < 1 then inr () else inl ())
  else inl ()

/-- Failure at zero success probability and zero failures at certain success. -/
@[reducible] ch def boundary (p : 𝕀) (u : 𝕀) (boundary : Unit) ⊢ Measure ℕ :=
  match toPositive? (toReal p) with
  | inl zeroSuccess => fail
  | inr certainSuccess => lift (pure 0)

/-- The count beneath the three casts: `natFloor(log1p(-u) / log1p(-p))`. -/
@[reducible] ch def count (p : 𝕀) (u : 𝕀) (interior : Unit)
    (drawn : ℝ>-1) (success : ℝ>-1) (divisor : ℝ≠0) ⊢ ℕ :=
  natFloor (log1p drawn / divisor)

/-- The cast of `log1p(-p)` to the nonzero reals. -/
@[reducible] ch def divisorCast (p : 𝕀) (u : 𝕀) (interior : Unit)
    (drawn : ℝ>-1) (success : ℝ>-1) ⊢ Unit ⊕ ℝ≠0 :=
  toNonzero? (log1p success)

/-- The cast of `-p` above `-1`. -/
@[reducible] ch def successCast (p : 𝕀) (u : 𝕀) (interior : Unit)
    (drawn : ℝ>-1) ⊢ Unit ⊕ ℝ>-1 := toAboveMinusOne? (-toReal p)

/-- The cast of `-u` above `-1`. -/
@[reducible] ch def drawCast (p : 𝕀) (u : 𝕀) (interior : Unit) ⊢ Unit ⊕ ℝ>-1 :=
  toAboveMinusOne? (-toReal u)

@[reducible] ch def divisor (p : 𝕀) (u : 𝕀) (interior : Unit)
    (drawn : ℝ>-1) (success : ℝ>-1) ⊢ Measure ℕ := do
  let divisor ← (match toNonzero? (log1p success) with
    | inl zeroRate => fail
    | inr nonzero => lift (pure nonzero))
  lift (pure (natFloor (log1p drawn / divisor)))

@[reducible] ch def success (p : 𝕀) (u : 𝕀) (interior : Unit)
    (drawn : ℝ>-1) ⊢ Measure ℕ := do
  let success ← (match toAboveMinusOne? (-toReal p) with
    | inl outside => fail
    | inr above => lift (pure above))
  let divisor ← (match toNonzero? (log1p success) with
    | inl zeroRate => fail
    | inr nonzero => lift (pure nonzero))
  lift (pure (natFloor (log1p drawn / divisor)))

/-- The arm below one: the three casts, then the count. -/
@[reducible] ch def below (p : 𝕀) (u : 𝕀) (interior : Unit) ⊢ Measure ℕ := do
  let drawn ← (match toAboveMinusOne? (-toReal u) with
    | inl endpoint => fail
    | inr above => lift (pure above))
  let success ← (match toAboveMinusOne? (-toReal p) with
    | inl outside => fail
    | inr above => lift (pure above))
  let divisor ← (match toNonzero? (log1p success) with
    | inl zeroRate => fail
    | inr nonzero => lift (pure nonzero))
  lift (pure (natFloor (log1p drawn / divisor)))

theorem finish_eq : Code.finish = .sumCases test boundary below := rfl

/-- A phrase safe everywhere reads its global meaning through its denotation on
any region where it is safe. -/
private theorem get_eq_meaning {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) {region : Region context} (safe : Safe phrase region)
    (everywhere : Safe phrase Measure.Set.univ) (point : region.space.Carrier) :
    (denoteOn phrase region).get safe point = Safe.Meaning.meaning phrase everywhere point.val :=
  (congrFun (congrArg QuasiBorel.Hom.toFun (Safe.meaningOn_eq_get phrase region safe))
      point).symm.trans
    (Safe.Meaning.meaningOn_eq_meaning phrase everywhere safe point)

/-- The Uniform draw means the uniform law. -/
private theorem uniform_read
    (input : (Meaning.Space.Types.environment [.real .unitInterval]).Carrier) :
    Safe.Meaning.meaning (Uniform (context := [.real .unitInterval]))
        (Safe.prim .uniform Safe.argsNil) input = uniformLaw :=
  Safe.Rules.prim_apply .uniform .argsNil _ Safe.argsNil _

theorem test_safe : Safe test Measure.Set.univ := (by unfold test; safe)

theorem boundary_safe (region : Region [.unit, .real .unitInterval, .real .unitInterval]) :
    Safe boundary region := (by unfold boundary; safe)

theorem count_safe
    (region : Region [.real .nonzero, .real .aboveMinusOne, .real .aboveMinusOne, .unit,
      .real .unitInterval, .real .unitInterval]) : Safe (Phrase.lift (Phrase.ret count)) region :=
  (by unfold count; safe)

theorem divisorCast_safe
    (region : Region [.real .aboveMinusOne, .real .aboveMinusOne, .unit, .real .unitInterval,
      .real .unitInterval]) : Safe divisorCast region := (by unfold divisorCast; safe)

theorem successCast_safe
    (region : Region [.real .aboveMinusOne, .unit, .real .unitInterval, .real .unitInterval]) :
    Safe successCast region := (by unfold successCast; safe)

theorem drawCast_safe (region : Region [.unit, .real .unitInterval, .real .unitInterval]) :
    Safe drawCast region := (by unfold drawCast; safe)

theorem divisor_safe
    (region : Region [.real .aboveMinusOne, .real .aboveMinusOne, .unit, .real .unitInterval,
      .real .unitInterval]) : Safe divisor region :=
  Safe.Cast.bind_cast_safe divisorCast (.lift (.ret count)) (divisorCast_safe region) (count_safe _)

theorem success_safe
    (region : Region [.real .aboveMinusOne, .unit, .real .unitInterval, .real .unitInterval]) :
    Safe success region :=
  Safe.Cast.bind_cast_safe successCast divisor (successCast_safe region) (divisor_safe _)

theorem below_safe (region : Region [.unit, .real .unitInterval, .real .unitInterval]) :
    Safe below region :=
  Safe.Cast.bind_cast_safe drawCast success (drawCast_safe region) (success_safe _)

/-- The finish is safe everywhere: its gate, casts and count are pure. -/
theorem finish_safe : Safe Code.finish Measure.Set.univ := by
  rw [finish_eq]
  exact Safe.sumCases test_safe (boundary_safe _) (below_safe _)

/-- A real below one, negated, lies above `-1`. -/
theorem aboveMinusOne_of_lt {value : selection.Carrier} (below : lt value one) :
    lt (selection.ofRat (-1)) (neg value) := by
  rw [ofRat_neg, ofRat_one]
  exact neg_lt_neg_iff.mpr below

/-- One less a positive real lies below one. -/
theorem complement_below {value : selection.Carrier} (positive : lt zero value) :
    lt (sub one value) one := by
  have negated : lt (neg value) zero := by
    rw [← neg_zero]
    exact neg_lt_neg_iff.mpr positive
  have shifted := (add_lt_add_left_iff (shift := one)).mpr negated
  rwa [add_zero, ← sub_eq_add_neg] at shifted

/-- At `0 < p < 1` the logarithm of `1 - p` is negative, so nonzero. -/
theorem divisor_nonzero {value : selection.Carrier} (positive : lt zero value)
    (below : lt value one) :
    Analysis.Logarithm.logIntegral (add (selection.ofRat 1) (neg value)) ≠ zero := by
  rw [ofRat_one, ← sub_eq_add_neg]
  intro vanishing
  have strict := Analysis.Logarithm.log_strict (sub one value) one (sub_positive_iff.mpr below)
    (complement_below positive)
  rw [vanishing, Analysis.Logarithm.log_one] at strict
  exact lt_irrefl _ strict

/-- A point of the unit interval other than one lies below one. -/
theorem below_one {point : UnitInterval} (away : point ≠ unitOne) : lt point.val one :=
  Classical.byContradiction fun above =>
    away (Subtype.ext (le_antisymm point.property.2 (not_lt_iff_le.mp above)))

/-- Strictly between the boundaries, the arm means the Dirac law at the
count. -/
theorem below_apply (input : (Meaning.Space.Types.environment [.real .unitInterval]).Carrier)
    (point : UnitInterval) (positive : lt zero input.1.val) (successBelow : lt input.1.val one)
    (away : point ≠ unitOne) :
    Safe.Meaning.meaning below (below_safe _) ((), (point, input)) =
      QuasiBorel.SFinite.pure _ (countValue input.1 point) := by
  have drawn := aboveMinusOne_of_lt (below_one away)
  have succeeded := aboveMinusOne_of_lt successBelow
  have divided := divisor_nonzero positive successBelow
  rw [Safe.Meaning.meaning_apply, Safe.meaningOn_eq_get]
  refine (Safe.Cast.bind_cast_get drawCast success (drawCast_safe _) (success_safe _)
      ⟨_, trivial⟩).trans
    ?_
  have drawRead : (denoteOn drawCast Measure.Set.univ).get (drawCast_safe _)
        ⟨((), (point, input)), trivial⟩ = .inr ⟨_, drawn⟩ := by
    refine (get_eq_meaning _ _ (drawCast_safe _) _).trans ?_
    simp (disch := safe) only [drawCast, meaning_simps]
    exact classify_of_holds drawn
  rw [drawRead]
  refine (Safe.Cast.bind_cast_get successCast divisor (successCast_safe _) (divisor_safe _) _).trans
    ?_
  have successRead :
      (denoteOn successCast
              (Region.extend
                (Measure.Set.univ : Region [.unit, .real .unitInterval, .real .unitInterval])
                (.real .aboveMinusOne))).get
            (successCast_safe _) ⟨(⟨_, drawn⟩, ((), (point, input))), trivial⟩ =
          .inr ⟨_, succeeded⟩ := by
    refine (get_eq_meaning _ _ (successCast_safe _) _).trans ?_
    simp (disch := safe) only [successCast, meaning_simps]
    exact classify_of_holds succeeded
  rw [successRead]
  refine (Safe.Cast.bind_cast_get divisorCast (.lift (.ret count)) (divisorCast_safe _)
      (count_safe _) _).trans
    ?_
  have divisorRead :
      (denoteOn divisorCast
              (Region.extend
                (Region.extend
                  (Measure.Set.univ : Region [.unit, .real .unitInterval, .real .unitInterval])
                  (.real .aboveMinusOne))
                (.real .aboveMinusOne))).get
            (divisorCast_safe _) ⟨(⟨_, succeeded⟩, (⟨_, drawn⟩, ((), (point, input)))), trivial⟩ =
          .inr ⟨_, divided⟩ := by
    refine (get_eq_meaning _ _ (divisorCast_safe _) _).trans ?_
    simp (disch := safe) only [divisorCast, meaning_simps]
    exact classify_of_holds (holds := (· ≠ zero)) divided
  rw [divisorRead]
  refine (congrArg (Meaning.Space.Monad.Laws.embed .sfin (Meaning.Space.Types.space .nat)).toFun
      (get_eq_meaning _ _ (count_safe _) _)).trans
    ?_
  rw [Safe.Meaning.lift_ret_at]
  simp (disch := safe) only [count, meaning_simps]
  refine (QuasiBorel.SFinite.ofProbability_pure _).trans ?_
  show QuasiBorel.SFinite.pure (Meaning.Space.Types.space .nat)
      (natFloor (div (Analysis.Logarithm.logIntegral (add (selection.ofRat 1) (neg point.val)))
        (Analysis.Logarithm.logIntegral (add (selection.ofRat 1) (neg input.1.val))))) = _
  rw [ofRat_one, ← sub_eq_add_neg one point.val, ← sub_eq_add_neg one input.1.val]
  rfl

/-- The gate reads the right arm exactly at `0 < p < 1`. -/
theorem test_apply (input : (Meaning.Space.Types.environment [.real .unitInterval]).Carrier)
    (point : UnitInterval) :
    Safe.Meaning.meaning test test_safe (point, input) =
      bif base.lt (base.rat 0) input.1.val then
        (bif base.lt input.1.val (base.rat 1) then Sum.inr () else Sum.inl ())
      else Sum.inl () := by
  rw [Safe.Values.ite_apply _ _ _ test_safe
      (by safe)
      (by safe)
      (by safe),
    Safe.Values.ite_apply
      (.lt .all (.widen (e := .all) rfl (.var (.tail .head))) (.rat .all ⟨1, rfl⟩) : Val
        [.real .unitInterval, .real .unitInterval] .bool)
      (.inr .unit) (.inl .unit) (by safe) (by safe) (by safe) (by safe)]
  simp (disch := safe) only [meaning_simps] <;> rfl

private theorem boundary_classifier_apply
    (input : (Meaning.Space.Types.environment [.real .unitInterval]).Carrier)
    (point : UnitInterval) :
    Safe.Meaning.meaning
        (.classify .positive (.widen (e := .all) rfl (.var (.tail (.tail .head)))) : Val
          [.unit, .real .unitInterval, .real .unitInterval] (.sum .unit (.real .positive)))
        (Safe.of_pure rfl _) ((), (point, input)) = base.classify .positive input.1.val := by
  let parameterValue : Val [.unit, .real .unitInterval, .real .unitInterval]
      (.real .unitInterval) := .var (.tail (.tail .head))
  have parameterValueSafe : Safe parameterValue Set.univ := Safe.of_pure rfl _
  have realSafe : Safe (.widen (e := .all) rfl parameterValue) Set.univ := Safe.of_pure rfl _
  have realRead : Safe.Meaning.meaning (.widen (e := .all) rfl parameterValue) realSafe
        ((), (point, input)) = (⟨input.1.val, base.in_all _⟩ : base.Refined .all) :=
    (Safe.Values.unary_apply (.widen (e := .all) rfl) parameterValue realSafe parameterValueSafe
        _).trans
      ((congrArg (Meaning.Space.Operations.unaryValue (.widen (e := .all) rfl)).toFun
          (Safe.Values.var_apply (.tail (.tail .head)) parameterValueSafe _)).trans
        rfl)
  exact (Safe.Values.unary_apply (.classify .positive) (.widen (e := .all) rfl parameterValue)
      (Safe.of_pure rfl _) realSafe _).trans
    ((congrArg (Meaning.Space.Operations.unaryValue (.classify .positive)).toFun realRead).trans
      rfl)

/-- The classified boundary returns zero when the success parameter is
positive. Reaching this arm then means the parameter is one. -/
theorem boundary_positive (input : (Meaning.Space.Types.environment [.real .unitInterval]).Carrier)
    (positive : lt zero input.1.val) (point : UnitInterval) :
    Safe.Meaning.meaning boundary (boundary_safe _) ((), (point, input)) =
      QuasiBorel.SFinite.pure (Meaning.Space.Types.space .nat) (0 : Nat) := by
  refine (Safe.Meaning.sumCases_everywhere
      (.classify .positive (.widen (e := .all) rfl (.var (.tail (.tail .head))))) .fail
      (.lift (.ret (.nat 0))) (boundary_safe _) (Safe.of_pure rfl _) Safe.failOn
      (by safe) ((), (point, input))).trans
    ?_
  rw [Meaning.Space.Operations.sumCases_apply, boundary_classifier_apply input point,
    Carrier.Uniform.toPositive_of_positive positive]
  exact (Safe.Meaning.lift_ret_at (.nat 0)
      (by safe) _).trans (by simp (disch := safe) only [meaning_simps] <;> rfl)

/-- A zero success parameter takes the boundary's actual failure arm. -/
theorem boundary_zero (input : (Meaning.Space.Types.environment [.real .unitInterval]).Carrier)
    (outside : ¬lt zero input.1.val) (point : UnitInterval) :
    Safe.Meaning.meaning boundary (boundary_safe _) ((), (point, input)) =
      QuasiBorel.SFinite.zero (Meaning.Space.Types.space .nat) := by
  refine (Safe.Meaning.sumCases_everywhere
      (.classify .positive (.widen (e := .all) rfl (.var (.tail (.tail .head))))) .fail
      (.lift (.ret (.nat 0))) (boundary_safe _) (Safe.of_pure rfl _) Safe.failOn
      (by safe) ((), (point, input))).trans
    ?_
  rw [Meaning.Space.Operations.sumCases_apply, boundary_classifier_apply input point,
    Carrier.Uniform.toPositive_of_not_positive outside]
  exact Safe.Promote.fail_apply (by safe) _

/-- At each positive success parameter and every draw but `u = 1`, the
finish is the Dirac law at the count. The certain-success boundary is included. -/
theorem finish_count (input : (Meaning.Space.Types.environment [.real .unitInterval]).Carrier)
    (positive : lt zero input.1.val) (point : UnitInterval) (away : point ≠ unitOne) :
    Safe.Meaning.meaning Code.finish finish_safe (point, input) =
      QuasiBorel.SFinite.pure _ (countValue input.1 point) := by
  refine (Safe.Meaning.sumCases_everywhere test boundary below finish_safe test_safe
      (boundary_safe _) (below_safe _) (point, input)).trans
    ?_
  rw [Meaning.Space.Operations.sumCases_apply, test_apply]
  have above : base.lt (base.rat 0) input.1.val = true := by
    show boolIndicator (fun value => lt value input.1.val) (selection.ofRat 0) = true
    simp only [boolIndicator, decide_eq_true_eq]
    rw [ofRat_zero]
    exact positive
  rw [above]
  by_cases successBelow : lt input.1.val one
  · have holds : base.lt input.1.val (base.rat 1) = true := by
      show boolIndicator (fun value => lt value (selection.ofRat 1)) input.1.val = true
      simp only [boolIndicator, decide_eq_true_eq]
      rw [ofRat_one]
      exact successBelow
    rw [holds]
    exact below_apply input point positive successBelow away
  · have fails : base.lt input.1.val (base.rat 1) = false := by
      show boolIndicator (fun value => lt value (selection.ofRat 1)) input.1.val = false
      simp only [boolIndicator, decide_eq_false_iff_not]
      rw [ofRat_one]
      exact successBelow
    have atOneValue : input.1.val = one :=
      le_antisymm input.1.property.2 (not_lt_iff_le.mp successBelow)
    have vanishing : Analysis.Logarithm.logIntegral (sub one input.1.val) = zero := by
      rw [atOneValue, sub_self]
      exact Analysis.Logarithm.log_of_nonpositive zero (le_refl zero)
    rw [fails, countValue_degenerate vanishing]
    exact boundary_positive input positive point

/-- At zero success probability the finish is zero at every draw, including
the endpoint. -/
theorem finish_zero (input : (Meaning.Space.Types.environment [.real .unitInterval]).Carrier)
    (origin : input.1.val = zero) (point : UnitInterval) :
    Safe.Meaning.meaning Code.finish finish_safe (point, input) =
      QuasiBorel.SFinite.zero (Meaning.Space.Types.space .nat) := by
  refine (Safe.Meaning.sumCases_everywhere test boundary below finish_safe test_safe
      (boundary_safe _) (below_safe _) (point, input)).trans
    ?_
  rw [Meaning.Space.Operations.sumCases_apply, test_apply]
  have outside : ¬lt zero input.1.val := by rw [origin]; exact lt_irrefl zero
  have fails : base.lt (base.rat 0) input.1.val = false := by
    show boolIndicator (fun value => lt value input.1.val) (selection.ofRat 0) = false
    simp only [boolIndicator, decide_eq_false_iff_not]
    rw [ofRat_zero]
    exact outside
  rw [fails]
  exact boundary_zero input outside point

/-- The raw source is safe on the entire closed unit interval. Failure is an
s-finite zero law, so no probability premise is asserted at zero. -/
@[trust_claim] theorem rawGeometric_safe : Safe Code.rawGeometric Measure.Set.univ :=
  Safe.Meaning.bind_safe Uniform Code.finish (Safe.prim .uniform Safe.argsNil) finish_safe

/-- The finish has mass one at each positive parameter off one null draw. -/
theorem finish_mass (input : (Meaning.Space.Types.environment [.real .unitInterval]).Carrier)
    (positive : lt zero input.1.val) (point : UnitInterval) (away : point ≠ unitOne) :
    QuasiBorel.SFinite.mass (Meaning.Space.Types.space .nat)
        (Safe.Meaning.meaning Code.finish finish_safe (point, input)) = Real.ENNReal.one := by
  rw [finish_count input positive point away]
  exact QuasiBorel.SFinite.mass_pure _

/-- Promotion is safe on every region of positive success parameters. The
region may contain certain success (`p = 1`), and must exclude zero success
(`p = 0`). -/
@[trust_claim] theorem geometric_safe {region : Region [.real .unitInterval]}
    (positive : ∀ input, region input → lt zero input.1.val) : Safe Code.geometric region := by
  let bodySafe : Safe Code.finish (region.extend (.real .unitInterval)) :=
    Safe.safe_restrict Code.finish (fun _ _ => trivial) finish_safe
  apply Safe.promote_bind_ae_on Uniform Code.finish (Safe.prim .uniform Safe.argsNil) bodySafe
  intro input
  rw [Safe.Meaning.meaningOn_eq_meaning (Uniform (context := [.real .unitInterval]))
      (Safe.prim .uniform Safe.argsNil) (Safe.prim .uniform Safe.argsNil) input]
  refine (Safe.Promote.uniform_ae_ne input.val unitOne).mono fun point away => ?_
  change QuasiBorel.SFinite.mass (Meaning.Space.Types.space .nat)
    (Safe.meaningOn Code.finish (region.extend (.real .unitInterval)) bodySafe
      (region.extendMap (.real .unitInterval) (point, input))) = ENNReal.one
  rw [Safe.Meaning.meaningOn_eq_meaning Code.finish finish_safe bodySafe]
  exact finish_mass input.val (positive input.val input.property) point away

/-- The raw source at a positive success parameter pushes Uniform through the
count, discarding only its null endpoint. -/
@[trust_claim] theorem rawGeometric_count
    (input : (Meaning.Space.Types.environment [.real .unitInterval]).Carrier)
    (positive : lt zero input.1.val) :
    Safe.Meaning.meaning Code.rawGeometric rawGeometric_safe input =
      QuasiBorel.SFinite.ofProbability (QuasiBorel.Probability.bind uniformLaw
        (QuasiBorel.Hom.comp (QuasiBorel.Probability.unit _) (countHom input.1))) := by
  refine (Safe.Meaning.bind_apply_everywhere Uniform Code.finish rawGeometric_safe
      (Safe.prim .uniform Safe.argsNil) finish_safe input).trans
    ?_
  rw [Meaning.Space.Monad.Laws.sequence_apply, QuasiBorel.SFinite.ofProbability_bind,
    ← uniform_read]
  refine QuasiBorel.SFinite.concentrated_of_ae _ (Safe.Promote.uniform_ae_ne input unitOne) _ _
    fun point away => ?_
  refine (finish_count input positive point away).trans ?_
  exact (QuasiBorel.SFinite.ofProbability_pure _).symm

/-- At zero success probability every continuation fails, so the raw source
has the zero law, including at the draw endpoint. -/
@[trust_claim] theorem rawGeometric_zero
    (input : (Meaning.Space.Types.environment [.real .unitInterval]).Carrier)
    (origin : input.1.val = zero) :
    Safe.Meaning.meaning Code.rawGeometric rawGeometric_safe input =
      QuasiBorel.SFinite.zero (Meaning.Space.Types.space .nat) := by
  refine (Safe.Meaning.bind_apply_everywhere Uniform Code.finish rawGeometric_safe
      (Safe.prim .uniform Safe.argsNil) finish_safe input).trans
    ?_
  rw [Meaning.Space.Monad.Laws.sequence_apply, uniform_read]
  let continuation : QuasiBorel.Hom (Meaning.Space.Types.space (.real .unitInterval))
      (QuasiBorel.SFinite.object (Meaning.Space.Types.space .nat)) :=
    QuasiBorel.Hom.comp (Safe.Meaning.meaning Code.finish finish_safe)
      (QuasiBorel.Space.pair (QuasiBorel.Hom.identity _) (QuasiBorel.Hom.constant _ _ input))
  change QuasiBorel.SFinite.bind (QuasiBorel.SFinite.ofProbability uniformLaw) continuation = _
  have vanished : continuation =
      QuasiBorel.Hom.constant (Meaning.Space.Types.space (.real .unitInterval))
        (QuasiBorel.SFinite.object (Meaning.Space.Types.space .nat))
        (QuasiBorel.SFinite.zero (Meaning.Space.Types.space .nat)) :=
    QuasiBorel.Hom.ext fun point => finish_zero input origin point
  rw [vanished, QuasiBorel.SFinite.bind_zero]

/-- Every safe regional promotion has positive success probability at each
of its points: at zero the raw source has the zero law, which no promotion
reads. -/
@[trust_claim] theorem geometric_safe_positive {region : Region [.real .unitInterval]}
    (safe : Safe Code.geometric region) (input : region.space.Carrier) :
    lt zero input.val.1.val := by
  apply Classical.byContradiction
  intro outside
  have origin : input.val.1.val = zero :=
    le_antisymm (not_lt_iff_le.mp outside) input.val.1.property.1
  let bodySafe : Safe Code.rawGeometric region :=
    Safe.safe_restrict Code.rawGeometric (fun _ _ => trivial) rawGeometric_safe
  have read := Safe.promoteOn_apply Code.rawGeometric safe bodySafe input
  rw [Safe.Meaning.meaningOn_eq_meaning Code.rawGeometric rawGeometric_safe bodySafe,
    rawGeometric_zero input.val origin] at read
  change QuasiBorel.SFinite.ofProbability (Safe.meaningOn Code.geometric region safe input) =
    QuasiBorel.SFinite.zero (Meaning.Space.Types.space .nat) at read
  have probability :=
    QuasiBorel.SFinite.ofProbability_probability (Safe.meaningOn Code.geometric region safe input)
  have mass := congrArg (QuasiBorel.SFinite.mass (Meaning.Space.Types.space .nat)) read
  rw [QuasiBorel.SFinite.mass_zero, QuasiBorel.SFinite.mass_apply, probability.univ_eq_one] at mass
  exact Real.ENNReal.one_ne_zero mass

/-- The promoted sampler is safe exactly on regions of positive success
parameters, including certain success (`p = 1`). -/
@[trust_claim] theorem geometric_safe_iff {region : Region [.real .unitInterval]} :
    Safe Code.geometric region ↔ ∀ input, region input → lt zero input.1.val :=
  ⟨fun safe input member => geometric_safe_positive safe ⟨input, member⟩, geometric_safe⟩

/-- On any region where promotion is safe, the sampler has the geometric law
at that point's positive success parameter. -/
@[trust_claim] theorem geometric_law {region : Region [.real .unitInterval]}
    (safe : Safe Code.geometric region) (input : region.space.Carrier) :
    (QuasiBorel.Probability.StandardBorel.toGiry (FirstOrder.standardBorel FirstOrder.nat)
        (Safe.meaningOn Code.geometric region safe input)).val =
      Probability.Analysis.Count.Geometric.law input.val.1.val := by
  have positive := geometric_safe_positive safe input
  let bodySafe : Safe Code.rawGeometric region :=
    Safe.safe_restrict Code.rawGeometric (fun _ _ => trivial) rawGeometric_safe
  have read := Safe.promoteOn_apply Code.rawGeometric safe bodySafe input
  rw [Safe.Meaning.meaningOn_eq_meaning Code.rawGeometric rawGeometric_safe bodySafe,
    rawGeometric_count input.val positive] at read
  have same : Safe.meaningOn Code.geometric region safe input =
      QuasiBorel.Probability.bind uniformLaw
        (QuasiBorel.Hom.comp (QuasiBorel.Probability.unit _) (countHom input.val.1)) :=
    QuasiBorel.SFinite.ofProbability_injective read
  exact (congrArg
      (fun law =>
        (QuasiBorel.Probability.StandardBorel.toGiry (FirstOrder.standardBorel FirstOrder.nat)
          law).val)
      same).trans
    (toGiry_count input.val.1)

/-! ### Calls on their actual safe domain -/

variable {context : Ctx}

theorem callSubstitution_pure {argument : context ⊢ 𝕀} (pure : Pure argument) :
    ∀ {ty : Ty} (boundVar : Var [.real .unitInterval] ty),
      Pure
        ((RePPL.Ch.Syntax.Binding.Assignment.cons argument
            RePPL.Ch.Syntax.Binding.Assignment.nil).substitution
          boundVar)
  | _, .head => pure

theorem successEnvironment : FirstOrderContext [.real .unitInterval] :=
  ⟨.real .unitInterval, trivial⟩

theorem callSubstitution_safe {argument : context ⊢ 𝕀} (argumentSafe : Safe argument Set.univ) :
    ∀ {ty : Ty} (boundVar : Var [.real .unitInterval] ty),
      Safe
        ((RePPL.Ch.Syntax.Binding.Assignment.cons argument
            RePPL.Ch.Syntax.Binding.Assignment.nil).substitution
          boundVar)
        Set.univ
  | _, .head => argumentSafe

/-- The raw source has a global first-order reading, whereas the promoted
source has no such reading over the entire closed unit interval because `p = 0`
has zero mass. -/
theorem rawReading :
    Safe.FirstOrder.FirstOrderInterpretation successEnvironment .nat Code.rawGeometric :=
  ⟨rawGeometric_safe⟩

@[trust_claim] theorem raw_kernel_zero (input : Env base [.real .unitInterval])
    (origin : input.1.val = zero) :
    rawReading.kernel input = Measure.zero (Space.discrete Nat) := by
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
    Meaning.FirstOrder.Values.lawMeasure_eq]
  have vanished := rawGeometric_zero
    (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom successEnvironment input) origin
  change ((Safe.Meaning.meaning Code.rawGeometric rawGeometric_safe
    (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom successEnvironment input)).val.map _ _) = _
  rw [vanished, QuasiBorel.SFinite.zero_val, Measure.map_zero]
  rfl

@[trust_claim] theorem raw_kernel_positive (input : Env base [.real .unitInterval])
    (positive : lt zero input.1.val) :
    rawReading.kernel input = Probability.Analysis.Count.Geometric.law input.1.val := by
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
    Meaning.FirstOrder.Values.lawMeasure_eq]
  change ((Safe.Meaning.meaning Code.rawGeometric rawGeometric_safe
    (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom successEnvironment input)).val.map _ _) = _
  have read := rawGeometric_count
    (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom successEnvironment input) positive
  rw [read]
  exact toGiry_count input.1

/-- A call is safe on every region where its actual argument is safe and
positive, without a first-order or purity restriction on that argument. -/
@[trust_claim] theorem call_safe_on {argument : context ⊢ 𝕀} {region : Region context}
    (argumentSafe : Safe argument region)
    (positive : ∀ point : region.space.Carrier,
      lt zero (Safe.meaningOn argument region argumentSafe point).val) :
    Safe (ch% Code.geometric argument : Code context .prob .nat) region := by
  let substitution : Substitution [.real .unitInterval] context :=
    (Assignment.cons argument Assignment.nil).substitution
  have images : ∀ {ty : Ty} (boundVar : Var [.real .unitInterval] ty),
      Safe (substitution boundVar) region
    | _, .head => argumentSafe
  obtain ⟨rawSafe, read⟩ := Region.subst_on Code.rawGeometric rawGeometric_safe
    substitution images
  apply Safe.promoteOn rawSafe
  intro point
  rw [read point (Safe.meaningOn argument region argumentSafe point, ()) (fun boundVar => by
      cases boundVar with
      | head => rfl
      | tail boundVar => cases boundVar), rawGeometric_count _ (positive point)]
  exact QuasiBorel.SFinite.ofProbability_probability _

/-- The law of a regional call is the geometric law at its actual positive
argument, including certain success. The reading is supplied independently. -/
@[trust_claim] theorem call_law_on {argument : context ⊢ 𝕀} {region : Region context}
    (argumentSafe : Safe argument region)
    (positive : ∀ point : region.space.Carrier,
      lt zero (Safe.meaningOn argument region argumentSafe point).val)
    (safe : Safe (ch% Code.geometric argument : Code context .prob .nat) region)
    (point : region.space.Carrier) :
    (QuasiBorel.Probability.StandardBorel.toGiry (FirstOrder.standardBorel FirstOrder.nat)
        (Safe.meaningOn (ch% Code.geometric argument : Code context .prob .nat) region safe
          point)).val =
      Probability.Analysis.Count.Geometric.law
        (Safe.meaningOn argument region argumentSafe point).val := by
  let substitution : Substitution [.real .unitInterval] context :=
    (Assignment.cons argument Assignment.nil).substitution
  have imageSafe : ∀ {ty : Ty} (boundVar : Var [.real .unitInterval] ty),
      Safe (substitution boundVar) region
    | _, .head => argumentSafe
  let images := Safe.Substitution.SafeKit.Images.ofSafe imageSafe
  let positiveRegion : Region [.real .unitInterval] := fun input => lt zero input.1.val
  have argumentAt : ∀ input,
      (images.map input).1 = Safe.meaningOn argument region argumentSafe input := fun input =>
        Safe.Substitution.SafeKit.Images.lookup_map images .head input
  have maps : ∀ input, positiveRegion (images.map input) := by
    intro input
    change lt zero (images.map input).1.val
    rw [argumentAt]
    exact positive input
  have sourceSafe : Safe Code.geometric positiveRegion := geometric_safe fun _ member => member
  obtain ⟨chosenSafe, read⟩ := Safe.Substitution.subst_safe Code.geometric substitution images maps sourceSafe
  have shape : (ch% Code.geometric argument : Code context .prob .nat) =
      Code.geometric.subst substitution := rfl
  have callRead :=
    congrArg (fun meaning => meaning point) (Safe.Meaning.meaningOn_congr safe chosenSafe shape)
  have equal : Safe.meaningOn (ch% Code.geometric argument : Code context .prob .nat) region safe
        point =
      Safe.meaningOn Code.geometric positiveRegion sourceSafe ⟨images.map point, maps point⟩ :=
    callRead.trans (read point)
  have observed := congrArg
    (fun law : QuasiBorel.Probability.Law (Meaning.Space.Types.space .nat) =>
      (QuasiBorel.Probability.StandardBorel.toGiry (FirstOrder.standardBorel FirstOrder.nat)
        law).val)
    equal
  have sourceLaw := geometric_law sourceSafe ⟨images.map point, maps point⟩
  have parameterLaw := congrArg
    (fun value : (Meaning.Space.Types.space (.real .unitInterval)).Carrier =>
      Probability.Analysis.Count.Geometric.law value.val)
    (argumentAt point)
  exact observed.trans (sourceLaw.trans parameterLaw)

/-- The global call rule is the whole-space instance of regional safety. -/
@[trust_claim] theorem call_safe {argument : context ⊢ 𝕀} (argumentSafe : Safe argument Set.univ)
    (positive : ∀ input, lt zero (Safe.Meaning.meaning argument argumentSafe input).val) :
    Safe (ch% Code.geometric argument : Code context .prob .nat) Set.univ := by
  apply call_safe_on argumentSafe
  intro point
  rw [Safe.Meaning.meaningOn_eq_meaning argument argumentSafe argumentSafe]
  exact positive point.val

/-- Promotion of a call changes no law: its kernel is the raw global source
at the call's actual argument, without a global probability reading. -/
theorem call_raw_kernel {environment : FirstOrderContext context} {argument : context ⊢ 𝕀}
    (pure : Pure argument) (argumentSafe : Safe argument Set.univ)
    (reading : Safe.FirstOrder.FirstOrderInterpretation environment .nat
      (ch% Code.geometric argument : Code context .prob .nat))
    (input : Env base context) :
    reading.kernel input = rawReading.kernel (argument.eval base pure input, ()) := by
  let rawCall : Safe.FirstOrder.FirstOrderInterpretation environment .nat
      (Code.rawGeometric.subst (RePPL.Ch.Syntax.Binding.Assignment.cons argument
        RePPL.Ch.Syntax.Binding.Assignment.nil).substitution) :=
    rawReading.subst environment _ (callSubstitution_safe argumentSafe)
  refine (Safe.FirstOrder.FirstOrderInterpretation.kernel_promote_apply reading rawCall input).trans
    ?_
  exact Safe.FirstOrder.FirstOrderInterpretation.kernel_subst_apply rawCall rawReading
    (callSubstitution_pure pure) (callSubstitution_safe argumentSafe) input

/-- Every safely promoted call has a positive success argument. -/
@[trust_claim] theorem call_positive {environment : FirstOrderContext context}
    {argument : context ⊢ 𝕀} (pure : Pure argument) (argumentSafe : Safe argument Set.univ)
    (reading : Safe.FirstOrder.FirstOrderInterpretation environment .nat
      (ch% Code.geometric argument : Code context .prob .nat))
    (input : Env base context) : lt zero (argument.eval base pure input).val := by
  apply Classical.byContradiction
  intro outside
  have origin : (argument.eval base pure input).val = zero :=
    le_antisymm (not_lt_iff_le.mp outside) (argument.eval base pure input).property.1
  have read := call_raw_kernel pure argumentSafe reading input
  rw [raw_kernel_zero _ origin] at read
  have mass := (reading.kernel_isProbability input).univ_eq_one
  rw [read] at mass
  have vanished : (Measure.zero (Space.discrete Nat)) Set.univ = ENNReal.zero :=
    Measure.zero_apply _
  rw [vanished] at mass
  exact ENNReal.one_ne_zero mass.symm

/-- Every safe promoted call has the geometric law at its necessarily
positive actual parameter, including certain success. -/
@[trust_claim] theorem geometric_kernel {environment : FirstOrderContext context}
    {argument : context ⊢ 𝕀} (pure : Pure argument) (argumentSafe : Safe argument Set.univ)
    (reading : Safe.FirstOrder.FirstOrderInterpretation environment .nat
      (ch% Code.geometric argument : Code context .prob .nat))
    (input : Env base context) :
    reading.kernel input =
      Probability.Analysis.Count.Geometric.law (argument.eval base pure input).val := by
  rw [call_raw_kernel pure argumentSafe reading input]
  exact raw_kernel_positive _ (call_positive pure argumentSafe reading input)

/-- The parameter placed in the raw source's context. -/
theorem enter_measurable :
    MeasurableMap (FirstOrder.real .unitInterval).space successEnvironment.space
      (fun success => (success, ())) :=
  Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ ())

/-- The raw s-finite kernel: zero at zero success and the geometric law on
positive success parameters. This is not a global probability reading. -/
@[trust_claim] noncomputable def kernel :
    Kernel (FirstOrder.real .unitInterval).space (Space.discrete Nat) :=
  rawReading.kernel.precomp _ enter_measurable

@[trust_claim] theorem kernel_zero (success : base.Refined .unitInterval)
    (origin : success.val = zero) : kernel success = Measure.zero (Space.discrete Nat) := by
  rw [kernel, Kernel.precomp_apply]
  exact raw_kernel_zero _ origin

@[trust_claim] theorem kernel_positive (success : base.Refined .unitInterval)
    (positive : lt zero success.val) :
    kernel success = Probability.Analysis.Count.Geometric.law success.val := by
  rw [kernel, Kernel.precomp_apply]
  exact raw_kernel_positive _ positive

/-- A safely promoted call precomposes the global raw kernel with its actual
success parameter. Its reading implies the argument is positive. -/
@[trust_claim] theorem call_kernel_precomp {environment : FirstOrderContext context}
    {argument : context ⊢ 𝕀} (evidence : ValueEvidence environment (.real .unitInterval) argument)
    (argumentSafe : Safe argument Set.univ)
    (reading : Safe.FirstOrder.FirstOrderInterpretation environment .nat
      (ch% Code.geometric argument : Code context .prob .nat)) :
    reading.kernel = kernel.precomp _ evidence.measurable := by
  refine Kernel.ext fun input => ?_
  rw [call_raw_kernel evidence.pure argumentSafe reading, Kernel.precomp_apply, kernel,
    Kernel.precomp_apply]

end RePPL.Distributions.Geometric.Kernel
