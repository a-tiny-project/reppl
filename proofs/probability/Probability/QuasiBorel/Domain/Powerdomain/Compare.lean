module

public import Probability.QuasiBorel.Domain.Powerdomain.FixedPoint
public import Probability.QuasiBorel.SFinite.Iteration
public import Probability.QuasiBorel.SFinite.Strength
public import Probability.QuasiBorel.SFinite.Bind
public import Probability.QuasiBorel.SFinite.Monad
import Probability.Measure.Integral.Lebesgue.Measure

/-!
# The s-finite model inside `T`

Every represented s-finite law is a point of `T`: `ofLaw D μ` integrates each
test against `μ` (`functional_ofLaw`), and `ofLaw D` is a quasi-Borel map from
the s-finite law object, because accepted families of laws have generated
expectations (`expectation_generated`). It is defined at every predomain `D`.
Conversely, every generated family of randomizations is the image of an
accepted family of laws (`generate_lawful`).

Integration is monotone in the setwise order of measures at every predomain
(`ofLaw_monotone`). At an equality-ordered carrier indicators of measurable
sets instantiate the general weight indicator as continuous tests, so the
order of `T (discrete X)` restricted to laws
is exactly the setwise order, Pro's (9) (`ofLaw_le_iff`), and `ofLaw` is
injective there (`ofLaw_injective`). No standard-Borel premise is used.

`ofLaw` preserves return, zero, scaling, countable sums, push-forward,
strength and bind, at arbitrary predomains, since tests carry each equation.
Bind takes any continuous continuation that reads the s-finite kernel through
`ofLaw`.

A family of laws on a discrete carrier is a continuous map
`ofFamily X E f : discrete X → T E`. The least s-finite law of a positive map is the
least fixed point of every continuous body that reads families through
`ofFamily`, Pro's (10) (`ofLaw_least`).

Not claimed: injectivity or an isomorphism at ordered higher types, where the
counterexample of Pro's powerdomain report §1.2 stands. The isomorphism of
represented laws with `T (discrete X)` is in `CompareIso`.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Powerdomain

public section

open Probability.Domain
open Probability.Measure hiding Space
open Probability.Measure.Real (borel Carrier volume)
open Probability.Measure.StandardBorel (RealPair.encode RealPair.decode)
open Probability.Real (ENNReal)
open Probability.QuasiBorel.SFinite (realSource weightSpace Law)
open Probability.QuasiBorel.Domain.Predomain hiding kleisli strength
open Probability.QuasiBorel.Domain.Factorization

universe u v w

variable {D : Predomain.{0, v} realSource} {E : Predomain.{0, w} realSource}

/-! ### Laws as points of `T` -/

/-- `ofLaw D : SFinite.object D → T D`, `ofLaw D μ h = ∫ h dμ`, at every predomain. -/
noncomputable def ofLaw (D : Predomain.{0, v} realSource) :
    QuasiBorel.Hom (SFinite.object D.space) (powerdomain D).space where
  toFun := fun law => ⟨expectationMap D law,
    RandomClosure.image_point
      (expectation_generated ((SFinite.object D.space).constant law))
      (Probability.Real.Construction.Dedekind.zero : Carrier)⟩
  map_random := fun accepted => expectation_generated accepted

theorem functional_ofLaw (law : Law D.space) (test : Hom D weight) :
    functional (ofLaw D law) test = lintegral law.val test.val :=
  expectation_apply law test

/-! ### Generated families are laws -/

/-- A random family of randomizations is the image under `ofLaw` of an
accepted family of laws: the family run on paired seeds, against
`pairKernel`. -/
theorem generate_lawful {random : Carrier → Hom line (lift D)}
    (accepted : (randomizations D).space.Random random) :
    ∃ laws : Carrier → Law D.space, (SFinite.object D.space).Random laws ∧
      ∀ seed, generate D (random seed) = ofLaw D (laws seed) := by
  let generator : Carrier → (lift D).space.Carrier :=
    fun code => random (RealPair.decode code).1 (RealPair.decode code).2
  have generatorAccepted : (lift D).space.Random generator :=
    accepted (randomPair := fun code => RealPair.decode code)
      ⟨MeasurableMap.comp (Probability.Measure.Space.first_measurable borel borel)
          StandardBorel.RealPair.decode_measurable,
        MeasurableMap.comp (Probability.Measure.Space.second_measurable borel borel)
          StandardBorel.RealPair.decode_measurable⟩
  let presentation : Carrier → SFinite.Presentation D.space := fun seed =>
    { random := generator, accepted := generatorAccepted, sourceMeasure := pairKernel seed,
      sfinite := pairKernelSFinite.measure seed }
  let family : SFinite.Family D.space (fun seed => (presentation seed).toLaw) :=
    { random := generator, accepted := generatorAccepted, kernel := pairKernel,
      sfinite := pairKernelSFinite, law := fun _ => rfl }
  refine ⟨fun seed => (presentation seed).toLaw, ⟨family⟩,
    fun seed => ext (fun (test : Hom D weight) => ?_)⟩
  have measurable : MeasurableMap borel (lift D).space.toMeasurable generator :=
    Space.random_measurable generatorAccepted
  have extended : ENNRealMeasurable (lift D).space.toMeasurable (extend weightPointed test) :=
    SFinite.weight_measurable (extend weightPointed test).val
  have along : ENNRealMeasurable borel (fun code => extend weightPointed test (generator code)) :=
    ENNRealMeasurable.of_measurableMap
      ((extend weightPointed test).val.map_random generatorAccepted)
  have zeroOutside : ∀ point : (lift D).space.Carrier, ¬Set.range Sum.inr point →
      extend weightPointed test point = ENNReal.zero := by
    intro point outside
    cases point with
    | inl _ => rfl
    | inr value => exact False.elim (outside ⟨value, rfl⟩)
  refine (functional_generate (random seed) test).trans ((functional_ofLaw _ test).trans ?_).symm
  calc lintegral ((presentation seed).toLaw).val test.val
      = lintegral (((pairKernel seed).map generator measurable).comap
          (Space.inrEmbedding (Space.terminal realSource) D.space)) (fun point => test point) :=
        rfl
    _ = lintegral ((pairKernel seed).map generator measurable) (extend weightPointed test) :=
        lintegral_comap_of_zero_outside _ _ extended zeroOutside
    _ = lintegral (pairKernel seed) (fun code => extend weightPointed test (generator code)) :=
        lintegral_map (pairKernel seed) generator measurable extended
    _ = lintegral volume
          (fun inner => extend weightPointed test (generator (RealPair.encode (seed, inner)))) :=
        lintegral_pairKernel seed along
    _ = lintegral volume (fun inner => extend weightPointed test (random seed inner)) := by
        apply lintegral_congr
        intro inner
        show extend weightPointed test
            (random (RealPair.decode (RealPair.encode (seed, inner))).1
              (RealPair.decode (RealPair.encode (seed, inner))).2) = _
        rw [StandardBorel.RealPair.decode_encode]

/-! ### (9): the setwise order -/

/-- Setwise order of laws gives the order of their points, at every predomain. -/
theorem ofLaw_monotone (left right : Law D.space)
    (below : ∀ region, D.space.toMeasurable.Measurable region →
      ENNReal.le (left.val region) (right.val region)) :
    (powerdomain D).order.le (ofLaw D left) (ofLaw D right) :=
  (le_iff _ _).mpr (fun (test : Hom D weight) => by
    rw [functional_ofLaw, functional_ofLaw]
    exact lintegral_mono_measure test.val left.val right.val below)

/-- Integration of a measurable Scott-open indicator reads the set's mass. -/
theorem lintegral_weightIndicator (law : Law D.space) (region : D.space.Carrier → Prop)
    (scottOpen : D.order.ScottOpen region)
    (measurable : D.space.toMeasurable.Measurable region) :
    lintegral law.val (weightIndicator D region scottOpen measurable).val = law.val region := by
  have equal : (weightIndicator D region scottOpen measurable).val.toFun =
      ennrealIndicator region (fun _ => ENNReal.one) :=
    funext (weightIndicator_apply D region scottOpen measurable)
  exact (congrArg (lintegral law.val) equal).trans
    (apply_eq_lintegral_indicator law.val measurable).symm

theorem functional_ofLaw_weightIndicator (law : Law D.space) (region : D.space.Carrier → Prop)
    (scottOpen : D.order.ScottOpen region)
    (measurable : D.space.toMeasurable.Measurable region) :
    functional (ofLaw D law) (weightIndicator D region scottOpen measurable) = law.val region :=
  (functional_ofLaw (D := D) law _).trans (lintegral_weightIndicator (D := D) law region scottOpen measurable)

section Discrete

variable {X : Space.{0, v} realSource}

/-- Pro's (9): at a discrete carrier the order of `T` on laws is setwise. -/
theorem ofLaw_le_iff (left right : Law X) :
    (powerdomain (discrete X)).order.le (ofLaw (discrete X) left) (ofLaw (discrete X) right) ↔
      ∀ region, X.toMeasurable.Measurable region →
        ENNReal.le (left.val region) (right.val region) := by
  refine ⟨fun below region measurable => ?_, ofLaw_monotone (D := discrete X) left right⟩
  have tested := (le_iff _ _).mp below
    (weightIndicator (discrete X) region (CPO.discrete_scottOpen region) measurable)
  exact Eq.mp (congrArg (fun reading => ENNReal.le reading _)
      (functional_ofLaw_weightIndicator (D := discrete X) left region (CPO.discrete_scottOpen region) measurable))
    (Eq.mp (congrArg (fun reading => ENNReal.le _ reading)
      (functional_ofLaw_weightIndicator (D := discrete X) right region (CPO.discrete_scottOpen region) measurable)) tested)

theorem ofLaw_injective (left right : Law X) :
    ofLaw (discrete X) left = ofLaw (discrete X) right ↔ left = right := by
  refine ⟨fun equal => ?_, fun equal => equal ▸ rfl⟩
  have forward := (ofLaw_le_iff left right).mp (equal ▸ (powerdomain (discrete X)).order.refl _)
  have backward := (ofLaw_le_iff right left).mp (equal ▸ (powerdomain (discrete X)).order.refl _)
  exact SFinite.Law.ext (Measure.ext fun region measurable =>
    ENNReal.le_antisymm (forward region measurable) (backward region measurable))

end Discrete

/-! ### The s-finite operations -/

theorem ofLaw_pure (point : D.space.Carrier) :
    ofLaw D (SFinite.pure D.space point) = pure D point :=
  ext (fun (test : Hom D weight) => (functional_ofLaw _ test).trans
    (lintegral_dirac _ point (SFinite.weight_measurable test.val)))

theorem ofLaw_zero : ofLaw D (SFinite.zero D.space) = zero D :=
  ext (fun (test : Hom D weight) => (functional_ofLaw _ test).trans
    ((lintegral_zero_measure test.val).trans (functional_zero test).symm))

theorem ofLaw_scale (factor : ENNReal) (law : Law D.space) :
    ofLaw D (SFinite.scale D.space (factor, law)) = scale D (factor, ofLaw D law) :=
  ext (fun (test : Hom D weight) => by
    rw [functional_ofLaw, SFinite.scale_val, lintegral_smul_measure, functional_scale,
      functional_ofLaw])

theorem ofLaw_sum (laws : Nat → Law D.space) :
    ofLaw D (SFinite.Law.sum laws) = sum D (fun index => ofLaw D (laws index)) :=
  ext (fun (test : Hom D weight) => by
    rw [functional_ofLaw, SFinite.Law.sum_val, lintegral_sum, functional_sum]
    exact congrArg ENNReal.tsum (funext (fun index => (functional_ofLaw _ test).symm)))

theorem ofLaw_map (function : Hom D E) (law : Law D.space) :
    ofLaw E (SFinite.map function.val law) = map function (ofLaw D law) :=
  ext (fun (test : Hom E weight) => by
    rw [functional_ofLaw, SFinite.map_val, lintegral_map _ _ _ (SFinite.weight_measurable test.val),
      functional_map, functional_ofLaw]
    rfl)

theorem ofLaw_strength (point : D.space.Carrier) (law : Law E.space) :
    ofLaw (product D E) (SFinite.strength D.space E.space (point, law)) =
      strength D E (point, ofLaw E law) :=
  ext (fun (test : Hom (product D E) weight) => by
    refine (functional_ofLaw (D := product D E) _ test).trans ?_
    rw [functional_strength, functional_ofLaw]
    show lintegral (SFinite.map (QuasiBorel.Space.pairLeft D.space E.space point) law).val test.val = _
    exact (congrArg (fun measure => lintegral measure test.val)
      (SFinite.map_val (QuasiBorel.Space.pairLeft D.space E.space point) law)).trans
        (lintegral_map _ _ _ (SFinite.weight_measurable test.val)))

/-- Bind, for any continuous continuation that reads the s-finite kernel through `ofLaw`. -/
theorem ofLaw_bind (law : Law D.space) (kernel : QuasiBorel.Hom D.space (SFinite.object E.space))
    (continuation : Hom D (powerdomain E))
    (reads : ∀ point, continuation point = ofLaw E (kernel point)) :
    ofLaw E (SFinite.bind law kernel) = bind D E (ofLaw D law, continuation) :=
  ext (fun (test : Hom E weight) => by
    rw [functional_ofLaw, SFinite.bind_val, Measure.lintegral_bind _ _ (SFinite.weight_measurable test.val),
      functional_bind, functional_ofLaw]
    refine congrArg (lintegral law.val) (funext (fun point => ?_))
    show lintegral (kernel point).val test.val = functional (continuation point) test
    rw [reads point, functional_ofLaw])

/-! ### (10): least laws are least fixed points -/

/-- A family of laws on a discrete carrier, read as a continuous map into `T E`. -/
noncomputable def ofFamily (X : Space.{0, u} realSource) (E : Predomain.{0, w} realSource)
    (family : SFinite.FamilyHom X E.space) : Hom (discrete X) (powerdomain E) :=
  ⟨QuasiBorel.Hom.comp (ofLaw E) family, CPO.continuous_from_discrete _ _⟩

theorem ofFamily_apply (X : Space.{0, u} realSource) (family : SFinite.FamilyHom X E.space)
    (point : X.Carrier) : ofFamily X E family point = ofLaw E (family point) :=
  id rfl

/-- Pro's (10): if the continuous body reads every s-finite family through
`ofFamily`, the least s-finite law is its least fixed point. -/
theorem ofLaw_least (X : Space.{0, u} realSource) (E : Predomain.{0, w} realSource)
    (F : SFinite.PositiveMap X E.space X E.space)
    (body : Hom (exponential (discrete X) (powerdomain E))
      (exponential (discrete X) (powerdomain E)))
    (reads : ∀ family, body (ofFamily X E family) = ofFamily X E (F.operator family)) :
    ofFamily X E (SFinite.least F) =
      Predomain.fix (exponential (discrete X) (powerdomain E))
        (pointedExponential (discrete X) (powerdomain E) (pointed E)) body := by
  have iterates : ∀ stage, Nat.repeat (fun candidate => body candidate) stage
      (Hom.constant (discrete X) (powerdomain E) (zero E)) =
        ofFamily X E (SFinite.unroll F stage) := by
    intro stage
    induction stage with
    | zero => exact Hom.ext (fun _ => ofLaw_zero.symm)
    | succ stage previous =>
        show body (Nat.repeat (fun candidate => body candidate) stage _) = _
        rw [previous, reads]
        rfl
  refine Hom.ext (fun point => ext (fun (test : Hom E weight) => ?_))
  rw [functional_fix]
  refine ((functional_ofLaw _ test).trans (SFinite.least_lintegral F point test.val)).trans ?_
  exact congrArg ENNReal.iSup (funext (fun stage => by
    rw [iterates stage]
    exact (functional_ofLaw _ test).symm))

end

end Probability.QuasiBorel.Domain.Powerdomain
