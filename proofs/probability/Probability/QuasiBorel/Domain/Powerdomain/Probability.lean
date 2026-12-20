module

public import Probability.QuasiBorel.Domain.Powerdomain.Laws
public import Probability.QuasiBorel.Domain.Powerdomain.Operations
public import Probability.QuasiBorel.Domain.Refinement

/-!
# The probability predomain `P`

`P D` is the refinement of `T D` to the points of mass exactly one. The
predicate is admissible because mass preserves chain suprema. Its points, order
and suprema are those of `T D`, and its random families are the generated
families of mass one (`Predomain.refine_random_iff` at `massOne D`, then
`Powerdomain.random_iff`). Promotion of a map into mass one is
`Predomain.refine`, the inclusion is `Predomain.forget`, and
`include (promote u) = u` is `Predomain.forget_refine`.

Finite mass without a fixed bound is not a refinement: the scaled point masses
`n · δ_a` have finite masses increasing to infinity (`finiteMass_not_admissible`).

`P` acts on maps by push-forward (`probabilityMap`), packaged as an
endofunctor of `totalCategory realSource` (`probabilityFunctor`).

On a discrete carrier the order of `P` is equality
(`probability_discrete_le_iff`): a bounded test `g ≤ c` and its complement
`c - g` sum to `c` under every law of mass one, and every test is the supremum
of its bounded approximations.

Not claimed: a map `lift D → P D`, since `lift Empty` has a point and
`P Empty` has none (`probability_empty`).
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Powerdomain

public section

open Probability.Domain
open Probability.Real (ENNReal)
open Probability.QuasiBorel.SFinite (realSource)
open Probability.QuasiBorel.Domain.Predomain hiding kleisli strength

universe v

variable {D : Predomain.{0, v} realSource}

/-- Mass exactly one is admissible: mass preserves chain suprema. -/
noncomputable def massOne (D : Predomain.{0, v} realSource) : Refinement (powerdomain D) where
  holds := fun point => mass D point = ENNReal.one
  closed := fun chain increasing holds =>
    ((mass D).property.preserves chain increasing).trans
      ((congrArg ENNReal.iSup (funext holds)).trans (ENNReal.iSup_const ENNReal.one))

theorem massOne_holds (D : Predomain.{0, v} realSource) (point : (powerdomain D).space.Carrier) :
    (massOne D).holds point ↔ mass D point = ENNReal.one :=
  Iff.rfl

/-- Finite mass is not admissible once `D` has a point: the masses of
`w_n · δ_a`, with `w_n` the partial sums of ones, are finite and increase to
infinity. -/
theorem finiteMass_not_admissible (point : D.space.Carrier) :
    ¬ (powerdomain D).order.Admissible (fun value => ENNReal.Finite (mass D value)) := by
  intro admissible
  let weights := ENNReal.partialSum (fun _ => ENNReal.one)
  let chain : Nat → (powerdomain D).space.Carrier :=
    fun index => scale D (weights index, pure D point)
  have increasing : (powerdomain D).order.Chain chain := fun first second included =>
    (le_iff _ _).mpr (fun (test : Hom D weight) =>
      ENNReal.mul_le_mul_right (ENNReal.partialSum_monotone _ included) (test point))
  have stage : ∀ index, mass D (chain index) = weights index := fun index =>
    ENNReal.mul_one (weights index)
  have weightsFinite : ∀ index, ENNReal.Finite (weights index) := by
    intro index
    induction index with
    | zero => exact True.intro
    | succ index previous => exact ENNReal.add_finite previous True.intro
  have total : mass D ((powerdomain D).order.sup chain increasing) = ENNReal.top := by
    refine ((mass D).property.preserves chain increasing).trans ?_
    show ENNReal.iSup (fun index => mass D (chain index)) = ENNReal.top
    rw [funext stage]
    exact ENNReal.tsum_const_of_ne_zero ENNReal.one_ne_zero
  have finite : ENNReal.Finite (mass D ((powerdomain D).order.sup chain increasing)) :=
    admissible chain increasing (fun index => by
      show ENNReal.Finite (mass D (chain index))
      rw [stage index]
      exact weightsFinite index)
  rw [total] at finite
  exact finite

end

end Probability.QuasiBorel.Domain.Powerdomain

namespace Probability.QuasiBorel.Domain.Predomain

public section

open Probability.QuasiBorel.SFinite (realSource)

universe v

/-- `P D`, the probability predomain: the points of `T D` of mass one. Its
random families are named by `refine_random_iff` and `Powerdomain.random_iff`. -/
@[expose] noncomputable def probability (D : Predomain.{0, v} realSource) :
    Predomain realSource :=
  Refine (powerdomain D) (Powerdomain.massOne D)

end

end Probability.QuasiBorel.Domain.Predomain

namespace Probability.QuasiBorel.Domain.Powerdomain

public section

open Probability.Domain
open Probability.Measure hiding Space
open Probability.Measure.Real (Carrier borel)
open Probability.Real (ENNReal)
open Probability.QuasiBorel.SFinite (realSource)
open Probability.QuasiBorel.Domain.Predomain hiding kleisli strength

universe v w

/-- No law of mass one lives on an empty carrier: there the unit test is the
zero test, so every law has mass zero. -/
theorem probability_empty (D : Predomain.{0, v} realSource) (empty : D.space.Carrier → False) :
    (Predomain.probability D).space.Carrier → False := fun point => by
  have same : Hom.constant D weight ENNReal.one = Hom.constant D weight ENNReal.zero :=
    Hom.ext (fun a => (empty a).elim)
  have massZero : mass D point.val = ENNReal.zero := by
    rw [mass_apply, same, functional_constant, ENNReal.zero_mul]
  exact ENNReal.one_ne_zero (((massOne_holds D point.val).mp point.property).symm.trans massZero)

/-- `P` on maps: push-forward, which keeps mass one (`mass_map`). -/
noncomputable def probabilityMap {D : Predomain.{0, v} realSource}
    {E : Predomain.{0, w} realSource} (function : Hom D E) :
    Hom (Predomain.probability D) (Predomain.probability E) :=
  refine (Hom.comp (map function) (forget (powerdomain D) (massOne D)))
    (fun point => (massOne_holds E _).mpr
      ((mass_map function point.val).trans ((massOne_holds D point.val).mp point.property)))

theorem probabilityMap_apply {D : Predomain.{0, v} realSource} {E : Predomain.{0, w} realSource}
    (function : Hom D E) (point : (Predomain.probability D).space.Carrier) :
    (probabilityMap function point).val = map function point.val :=
  id rfl

/-- `P` as an endofunctor of predomains and continuous maps. -/
@[expose] noncomputable def probabilityFunctor :
    OrderFunctor (totalCategory.{0, v} realSource) (totalCategory realSource) where
  obj := Predomain.probability
  map := probabilityMap
  map_identity := fun D => Hom.ext (fun point => Subtype.ext ((probabilityMap_apply _ point).trans
    (congrArg (fun morphism : Hom (powerdomain D) (powerdomain D) => morphism point.val)
      map_identity)))
  map_comp := fun after before => Hom.ext (fun point => Subtype.ext
    ((probabilityMap_apply _ point).trans
      ((congrArg (fun morphism => morphism point.val) (map_comp before after)).trans
        ((congrArg (map after) (probabilityMap_apply before point).symm).trans
          (probabilityMap_apply after (probabilityMap before point)).symm))))

/-! ### Laws on discrete carriers -/

section Discrete

variable {X : Space.{0, v} realSource}

/-- A pointwise function of a test's values that is measurable in the value is
a test on a discrete predomain. -/
private noncomputable def reading (test : Hom (discrete X) weight) (function : ENNReal → ENNReal)
    (measurable : ∀ {values : Carrier → ENNReal},
      ENNRealMeasurable borel values → ENNRealMeasurable borel (fun seed => function (values seed))) :
    Hom (discrete X) weight :=
  ⟨⟨fun point => function (test point), fun accepted =>
    (measurable (ENNRealMeasurable.of_measurableMap (test.val.map_random accepted))).measurableMap⟩,
   CPO.continuous_from_discrete _ _⟩

private theorem reading_apply (test : Hom (discrete X) weight) (function : ENNReal → ENNReal)
    (measurable : ∀ {values : Carrier → ENNReal},
      ENNRealMeasurable borel values → ENNRealMeasurable borel (fun seed => function (values seed)))
    (point : X.Carrier) : reading test function measurable point = function (test point) :=
  rfl

/-- On `P (discrete X)` the induced order is equality. A bounded test `g ≤ c`
and its complement `c - g` have functionals summing to `c` at both laws, so
equal; every test is the supremum of its bounded approximations. -/
theorem probability_discrete_le_iff (first second : (probability (discrete X)).space.Carrier) :
    (probability (discrete X)).order.le first second ↔ first = second := by
  refine ⟨fun below => ?_, fun equal => equal ▸ (probability (discrete X)).order.refl first⟩
  have firstMass := (massOne_holds (discrete X) first.val).mp first.property
  have secondMass := (massOne_holds (discrete X) second.val).mp second.property
  have tested : ∀ test, ENNReal.le (functional first.val test) (functional second.val test) :=
    (le_iff first.val second.val).mp below
  have bounded : ∀ (test : Hom (discrete X) weight) (bound : ENNReal), ENNReal.Finite bound →
      (∀ point, ENNReal.le (test point) bound) →
      functional first.val test = functional second.val test := by
    intro test bound finite under
    let complement := reading test (fun value => ENNReal.sub bound value)
      (fun measurable => (ENNRealMeasurable.constant _ bound).sub measurable)
    have complementApply : ∀ point, complement point = ENNReal.sub bound (test point) :=
      fun point => reading_apply test _ _ point
    have whole : Hom.comp weightAdd (pair complement test) = Hom.constant (discrete X) weight bound :=
      Hom.ext (fun point => by
        show ENNReal.add (complement point) (test point) = bound
        rw [complementApply]
        exact ENNReal.sub_add_cancel (under point))
    have total : ∀ point : (probability (discrete X)).space.Carrier,
        ENNReal.add (functional point.val complement) (functional point.val test) = bound := by
      intro point
      rw [← functional_weightAdd, whole, functional_constant,
        (massOne_holds (discrete X) point.val).mp point.property, ENNReal.mul_one]
    have secondFinite : ENNReal.Finite (functional second.val complement) :=
      ENNReal.finite_of_le (total second ▸ ENNReal.le_self_add _ _) finite
    refine ENNReal.le_antisymm (tested test) ?_
    refine ENNReal.le_of_add_le_add_left_of_finite secondFinite ?_
    rw [total second, ← total first]
    exact ENNReal.add_le_add_right (tested complement) _
  apply Subtype.ext
  apply ext
  intro (test : Hom (discrete X) weight)
  let tests : Nat → Hom (discrete X) weight := fun index =>
    reading test (fun value => ENNReal.approximation value index)
      (fun measurable => measurable.approximation index)
  have testsApply : ∀ index point, tests index point = ENNReal.approximation (test point) index :=
    fun index point => reading_apply test _ _ point
  have increasing : (exponential (discrete X) weight).order.Chain tests :=
    fun first second included point => by
      show ENNReal.le (tests first point) (tests second point)
      rw [testsApply, testsApply]
      exact ENNReal.approximation_monotone (test point) included
  have limit : (exponential (discrete X) weight).order.sup tests increasing = test :=
    Hom.ext (fun point => by
      show ENNReal.iSup (fun index => tests index point) = test point
      rw [funext (fun index => testsApply index point)]
      exact ENNReal.iSup_approximation (test point))
  rw [← limit, (functional first.val).property.preserves tests increasing,
    (functional second.val).property.preserves tests increasing]
  show ENNReal.iSup (fun index => functional first.val (tests index)) =
    ENNReal.iSup (fun index => functional second.val (tests index))
  exact congrArg ENNReal.iSup (funext (fun index =>
    bounded (tests index) _ (ENNReal.partialSum_finite ENNReal.rationalBasis_finite index)
      (fun point => by
        rw [testsApply]
        exact ENNReal.approximation_le_partialSum (test point) index)))

end Discrete

end

end Probability.QuasiBorel.Domain.Powerdomain
