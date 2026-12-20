module

public import Probability.QuasiBorel.Domain.Powerdomain.Lift
public import Probability.QuasiBorel.Domain.Powerdomain.Probability
public import Probability.QuasiBorel.Domain.Partial

/-!
# Casts into refinements

The reject-or-return cast `cast_φ : A → T {x : A | φ x}` returns `η x` when
`φ x` holds and the zero law otherwise. It is a morphism exactly when `φ` is
ω-Scott-open and measurable along every random element (`cast_iff`; Pro's types
report §1.5). Sufficiency is partial return: `classify` the region and follow
with `ofLift`. Necessity reads the mass, `mass ∘ cast_φ = 1_φ`: monotonicity
gives upward closure, chain suprema give finite-stage entry, and quasi-Borel
morphicity gives measurability. Strictly positive mass is such a predicate
(`positiveMass`).

On the refinement the cast returns (`cast_comp_forget`), so its Kleisli
extension `restriction` is a left inverse of `T i`, Pro's powerdomain report
§1.5 (`restriction_map_forget`).

Mass one is admissible but not open. `δ_a ≤ 2 δ_a` leaves it, and
`w_n δ_a ↑ δ_a` enters it only at the limit, so the mass-one cast is not a
morphism once `D` has a point (`massOne_cast_not_continuous`).

On `P Bool`, whose order is equality (`probability_discrete_le_iff`),
`μ = Σ δ_{t_n}` and `ν = μ + δ_{t_∞}` are distinct laws with equal pushforwards
into `T (T Bool)` (`massOne_inclusion_collision`, Pro's powerdomain report
§1.2), so `T i` is not injective.

A closure contract with arguments fixed by a captured environment is
chain-closed in each fibre and need not be closed jointly: with captures
`0 ≤ 1 ≤ 2 ≤ … ↑ ∞` in `W`, a copy of `ω + 1`, empty argument sets at finite
captures and the unit at `∞`, the constant zero closure meets every finite
mass-one contract and fails the limit one
(`capture_contract_not_jointly_closed`).

Not claimed: casts that return a success/failure tag as a value, which need the
complement open too, and total repair maps into a refinement.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Powerdomain

public section

open Probability.Domain
open Probability.Measure hiding Space
open Probability.Measure.Real (Carrier borel)
open Probability.Real (ENNReal)
open Probability.QuasiBorel.SFinite (realSource weightSpace weight_measurable)
open Probability.QuasiBorel.Domain.Predomain hiding kleisli strength

universe v w x

variable {A : Predomain.{0, v} realSource} {D : Predomain.{0, w} realSource}

/-! ### The reject-or-return cast -/

open Classical in
/-- `cast_φ x = η ⟨x, φ x⟩` when `φ x` holds, and `0` otherwise. -/
noncomputable def castValue (A : Predomain.{0, v} realSource) (r : Refinement A)
    (point : A.space.Carrier) : (powerdomain (Refine A r)).space.Carrier :=
  if inside : r.holds point then pure (Refine A r) ⟨point, inside⟩ else zero (Refine A r)

theorem castValue_inside {r : Refinement A} {point : A.space.Carrier} (inside : r.holds point) :
    castValue A r point = pure (Refine A r) ⟨point, inside⟩ :=
  dite_eq_left inside

theorem castValue_outside {r : Refinement A} {point : A.space.Carrier}
    (outside : ¬ r.holds point) : castValue A r point = zero (Refine A r) :=
  dite_eq_right outside

/-- The mass of the cast is the indicator of the predicate. -/
theorem mass_castValue (A : Predomain.{0, v} realSource) (r : Refinement A)
    (point : A.space.Carrier) :
    (r.holds point → mass (Refine A r) (castValue A r point) = ENNReal.one) ∧
      (¬ r.holds point → mass (Refine A r) (castValue A r point) = ENNReal.zero) :=
  ⟨fun inside => (congrArg (mass (Refine A r)) (castValue_inside inside)).trans (mass_pure _),
   fun outside => (congrArg (mass (Refine A r)) (castValue_outside outside)).trans mass_zero⟩

/-- Sufficiency, by partial return: classify the region, then `ofLift`. The
refinement `openRegion r.holds scottOpen` is `r` up to proof irrelevance. -/
noncomputable def cast (A : Predomain.{0, v} realSource) (r : Refinement A)
    (scottOpen : A.order.ScottOpen r.holds)
    (measurable : A.space.toMeasurable.Measurable r.holds) :
    Hom A (powerdomain (Refine A r)) :=
  Hom.comp (ofLift (Refine A r))
    (classify r.holds scottOpen measurable (Hom.identity (Refine A r)))

theorem cast_apply (A : Predomain.{0, v} realSource) (r : Refinement A)
    (scottOpen : A.order.ScottOpen r.holds)
    (measurable : A.space.toMeasurable.Measurable r.holds) (point : A.space.Carrier) :
    cast A r scottOpen measurable point = castValue A r point := by
  show ofLift (Refine A r) (classify r.holds scottOpen measurable (Hom.identity (Refine A r)) point) =
    castValue A r point
  by_cases inside : r.holds point
  · rw [classify_inside measurable (Hom.identity (Refine A r)) inside, castValue_inside inside]
    exact ofLift_up (Refine A r) ⟨point, inside⟩
  · have failed : classify r.holds scottOpen measurable (Hom.identity (Refine A r)) point =
        (liftPointed (Refine A r)).bottom := dite_eq_right inside
    rw [failed, castValue_outside inside]
    exact ofLift_failure (Refine A r)

/-- On the refinement the cast returns: `cast_φ ∘ i = η`. -/
theorem cast_comp_forget (A : Predomain.{0, v} realSource) (r : Refinement A)
    (scottOpen : A.order.ScottOpen r.holds)
    (measurable : A.space.toMeasurable.Measurable r.holds) :
    Hom.comp (cast A r scottOpen measurable) (forget A r) = pure (Refine A r) :=
  Hom.ext (fun point => (cast_apply A r scottOpen measurable point.val).trans
    (castValue_inside point.property))

/-- The restriction `T A → T {x | φ x}`, the Kleisli extension of the cast. -/
noncomputable def restriction (A : Predomain.{0, v} realSource) (r : Refinement A)
    (scottOpen : A.order.ScottOpen r.holds)
    (measurable : A.space.toMeasurable.Measurable r.holds) :
    Hom (powerdomain A) (powerdomain (Refine A r)) :=
  kleisli (cast A r scottOpen measurable)

theorem restriction_eq (A : Predomain.{0, v} realSource) (r : Refinement A)
    (scottOpen : A.order.ScottOpen r.holds)
    (measurable : A.space.toMeasurable.Measurable r.holds) :
    restriction A r scottOpen measurable = kleisli (cast A r scottOpen measurable) :=
  id rfl

/-- Pro's powerdomain report §1.5: the restriction is a left inverse of `T i`,
`r ∘ T i = id`. -/
theorem restriction_map_forget (A : Predomain.{0, v} realSource) (r : Refinement A)
    (scottOpen : A.order.ScottOpen r.holds)
    (measurable : A.space.toMeasurable.Measurable r.holds) :
    Hom.comp (restriction A r scottOpen measurable) (map (forget A r)) =
      Hom.identity (powerdomain (Refine A r)) := by
  rw [restriction_eq, kleisli_comp_map, cast_comp_forget, kleisli_pure]

/-- Necessity of openness: monotonicity gives upward closure, and preservation
of chain suprema gives finite-stage entry, since a supremum of zeros is zero. -/
theorem scottOpen_of_cast (A : Predomain.{0, v} realSource) (r : Refinement A)
    (cast : Hom A (powerdomain (Refine A r))) (agrees : ∀ point, cast point = castValue A r point) :
    A.order.ScottOpen r.holds := by
  let indicator : Hom A weight := Hom.comp (mass (Refine A r)) cast
  have indicator_inside : ∀ point, r.holds point → indicator point = ENNReal.one := fun point inside =>
    (congrArg (mass (Refine A r)) (agrees point)).trans ((mass_castValue A r point).1 inside)
  have indicator_outside : ∀ point, ¬ r.holds point → indicator point = ENNReal.zero :=
    fun point outside =>
      (congrArg (mass (Refine A r)) (agrees point)).trans ((mass_castValue A r point).2 outside)
  refine ⟨fun {lower upper} below inside => Classical.byContradiction (fun outside => ?_), ?_⟩
  · have grows := indicator.property.monotone below
    rw [indicator_inside lower inside, indicator_outside upper outside] at grows
    exact ENNReal.one_ne_zero (ENNReal.le_antisymm grows (ENNReal.zero_le _))
  · intro chain increasing inside
    refine Classical.byContradiction (fun none => ENNReal.one_ne_zero ?_)
    refine (indicator_inside _ inside).symm.trans ?_
    refine (indicator.property.preserves chain increasing).trans ?_
    show ENNReal.iSup (fun index => indicator (chain index)) = ENNReal.zero
    rw [funext (fun index => indicator_outside (chain index) (fun holds => none ⟨index, holds⟩))]
    exact ENNReal.iSup_const ENNReal.zero

/-- Necessity of measurability: the predicate is the preimage of `{1}` under
the measurable weight `mass ∘ cast`. -/
theorem measurable_of_cast (A : Predomain.{0, v} realSource) (r : Refinement A)
    (cast : Hom A (powerdomain (Refine A r))) (agrees : ∀ point, cast point = castValue A r point) :
    A.space.toMeasurable.Measurable r.holds := by
  have measurable := weight_measurable (QuasiBorel.Hom.comp (mass (Refine A r)).val cast.val)
  have single : A.space.toMeasurable.Measurable (Set.preimage
      (QuasiBorel.Hom.comp (mass (Refine A r)).val cast.val).toFun (ennrealSingleton ENNReal.one)) :=
    measurable.singleton ENNReal.one
  have equal : r.holds = Set.preimage (QuasiBorel.Hom.comp (mass (Refine A r)).val cast.val).toFun
      (ennrealSingleton ENNReal.one) := by
    apply Set.ext
    intro point
    show r.holds point ↔ mass (Refine A r) (cast point) = ENNReal.one
    rw [agrees point]
    by_cases inside : r.holds point
    · exact ⟨fun _ => (mass_castValue A r point).1 inside, fun _ => inside⟩
    · refine ⟨fun holds => (inside holds).elim, fun one => (ENNReal.one_ne_zero ?_).elim⟩
      exact one.symm.trans ((mass_castValue A r point).2 inside)
  rw [equal]
  exact fun {_} accepted => single accepted

/-- The characterization (Pro's types report §1.5). -/
theorem cast_iff (A : Predomain.{0, v} realSource) (r : Refinement A) :
    (∃ cast : Hom A (powerdomain (Refine A r)), ∀ point, cast point = castValue A r point) ↔
      A.order.ScottOpen r.holds ∧ A.space.toMeasurable.Measurable r.holds :=
  ⟨fun ⟨cast, agrees⟩ => ⟨scottOpen_of_cast A r cast agrees, measurable_of_cast A r cast agrees⟩,
   fun ⟨scottOpen, measurable⟩ =>
    ⟨cast A r scottOpen measurable, cast_apply A r scottOpen measurable⟩⟩

/-! ### A positive instance: strictly positive mass -/

/-- Strictly positive mass, admissible because it is Scott open. -/
noncomputable def positiveMass (D : Predomain.{0, w} realSource) : Refinement (powerdomain D) where
  holds := fun point => mass D point ≠ ENNReal.zero
  closed := fun chain increasing holds empty =>
    holds 0 (ENNReal.le_antisymm
      (empty ▸ (mass D).property.monotone ((powerdomain D).order.below_sup chain increasing 0))
      (ENNReal.zero_le _))

theorem positiveMass_scottOpen (D : Predomain.{0, w} realSource) :
    (powerdomain D).order.ScottOpen (positiveMass D).holds := by
  refine ⟨fun {lower upper} below positive empty => positive ?_, ?_⟩
  · exact ENNReal.le_antisymm (empty ▸ (mass D).property.monotone below) (ENNReal.zero_le _)
  · intro chain increasing positive
    refine Classical.byContradiction (fun none => positive ?_)
    refine ((mass D).property.preserves chain increasing).trans ?_
    show ENNReal.iSup (fun index => mass D (chain index)) = ENNReal.zero
    rw [funext (fun index => Classical.byContradiction
      (fun nonzero => none ⟨index, nonzero⟩))]
    exact ENNReal.iSup_const ENNReal.zero

theorem positiveMass_measurable (D : Predomain.{0, w} realSource) :
    (powerdomain D).space.toMeasurable.Measurable (positiveMass D).holds := by
  have measurable := weight_measurable (mass D).val
  have equal : (positiveMass D).holds =
      Set.complement (Set.preimage (mass D) (ennrealSingleton ENNReal.zero)) :=
    Set.ext (fun _ => Iff.rfl)
  have single : (powerdomain D).space.toMeasurable.Measurable
      (Set.preimage (mass D).val.toFun (ennrealSingleton ENNReal.zero)) :=
    measurable.singleton ENNReal.zero
  rw [equal]
  exact fun {_} accepted => (powerdomain D).space.toMeasurable.complement single accepted

/-! ### Mass one has no cast -/

/-- `δ_a ≤ 2 δ_a`: mass one is not upward closed. -/
theorem massOne_not_upward (point : D.space.Carrier) :
    ∃ lower upper : (powerdomain D).space.Carrier,
      (powerdomain D).order.le lower upper ∧ (massOne D).holds lower ∧
        ¬ (massOne D).holds upper := by
  refine ⟨pure D point, scale D (ENNReal.add ENNReal.one ENNReal.one, pure D point), ?_,
    (massOne_holds D _).mpr (mass_pure point), fun holds => ENNReal.one_add_one_ne_one ?_⟩
  · refine (le_iff _ _).mpr (fun (test : Hom D weight) => ?_)
    show ENNReal.le (test point) (ENNReal.mul (ENNReal.add ENNReal.one ENNReal.one) (test point))
    rw [ENNReal.mul_comm, ENNReal.mul_add, ENNReal.mul_one]
    exact ENNReal.le_self_add _ _
  · refine (ENNReal.mul_one _).symm.trans ?_
    exact (massOne_holds D _).mp holds

/-- `w_n δ_a ↑ δ_a` with `w_n < 1`: mass one is reached only at the limit. -/
theorem massOne_not_reached (point : D.space.Carrier) :
    ∃ (chain : Nat → (powerdomain D).space.Carrier)
      (increasing : (powerdomain D).order.Chain chain),
      (massOne D).holds ((powerdomain D).order.sup chain increasing) ∧
        ∀ index, ¬ (massOne D).holds (chain index) := by
  let lower : Nat → ENNReal := ENNReal.strictUnit
  have monotone : ∀ first second, first ≤ second → ENNReal.le (lower first) (lower second) :=
    fun _ _ included => ENNReal.strictUnit_monotone included
  have limit : ENNReal.iSup lower = ENNReal.one := ENNReal.iSup_strictUnit
  let chain : Nat → (powerdomain D).space.Carrier := fun index => scale D (lower index, pure D point)
  have increasing : (powerdomain D).order.Chain chain := fun first second included =>
    (le_iff _ _).mpr (fun (test : Hom D weight) =>
      ENNReal.mul_le_mul_right (monotone first second included) (test point))
  have stage : ∀ index, mass D (chain index) = lower index := fun index =>
    ENNReal.mul_one (lower index)
  refine ⟨chain, increasing, (massOne_holds D _).mpr ?_, fun index holds =>
    (ENNReal.strictUnit_lt_one index).2 ?_⟩
  · refine ((mass D).property.preserves chain increasing).trans ?_
    show ENNReal.iSup (fun index => mass D (chain index)) = ENNReal.one
    rw [funext stage]
    exact limit
  · have reached : ENNReal.strictUnit index = ENNReal.one :=
      (stage index).symm.trans ((massOne_holds D _).mp holds)
    rw [reached]
    exact ENNReal.le_refl _

/-- The exact reject-or-return cast `T D → T (P D)` is not a morphism once `D`
has a point. Over an empty `D`, mass one holds nowhere and the cast is zero. -/
theorem massOne_cast_not_continuous (point : D.space.Carrier) :
    ¬ ∃ cast : Hom (powerdomain D) (powerdomain (probability D)),
      ∀ value, cast value = castValue (powerdomain D) (massOne D) value := by
  intro ⟨cast, agrees⟩
  obtain ⟨lower, upper, below, inside, outside⟩ := massOne_not_upward point
  exact outside ((scottOpen_of_cast (powerdomain D) (massOne D) cast agrees).1 below inside)

/-! ### The collision after `T i` -/

section Collision

private abbrev bool : Predomain.{0, 0} realSource := boolean realSource

private noncomputable def falsePoint : bool.space.Carrier := Sum.inl ()

private noncomputable def truePoint : bool.space.Carrier := Sum.inr ()

/-- The indicator of `true`, a test on the discrete Booleans. -/
private noncomputable def trueTest : Hom bool weight :=
  weightIndicator bool (Sum.elim (fun _ => False) (fun _ => True))
    (CPO.discrete_scottOpen _)
    (by
      change (Space.sum (Space.terminal realSource) (Space.terminal realSource)).toMeasurable.Measurable _
      rw [Space.toMeasurable_sum]
      exact ⟨(Space.terminal realSource).toMeasurable.empty,
        (Space.terminal realSource).toMeasurable.univ⟩)

private theorem trueTest_false : trueTest falsePoint = ENNReal.zero := by
  unfold trueTest
  erw [weightIndicator_apply]
  · simp [falsePoint]
  · change (Space.sum (Space.terminal realSource) (Space.terminal realSource)).toMeasurable.Measurable _
    rw [Space.toMeasurable_sum]
    exact ⟨(Space.terminal realSource).toMeasurable.empty,
      (Space.terminal realSource).toMeasurable.univ⟩

private theorem trueTest_true : trueTest truePoint = ENNReal.one := by
  unfold trueTest
  erw [weightIndicator_apply]
  · simp [truePoint]
  · change (Space.sum (Space.terminal realSource) (Space.terminal realSource)).toMeasurable.Measurable _
    rw [Space.toMeasurable_sum]
    exact ⟨(Space.terminal realSource).toMeasurable.empty,
      (Space.terminal realSource).toMeasurable.univ⟩

/-- Reading a law of `T Bool` at the `true` indicator. -/
private noncomputable def readTrue : Hom (powerdomain bool) weight :=
  Hom.comp (evaluate (exponential bool weight) weight)
    (pair (embed bool) (Hom.constant (powerdomain bool) (exponential bool weight) trueTest))

private theorem readTrue_apply (point : (powerdomain bool).space.Carrier) :
    readTrue point = functional point trueTest :=
  rfl

open Classical in
/-- The test `t ↦ 1_{t(true) = 0}` on `P Bool`: quasi-Borel through `readTrue`,
continuous because the order of `P Bool` is equality. -/
private noncomputable def trueVanishes : Hom (probability bool) weight :=
  weightIndicator (probability bool) (fun point => readTrue point.val = ENNReal.zero)
    ⟨fun {_ _} below inside => (probability_discrete_le_iff _ _).mp below ▸ inside,
     fun chain increasing inside =>
       ⟨0, ((probability_discrete_le_iff _ _).mp
         ((probability bool).order.below_sup chain increasing 0)).symm ▸ inside⟩⟩
    (fun {random} accepted =>
      (ENNRealMeasurable.of_measurableMap
        (readTrue.val.map_random (random := fun seed => (random seed).val) accepted)).singleton
        ENNReal.zero)

open Classical in
private theorem trueVanishes_apply (point : (probability bool).space.Carrier) :
    trueVanishes point = if readTrue point.val = ENNReal.zero then ENNReal.one else ENNReal.zero := by
  unfold trueVanishes
  erw [weightIndicator_apply]
  exact fun {random} accepted =>
    (ENNRealMeasurable.of_measurableMap
      (readTrue.val.map_random (random := fun seed => (random seed).val) accepted)).singleton
      ENNReal.zero

/-- `Σ δ_{t_n}` and `Σ δ_{t_n} + δ_{t_∞}` on `P Bool`, with `t_n = w_n δ_false +
r_n δ_true` and `t_∞ = δ_false`, are distinct laws with equal pushforwards
along the inclusion `P Bool → T Bool` (Pro's powerdomain report §1.2). -/
theorem massOne_inclusion_collision :
    ∃ first second : (powerdomain (probability (boolean realSource))).space.Carrier,
      first ≠ second ∧
        map (forget (powerdomain (boolean realSource)) (massOne (boolean realSource))) first =
          map (forget (powerdomain (boolean realSource)) (massOne (boolean realSource))) second := by
  let lower : Nat → ENNReal := ENNReal.strictUnit
  let gap : Nat → ENNReal := fun index => ENNReal.sub ENNReal.one (ENNReal.strictUnit index)
  have total : ∀ index, ENNReal.add (lower index) (gap index) = ENNReal.one := fun index =>
    (ENNReal.add_comm _ _).trans (ENNReal.sub_add_cancel (ENNReal.strictUnit_lt_one index).1)
  have positive : ∀ index, gap index ≠ ENNReal.zero := fun index vanishes => by
    have whole := total index
    rw [vanishes, ENNReal.add_zero] at whole
    have reached : ENNReal.strictUnit index = ENNReal.one := whole
    apply (ENNReal.strictUnit_lt_one index).2
    rw [reached]
    exact ENNReal.le_refl _
  have monotone : ∀ first second, first ≤ second → ENNReal.le (lower first) (lower second) :=
    fun _ _ included => ENNReal.strictUnit_monotone included
  have limit : ENNReal.iSup lower = ENNReal.one := ENNReal.iSup_strictUnit
  let ambient : Nat → (powerdomain bool).space.Carrier := fun index =>
    add bool (scale bool (lower index, pure bool falsePoint),
      scale bool (gap index, pure bool truePoint))
  have ambientMass : ∀ index, (massOne bool).holds (ambient index) := fun index =>
    (massOne_holds bool _).mpr ((functional_add _ _ _).trans (by
      show ENNReal.add (ENNReal.mul (lower index) ENNReal.one) (ENNReal.mul (gap index) ENNReal.one) =
        ENNReal.one
      rw [ENNReal.mul_one, ENNReal.mul_one]
      exact total index))
  let points : Nat → (probability bool).space.Carrier := fun index => ⟨ambient index, ambientMass index⟩
  let limitPoint : (probability bool).space.Carrier :=
    ⟨pure bool falsePoint, (massOne_holds bool _).mpr (mass_pure falsePoint)⟩
  let approximants : Nat → (powerdomain bool).space.Carrier := fun index =>
    scale bool (lower index, pure bool falsePoint)
  have increasing : (powerdomain bool).order.Chain approximants := fun first second included =>
    (le_iff _ _).mpr (fun (test : Hom bool weight) =>
      ENNReal.mul_le_mul_right (monotone first second included) (test falsePoint))
  have reach : (powerdomain bool).order.sup approximants increasing = pure bool falsePoint := by
    apply ext
    intro (test : Hom bool weight)
    rw [functional_sup]
    show ENNReal.iSup (fun index => ENNReal.mul (lower index) (test falsePoint)) = test falsePoint
    rw [funext (fun index => ENNReal.mul_comm (lower index) (test falsePoint)),
      ← ENNReal.mul_iSup, limit, ENNReal.mul_one]
  have below : ∀ first second, first ≤ second →
      (powerdomain bool).order.le (approximants first) (ambient second) := fun first second included =>
    (le_iff _ _).mpr (fun (test : Hom bool weight) => by
      rw [functional_add]
      exact ENNReal.le_trans (ENNReal.mul_le_mul_right (monotone first second included) (test falsePoint))
        (ENNReal.le_self_add _ _))
  let inclusion := forget (powerdomain bool) (massOne bool)
  let lawWithout : (powerdomain (probability bool)).space.Carrier :=
    sum (probability bool) (fun index => pure (probability bool) (points index))
  let lawWith : (powerdomain (probability bool)).space.Carrier :=
    sum (probability bool) (fun index => Nat.casesOn
      (motive := fun _ => (powerdomain (probability bool)).space.Carrier) index
      (pure (probability bool) limitPoint) (fun previous => pure (probability bool) (points previous)))
  refine ⟨lawWithout, lawWith, fun equal => ?_, ?_⟩
  · have readings : ∀ index, readTrue (ambient index) = gap index := fun index => by
      rw [readTrue_apply, functional_add, functional_scale, functional_scale, functional_pure,
        functional_pure, trueTest_false, trueTest_true, ENNReal.mul_zero, ENNReal.mul_one,
        ENNReal.zero_add]
    have atPoints : ∀ index, trueVanishes (points index) = ENNReal.zero := fun index =>
      (trueVanishes_apply _).trans (ite_eq_right (fun vanishes => positive index
        ((readings index).symm.trans vanishes)))
    have atLimit : trueVanishes limitPoint = ENNReal.one :=
      (trueVanishes_apply _).trans (ite_eq_left ((readTrue_apply _).trans
        ((functional_pure _ _).trans trueTest_false)))
    have withoutValue : functional lawWithout trueVanishes = ENNReal.zero := by
      show ENNReal.tsum (fun index => trueVanishes (points index)) = ENNReal.zero
      rw [funext atPoints]
      exact ENNReal.tsum_zero
    have withValue : functional lawWith trueVanishes = ENNReal.one := by
      let shifted : Nat → ENNReal := fun index => functional (Nat.casesOn
          (motive := fun _ => (powerdomain (probability bool)).space.Carrier) index
          (pure (probability bool) limitPoint)
          (fun previous => pure (probability bool) (points previous))) trueVanishes
      show ENNReal.tsum shifted = ENNReal.one
      refine (ENNReal.partialSum_add_tail shifted 1).symm.trans ?_
      have head : ENNReal.partialSum shifted 1 = ENNReal.one := (ENNReal.zero_add _).trans atLimit
      have tail : (fun index => shifted (1 + index)) = fun _ => ENNReal.zero :=
        funext (fun index => by rw [Nat.add_comm]; exact atPoints index)
      rw [head, tail, ENNReal.tsum_zero, ENNReal.add_zero]
    exact ENNReal.one_ne_zero (withValue.symm.trans ((congrArg (fun point => functional point trueVanishes)
      equal).symm.trans withoutValue))
  · have pushWithout : map inclusion lawWithout = sum (powerdomain bool)
        (fun index => pure (powerdomain bool) (ambient index)) := by
      apply ext
      intro (test : Hom (powerdomain bool) weight)
      exact (functional_map inclusion lawWithout test).trans rfl
    have pushWith : map inclusion lawWith = sum (powerdomain bool) (fun index => Nat.casesOn
        (motive := fun _ => (powerdomain (powerdomain bool)).space.Carrier) index
        (pure (powerdomain bool) ((powerdomain bool).order.sup approximants increasing))
        (fun previous => pure (powerdomain bool) (ambient previous))) := by
      apply ext
      intro (test : Hom (powerdomain bool) weight)
      refine (functional_map inclusion lawWith test).trans ?_
      refine congrArg ENNReal.tsum (funext (fun index => ?_))
      cases index with
      | zero =>
          show test (pure bool falsePoint) = test ((powerdomain bool).order.sup approximants increasing)
          rw [reach]
      | succ _ => rfl
    rw [pushWithout, pushWith]
    exact sum_pure_absorbs ambient approximants increasing below

end Collision

/-! ### Closure contracts and captures -/

/-- A closure contract whose arguments depend on a captured environment: the
fibre at a capture is `Refinement.closureContract`. -/
def captureContract (Γ : Predomain.{0, x} realSource) (A : Predomain.{0, v} realSource)
    (B : Predomain.{0, w} realSource) (arguments : Γ.space.Carrier → A.space.Carrier → Prop)
    (result : A.space.Carrier → B.space.Carrier → Prop)
    (closed : ∀ point, B.order.Admissible (result point))
    (pair : (product Γ (exponential A B)).space.Carrier) : Prop :=
  (Refinement.closureContract (arguments pair.1) result closed).holds pair.2

/-- A joint contract fails to be chain-closed as soon as some closure meets the
contract at every capture of a chain but not at its supremum. -/
theorem captureContract_not_admissible (Γ : Predomain.{0, x} realSource)
    (A : Predomain.{0, v} realSource) (B : Predomain.{0, w} realSource)
    (arguments : Γ.space.Carrier → A.space.Carrier → Prop)
    (result : A.space.Carrier → B.space.Carrier → Prop)
    (closed : ∀ point, B.order.Admissible (result point)) (captures : Nat → Γ.space.Carrier)
    (increasing : Γ.order.Chain captures) (closure : (exponential A B).space.Carrier)
    (stages : ∀ index, captureContract Γ A B arguments result closed (captures index, closure))
    (limit : ¬ captureContract Γ A B arguments result closed (Γ.order.sup captures increasing, closure)) :
    ¬ (product Γ (exponential A B)).order.Admissible
      (captureContract Γ A B arguments result closed) := by
  intro admissible
  let chain : Nat → (product Γ (exponential A B)).space.Carrier := fun index => (captures index, closure)
  have chainIncreasing : (product Γ (exponential A B)).order.Chain chain := fun first second included =>
    ⟨increasing first second included, (exponential A B).order.refl closure⟩
  have joint := admissible chain chainIncreasing stages
  have constant : (exponential A B).order.sup (fun _ => closure) (fun _ _ _ =>
      (exponential A B).order.refl closure) = closure :=
    CPO.sup_const _ closure
  exact limit (constant ▸ joint)

/-- The argument set: empty at finite captures, the unit at `∞`. -/
def capturedAtTop (capture : weight.space.Carrier) (_ : (terminal realSource).space.Carrier) : Prop :=
  capture = ENNReal.top

/-- Pro's types report §1.2: captures `0 ≤ 1 ≤ 2 ≤ … ↑ ∞` in `W`, a copy of
`ω + 1`, argument sets `C_n = ∅` and `C_∞ = {*}`, and a mass-one result. Every
fibre is chain-closed; the constant zero closure meets every finite-capture
contract and fails the limit one. -/
theorem capture_contract_not_jointly_closed (D : Predomain.{0, w} realSource) :
    (∀ capture, (exponential (terminal realSource) (powerdomain D)).order.Admissible
        (fun closure => captureContract weight (terminal realSource) (powerdomain D)
          capturedAtTop (fun _ => (massOne D).holds) (fun _ => (massOne D).closed)
          (capture, closure))) ∧
      ¬ (product weight (exponential (terminal realSource) (powerdomain D))).order.Admissible
        (captureContract weight (terminal realSource) (powerdomain D)
          capturedAtTop (fun _ => (massOne D).holds) (fun _ => (massOne D).closed)) := by
  refine ⟨fun capture => (Refinement.closureContract (capturedAtTop capture)
    (fun _ => (massOne D).holds) (fun _ => (massOne D).closed)).closed, ?_⟩
  let captures : Nat → ENNReal := ENNReal.partialSum (fun _ => ENNReal.one)
  have increasing : weight.order.Chain captures := fun _ _ included =>
    ENNReal.partialSum_monotone _ included
  have finite : ∀ index, ENNReal.Finite (captures index) := by
    intro index
    induction index with
    | zero => exact True.intro
    | succ index previous => exact ENNReal.add_finite previous True.intro
  let closure : (exponential (terminal realSource) (powerdomain D)).space.Carrier :=
    Hom.constant (terminal realSource) (powerdomain D) (zero D)
  refine captureContract_not_admissible weight (terminal realSource) (powerdomain D) capturedAtTop
    (fun _ => (massOne D).holds) (fun _ => (massOne D).closed) captures increasing closure
    (fun index => (Refinement.closureContract_holds _ _ _ _).mpr
      (fun _ atTop => ((ENNReal.finite_iff_ne_top.mp (finite index)) atTop).elim)) ?_
  intro holds
  have reached : capturedAtTop (weight.order.sup captures increasing) () :=
    ENNReal.tsum_const_of_ne_zero ENNReal.one_ne_zero
  exact ENNReal.one_ne_zero (((massOne_holds D _).mp
    ((Refinement.closureContract_holds _ _ _ _).mp holds () reached)).symm.trans mass_zero)

end

end Probability.QuasiBorel.Domain.Powerdomain
