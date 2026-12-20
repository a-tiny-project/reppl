module

public import Probability.QuasiBorel.Measurable.Basic
public import Probability.QuasiBorel.Measurable.Tags
public import Probability.QuasiBorel.Pi
public import Probability.QuasiBorel.SFinite.Generator
public import Probability.Real.Coding
public import Probability.Measure.Real.Vitali

set_option autoImplicit false

namespace Probability.QuasiBorel

open Probability.Measure

universe u v w x

public section

variable {Ω : Type u} {α : Type v} {β : Type w}

/-- Quasi-Borel morphism from indiscrete to discrete Boolean space over the
discrete singleton random source. -/
@[expose] def Necessity.singletonSourceHom : Hom
    (Space.ofMeasurable (Probability.Measure.Space.discrete Unit)
      (Probability.Measure.Space.indiscrete Bool))
    (Space.ofMeasurable (Probability.Measure.Space.discrete Unit)
      (Probability.Measure.Space.discrete Bool)) where
  toFun := fun value => value
  map_random := by
    intro random accepted
    exact MeasurableMap.from_discrete _ _

/-- The underlying identity function of `singletonSourceHom` is not measurable,
refuting unrestricted measurable-map recovery. -/
theorem Necessity.singletonSourceHom_not_measurable :
    ¬MeasurableMap (Probability.Measure.Space.indiscrete Bool)
      (Probability.Measure.Space.discrete Bool) Necessity.singletonSourceHom.toFun := by
  intro measurable
  have accepted := measurable (set := fun value => value = true) True.intro
  rcases (Probability.Measure.Space.indiscrete_measurable_iff _).mp accepted with empty | whole
  · have impossible : (true = true) = False := congrArg (fun region => region true) empty
    exact impossible.mp rfl
  · have impossible : (false = true) = True := congrArg (fun region => region false) whole
    exact Bool.noConfusion (impossible.mpr True.intro)

open Probability.QuasiBorel.SFinite (realSource) in
/-- The identity real tag plot is absent from the external coproduct of units:
its tags would be enumerated by `Nat` (`Space.sigma_random_countable_range`),
and the reals are not (`Real.Coding.carrier_uncountable`). So the total space
of a predomain family over the reals is not the external coproduct. -/
theorem Necessity.sigma_real_not_total_family :
    ¬ (Space.sigma (fun _ : Probability.Measure.Real.Carrier => Space.terminal realSource)).Random
      (fun value => ⟨value, ()⟩) := fun accepted => by
  obtain ⟨enumerate, covered⟩ := Space.sigma_random_countable_range _ accepted
  exact Probability.Real.Coding.carrier_uncountable
    ⟨enumerate, fun value => (covered value).imp fun _ equal => equal.symm⟩

/-- Evaluation of the full product of Booleans over `Ω` at a random point of
`Ω` exists exactly when every subset of `Ω` is measurable. Forward, the
constant indicator of a set paired with the identity plot evaluates to the
indicator. Backward, every map into the Boolean tags is then measurable. -/
theorem Necessity.pi_joint_evaluation_iff (space : Probability.Measure.Space Ω) :
    (∃ evaluate : Hom
        (Space.product (Space.pi fun _ : Ω => Space.tags (Source.ofMeasurable space) Bool)
          (Space.ofMeasurable space space))
        (Space.tags (Source.ofMeasurable space) Bool),
      ∀ function point, evaluate.toFun (function, point) = function point) ↔
    ∀ set, space.Measurable set := by
  constructor
  · rintro ⟨evaluate, evaluates⟩ set
    classical
    let indicator : Ω → Bool := fun point => decide (set point)
    have accepted : (Space.product
        (Space.pi fun _ : Ω => Space.tags (Source.ofMeasurable space) Bool)
        (Space.ofMeasurable space space)).Random (fun point => (indicator, point)) :=
      ⟨(Space.pi fun _ : Ω => Space.tags (Source.ofMeasurable space) Bool).constant indicator,
        MeasurableMap.identity space⟩
    have measurable := Space.tags_random_measurable space (evaluate.map_random accepted)
      (set := fun value => value = true) True.intro
    have same : Set.preimage (fun point => evaluate.toFun (indicator, point))
        (fun value => value = true) = set := funext fun point => by
      show (evaluate.toFun (indicator, point) = true) = set point
      exact (congrArg (fun value => value = true) (evaluates indicator point)).trans
        (propext decide_eq_true_iff)
    exact same ▸ measurable
  · intro all
    have injective : Function.Injective (fun value : Bool => if value then 1 else 0) := by
      intro first second same
      cases first <;> cases second <;> first | rfl | exact absurd same (by decide)
    refine ⟨⟨fun pair => pair.1 pair.2, fun _ => ?_⟩, fun _ _ => rfl⟩
    exact (Space.tags_random_iff space _ injective ⟨false⟩ _).mpr fun _ => all _

open Probability.QuasiBorel.SFinite (realSource) in
/-- A non-Borel Boolean section defeats unrestricted evaluation over the reals:
`pi_joint_evaluation_iff` at the indicator of the Vitali set. -/
theorem Necessity.pi_real_no_joint_evaluation :
    ¬ ∃ evaluate : Hom
        (Space.product (Space.pi fun _ : Probability.Measure.Real.Carrier => Space.tags realSource Bool)
          (Space.ofMeasurable Probability.Measure.Real.borel Probability.Measure.Real.borel))
        (Space.tags realSource Bool),
      ∀ function point, evaluate.toFun (function, point) = function point := fun evaluates =>
  Probability.Measure.Real.Vitali.vitali_not_borel
    ((Necessity.pi_joint_evaluation_iff Probability.Measure.Real.borel).mp evaluates _)

end

end Probability.QuasiBorel
