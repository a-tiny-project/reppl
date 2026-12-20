module

public import Probability.Measure.Kernel.Pi.Residual
import Probability.Measure.Kernel.Pi.Collapse
import Probability.Measure.Integral.Density.Change
import Probability.Measure.Integral.Lebesgue.Algebra

set_option autoImplicit false

namespace Probability.Measure.Kernel.Residual

public section

open Probability.Real

universe u v w x

variable {α : Type u} {κ : Type v} {β : Type w} {ι : Type x}
  {source : Space α} {keySpace : Space κ} {target : Space β}
  {body : Kernel (RecSource keySpace source target) target}

theorem residual_layer_answered (order : WellOrder ι) (rank : κ → ι)
    (keyed : Keyed keySpace) (selection : Randomizer body) (input : α)
    (clamp : Masked κ β) (bound : ι) (keys : List κ)
    (distinct : keys.Nodup) (level : ∀ key ∈ keys, rank key = bound)
    (free : ∀ key ∈ keys, clamp key = Sum.inl ())
    (answer : κ → Measure target)
    (answers : ∀ key ∈ keys, ∀ table, Agrees clamp table →
      body (key, lowerTable order rank (rank key) table, input) = answer key)
    (functions : κ → β → ENNReal)
    (measurable : ∀ key ∈ keys, ENNRealMeasurable target (functions key)) :
    lintegral (residual order rank keyed selection (input, clamp))
        (fun table => Pi.massProduct keys fun key => functions key (table key)) =
      Pi.massProduct keys fun key => lintegral (answer key) (functions key) := by
  have layered := residual_isLayered order rank keyed selection (input, clamp)
    bound keys distinct level functions measurable (fun _ => ENNReal.one)
    (ENNRealMeasurable.constant _ _)
  have rightMeasurable := (layer_measurable order rank keyed selection (input, clamp)
    bound keys measurable (ENNRealMeasurable.constant _ ENNReal.one)).2
  simp only [ENNReal.one_mul] at layered rightMeasurable
  rw [layered]
  calc
    _ = lintegral (residual order rank keyed selection (input, clamp))
        (fun _ => Pi.massProduct keys fun key => lintegral (answer key) (functions key)) := by
      apply lintegral_residual_congr order rank keyed selection input clamp
        rightMeasurable (ENNRealMeasurable.constant _ _)
      intro table agrees
      apply Pi.massProduct_congr
      intro key member
      rw [clampedBody_free keyed selection key _ input (free key member),
        ← level key member, answers key member table agrees]
    _ = _ := by
      rw [lintegral_const, (residual_probability order rank keyed selection (input, clamp)).univ_eq_one,
        ENNReal.mul_one]

theorem residual_layer_weighted (order : WellOrder ι) (rank : κ → ι)
    (keyed : Keyed keySpace) (selection : Randomizer body) (input : α)
    (clamp : Masked κ β) (bound : ι) (keys : List κ)
    (distinct : keys.Nodup) (level : ∀ key ∈ keys, rank key = bound)
    (free : ∀ key ∈ keys, clamp key = Sum.inl ())
    (answer : κ → Measure target)
    (answers : ∀ key ∈ keys, ∀ table, Agrees clamp table →
      body (key, lowerTable order rank (rank key) table, input) = answer key)
    (weights functions : κ → β → ENNReal)
    (weightsMeasurable : ∀ key ∈ keys, ENNRealMeasurable target (weights key))
    (functionsMeasurable : ∀ key ∈ keys, ENNRealMeasurable target (functions key)) :
    lintegral ((residual order rank keyed selection (input, clamp)).withDensity
        (fun table => Pi.massProduct keys fun key => weights key (table key)))
        (fun table => Pi.massProduct keys fun key => functions key (table key)) =
      Pi.massProduct keys fun key =>
        lintegral ((answer key).withDensity (weights key)) (functions key) := by
  have weightsProduct := Pi.massProduct_measurable keys fun key member =>
    (weightsMeasurable key member).comp (Space.coordinate_measurable (fun _ : κ => target) key)
  have functionsProduct := Pi.massProduct_measurable keys fun key member =>
    (functionsMeasurable key member).comp (Space.coordinate_measurable (fun _ : κ => target) key)
  rw [Measure.lintegral_withDensity _ weightsProduct functionsProduct]
  calc
    _ = lintegral (residual order rank keyed selection (input, clamp))
        (fun table => Pi.massProduct keys fun key =>
          ENNReal.mul (weights key (table key)) (functions key (table key))) :=
      lintegral_congr _ fun table => (Pi.massProduct_mul keys
        (fun key => weights key (table key)) (fun key => functions key (table key))).symm
    _ = Pi.massProduct keys fun key => lintegral (answer key)
        (fun value => ENNReal.mul (weights key value) (functions key value)) :=
      residual_layer_answered order rank keyed selection input clamp bound keys distinct level free
        answer answers _ fun key member =>
          ENNRealMeasurable.mul (weightsMeasurable key member) (functionsMeasurable key member)
    _ = _ := Pi.massProduct_congr fun key member =>
      (Measure.lintegral_withDensity _ (weightsMeasurable key member) (functionsMeasurable key member)).symm

end

end Probability.Measure.Kernel.Residual
