module

public import Probability.QuasiBorel.Probability.Recursive
public import Probability.Measure.Kernel.Pi.Residual
import Probability.Measure.Equivalence.Preserving
import Probability.Measure.Integral.Lebesgue.Transport

@[expose] public section

set_option autoImplicit false

/-!
# The residual of a recursive table as a quasi-Borel morphism

`recursiveResidual` reads a recursive body's residual law (`Kernel.Residual.residual`)
at an outer value and a clamp, the partial table already drawn. At the empty
clamp it is the recursive table (`recursiveResidual_free`), and at any clamp
it is the recursive table of a body that returns the clamp's shown values and
otherwise draws as the body does (`recursiveResidual_eq_table`).
-/

namespace Probability.QuasiBorel.Probability

open Probability.Measure hiding Space
open Probability.Measure.Real (borel)

variable {κ β ι : Type} {keySpace : Probability.Measure.Space κ}
  {target : Probability.Measure.Space β} {domain : Space (Source.ofMeasurable borel)}

/-- The keys of a recursive table, counted and with measurable points. -/
def recursiveKeyed (code : κ → Nat) (injective : Function.Injective code)
    (singleton : ∀ key, keySpace.Measurable (Set.singleton key)) : Kernel.Residual.Keyed keySpace :=
  ⟨code, injective, singleton⟩

/-- The randomizer of a parameterized recursive body. -/
noncomputable def recursiveSelection {γ : Type} {parameter : Probability.Measure.Space γ}
    (code : κ → Nat) (injective : Function.Injective code)
    (keys : Probability.Measure.StandardBorel keySpace)
    (values : Probability.Measure.StandardBorel target)
    (parameters : Probability.Measure.StandardBorel parameter)
    (input : Hom (Space.ofMeasurable borel parameter) domain)
    (body : Hom (RecursiveDomain keySpace target domain)
      (object (Space.ofMeasurable borel target))) :
    Kernel.Randomizer (recursiveBodyKernel code injective keys values parameters input body) :=
  Kernel.Randomizer.ofStandardBorel (recursiveBodyKernel code injective keys values parameters
    input body) values fun point =>
      (StandardBorel.toGiry values (body (point.1, point.2.1, input point.2.2))).property

/-- The residual kernel along a measurable parameterization. -/
noncomputable def recursiveResidualKernel {γ : Type} {parameter : Probability.Measure.Space γ}
    (order : Kernel.WellOrder ι) (rank : κ → ι)
    (code : κ → Nat) (injective : Function.Injective code)
    (singleton : ∀ key, keySpace.Measurable (Set.singleton key))
    (keys : Probability.Measure.StandardBorel keySpace)
    (values : Probability.Measure.StandardBorel target)
    (parameters : Probability.Measure.StandardBorel parameter)
    (input : Hom (Space.ofMeasurable borel parameter) domain)
    (body : Hom (RecursiveDomain keySpace target domain)
      (object (Space.ofMeasurable borel target))) :
    Kernel (Kernel.Residual.ClampSource parameter κ target)
      (Probability.Measure.Space.pi fun _ : κ => target) :=
  Kernel.Residual.residual order rank (recursiveKeyed code injective singleton)
    (recursiveSelection code injective keys values parameters input body)

/-- Parameterizations with equal body laws at their selected points have equal residuals. -/
theorem recursiveResidualKernel_congr_at {γ δ : Type}
    {first : Probability.Measure.Space γ} {second : Probability.Measure.Space δ}
    {other : Space (Source.ofMeasurable borel)}
    (order : Kernel.WellOrder ι) (rank : κ → ι)
    (code : κ → Nat) (injective : Function.Injective code)
    (singleton : ∀ key, keySpace.Measurable (Set.singleton key))
    (keys : Probability.Measure.StandardBorel keySpace)
    (values : Probability.Measure.StandardBorel target)
    (firstPresentation : Probability.Measure.StandardBorel first)
    (secondPresentation : Probability.Measure.StandardBorel second)
    (firstInput : Hom (Space.ofMeasurable borel first) domain)
    (secondInput : Hom (Space.ofMeasurable borel second) other)
    (left : Hom (RecursiveDomain keySpace target domain)
      (object (Space.ofMeasurable borel target)))
    (right : Hom (RecursiveDomain keySpace target other)
      (object (Space.ofMeasurable borel target)))
    {firstPoint : γ} {secondPoint : δ} (clamp : Kernel.Masked κ β)
    (equal : ∀ key lower, left (key, lower, firstInput firstPoint) =
      right (key, lower, secondInput secondPoint)) :
    recursiveResidualKernel order rank code injective singleton keys values firstPresentation
        firstInput left (firstPoint, clamp) =
      recursiveResidualKernel order rank code injective singleton keys values secondPresentation
        secondInput right (secondPoint, clamp) :=
  Kernel.Residual.residual_apply_congr order rank _ _ _ clamp fun key lower =>
    congrArg (fun law => (StandardBorel.toGiry values law).val) (equal key lower)

/-- The residual of a recursive table at an outer value and a clamp, as a
quasi-Borel probability morphism. -/
noncomputable def recursiveResidual
    (order : Kernel.WellOrder ι) (rank : κ → ι)
    (code : κ → Nat) (injective : Function.Injective code)
    (singleton : ∀ key, keySpace.Measurable (Set.singleton key))
    (keys : Probability.Measure.StandardBorel keySpace)
    (values : Probability.Measure.StandardBorel target)
    (body : Hom (RecursiveDomain keySpace target domain)
      (object (Space.ofMeasurable borel target))) :
    Hom (Space.product domain (Space.ofMeasurable borel (Kernel.maskedSpace κ target)))
      (object (Space.ofMeasurable borel (Probability.Measure.Space.pi fun _ : κ => target))) where
  toFun := fun point => StandardBorel.ofGiry
    (Probability.Measure.StandardBorel.piOfNatInjection code injective fun _ => values)
    ⟨recursiveResidualKernel order rank code injective singleton keys values
      Probability.Measure.StandardBorel.unit (Hom.constant _ domain point.1) body ((), point.2),
      Kernel.Residual.residual_probability order rank _ _ _⟩
  map_random := by
    intro random accepted
    let curve : Hom (Space.ofMeasurable borel borel) domain :=
      ⟨fun seed => (random seed).1, fun reparam => domain.reparam reparam accepted.1⟩
    let along := recursiveResidualKernel order rank code injective singleton keys values
      Probability.Measure.StandardBorel.real curve body
    have clampMeasurable : MeasurableMap borel (Kernel.Residual.ClampSource borel κ target)
        (fun seed => (seed, (random seed).2)) :=
      Probability.Measure.Space.pair_measurable (MeasurableMap.identity borel) accepted.2
    let pulled := Kernel.Residual.pullback along (fun seed => (seed, (random seed).2)) clampMeasurable
    have probability : ∀ seed, (pulled seed).IsProbability := fun seed =>
      Kernel.Residual.residual_probability order rank _ _ _
    have imported := (StandardBorel.ofGiryHom
      (Probability.Measure.StandardBorel.piOfNatInjection code injective fun _ => values)).map_random
      (Giry.ofKernel_measurable pulled probability)
    have equal : (fun seed => StandardBorel.ofGiry
        (Probability.Measure.StandardBorel.piOfNatInjection code injective fun _ => values)
        ⟨recursiveResidualKernel order rank code injective singleton keys values
          Probability.Measure.StandardBorel.unit (Hom.constant _ domain (random seed).1) body
          ((), (random seed).2),
          Kernel.Residual.residual_probability order rank _ _ _⟩) =
        fun seed => StandardBorel.ofGiry
          (Probability.Measure.StandardBorel.piOfNatInjection code injective fun _ => values)
          (Giry.ofKernel pulled probability seed) := by
      funext seed
      apply congrArg
      apply Subtype.ext
      exact recursiveResidualKernel_congr_at order rank code injective singleton keys values _ _ _ _ _ _
        _ fun _ _ => rfl
    exact equal ▸ imported

/-- Reading the residual morphism back as a Giry law gives its point kernel. -/
theorem toGiry_recursiveResidual
    (order : Kernel.WellOrder ι) (rank : κ → ι)
    (code : κ → Nat) (injective : Function.Injective code)
    (singleton : ∀ key, keySpace.Measurable (Set.singleton key))
    (keys : Probability.Measure.StandardBorel keySpace)
    (values : Probability.Measure.StandardBorel target)
    (body : Hom (RecursiveDomain keySpace target domain)
      (object (Space.ofMeasurable borel target))) (point : domain.Carrier)
    (clamp : Kernel.Masked κ β) :
    (StandardBorel.toGiry
      (Probability.Measure.StandardBorel.piOfNatInjection code injective fun _ => values)
      (recursiveResidual order rank code injective singleton keys values body (point, clamp))).val =
    recursiveResidualKernel order rank code injective singleton keys values
      Probability.Measure.StandardBorel.unit (Hom.constant _ domain point) body ((), clamp) := by
  change (StandardBorel.toGiry _ (StandardBorel.ofGiry _ _)).val = _
  rw [StandardBorel.toGiry_ofGiry]

/-- At the empty clamp the residual is the recursive table. -/
theorem recursiveResidual_free
    (order : Kernel.WellOrder ι) (rank : κ → ι)
    (code : κ → Nat) (injective : Function.Injective code)
    (singleton : ∀ key, keySpace.Measurable (Set.singleton key))
    (keys : Probability.Measure.StandardBorel keySpace)
    (values : Probability.Measure.StandardBorel target)
    (body : Hom (RecursiveDomain keySpace target domain)
      (object (Space.ofMeasurable borel target))) (point : domain.Carrier) :
    recursiveResidual order rank code injective singleton keys values body (point, fun _ => Sum.inl ()) =
      recursiveTable order rank code injective keys values body point := by
  apply recursiveTable_unique
  rw [toGiry_recursiveResidual]
  have free := Kernel.Residual.residual_free order rank (recursiveKeyed code injective singleton)
    (recursiveSelection code injective keys values Probability.Measure.StandardBorel.unit
      (Hom.constant _ domain point) body) ()
    (recursiveKernel_probability order rank code injective keys values
      Probability.Measure.StandardBorel.unit (Hom.constant _ domain point) body ())
    (recursiveKernel_isLayered order rank code injective keys values
      Probability.Measure.StandardBorel.unit (Hom.constant _ domain point) body ())
  change Kernel.IsLayered order rank _ ()
    (Kernel.Residual.residual order rank _ _ ((), fun _ => Sum.inl ()))
  rw [free]
  exact recursiveKernel_isLayered order rank code injective keys values _ _ body ()

theorem toGiry_pure (values : Probability.Measure.StandardBorel target) (value : β) :
    StandardBorel.toGiry values (pure (Space.ofMeasurable borel target) value) =
      Giry.pure target value := by
  rw [← StandardBorel.ofGiry_pure values, StandardBorel.toGiry_ofGiry]

/-- A residual is a recursive table: that of any body returning the clamp's
shown values and drawing its hidden keys as the body does. -/
theorem recursiveResidual_eq_table {other : Space (Source.ofMeasurable borel)}
    (order : Kernel.WellOrder ι) (rank : κ → ι)
    (code : κ → Nat) (injective : Function.Injective code)
    (singleton : ∀ key, keySpace.Measurable (Set.singleton key))
    (keys : Probability.Measure.StandardBorel keySpace)
    (values : Probability.Measure.StandardBorel target)
    (body : Hom (RecursiveDomain keySpace target domain)
      (object (Space.ofMeasurable borel target)))
    (clamped : Hom (RecursiveDomain keySpace target other)
      (object (Space.ofMeasurable borel target)))
    (point : domain.Carrier) (otherPoint : other.Carrier) (clamp : Kernel.Masked κ β)
    (free : ∀ key lower, clamp key = Sum.inl () →
      clamped (key, lower, otherPoint) = body (key, lower, point))
    (fixed : ∀ key lower value, clamp key = Sum.inr value →
      clamped (key, lower, otherPoint) = pure (Space.ofMeasurable borel target) value) :
    recursiveResidual order rank code injective singleton keys values body (point, clamp) =
      recursiveTable order rank code injective keys values clamped otherPoint := by
  apply recursiveTable_unique
  rw [toGiry_recursiveResidual]
  refine (Kernel.Residual.residual_isLayered order rank (recursiveKeyed code injective singleton)
    (recursiveSelection code injective keys values Probability.Measure.StandardBorel.unit
      (Hom.constant _ domain point) body) ((), clamp)).congr_at fun key lower => ?_
  cases shown : clamp key with
  | inl _ =>
      rw [Kernel.Residual.clampedBody_free _ _ key lower () shown]
      exact congrArg (fun law => (StandardBorel.toGiry values law).val) (free key lower shown).symm
  | inr value =>
      refine Measure.ext_of_lintegral fun test measurable => ?_
      rw [Kernel.Residual.lintegral_clampedBody_fixed _ _ key lower () shown measurable]
      show _ = lintegral (StandardBorel.toGiry values (clamped (key, lower, otherPoint))).val test
      rw [fixed key lower value shown, toGiry_pure]
      exact (lintegral_dirac target value measurable).symm

end Probability.QuasiBorel.Probability
