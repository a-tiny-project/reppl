import RePPL.Ag.Continuous.Plan
import RePPL.Ch.Spelling
import Problib.Measure.Integral.Density.Zero
import Trust.Claim

/-! Density certificates carried across programs, parameters and references.

A density request asks a `Kernel.RadonNikodymDerivative` of the source's kernel,
read through the request's encoding, against a reference. The certificates here
move such a derivative without changing its density, or build one from two
others.

* `derivativePrecomp` pulls a derivative back along a measurable
  reparametrization. A library law stated over a family's own parameters then
  serves any request that reaches them through a measurable map.
* `derivativeQuotient` divides two derivatives against one base. It asks that
  the reference's density be finite and nonzero everywhere, which is the base's
  absolute continuity with respect to the reference, stated pointwise. Where the
  reference's density vanishes, the base has mass the reference lacks, and no
  density against the reference need exist. It also asks that the kernel's
  density be finite, so the quotient of real readings is the quotient of the
  densities. The density divides the two real readings and converts once, as
  Church code does, because Church has no nonnegative division.
* `derivativeSupportedQuotient` is the quotient rule with the positivity
  premise weakened to where it is used: the reference's density need only be
  nonzero wherever the kernel puts mass, which is the kernel's absolute
  continuity with respect to the reference. Where the reference's density
  vanishes the quotient reads zero, and the kernel has no mass there to lose.
  `derivativeQuotient` is its special case (`derivativeQuotient_density_eq`).
* `derivativeOfRewrite` carries a derivative across a rewrite whose domain holds
  every encoded point, as `DeliverableAt.ofRewrite` carries a delivery.
* `Positive` states that a value is positive at every parameter. A certificate
  for a family with a positivity condition, such as a Normal law's variance,
  asks it of the parameters a call reaches, and `derive` closes it from the
  request's own conditions.
* `derivativeRetyped` and `referenceRetyped` read an interpretation at an equal
  program. A registered certificate keyed by a function states its kernel at a
  call of that function, and `derive` reaches that form by unfolding and
  composing calls, which changes the program but not the kernel.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Ch Ch.Semantics

variable {α : Type} {source : Space α}

/-- A real value positive at every parameter. -/
def Positive (value : α → Carrier) : Prop :=
  ∀ parameter, lt zero (value parameter)

/-- A derivative pulled back along a measurable reparametrization: the density
at a parameter is the density at its image. -/
@[trust_claim] noncomputable def derivativePrecomp {γ β : Type} {parameter : Space γ} {target : Space β}
    {kernel reference : Kernel source target}
    (derivative : Kernel.RadonNikodymDerivative kernel reference) (function : γ → α)
    (measurable : MeasurableMap parameter source function) :
    Kernel.RadonNikodymDerivative (kernel.precomp function measurable)
      (reference.precomp function measurable) where
  density input := derivative.density (function input)
  density_measurable := ENNRealMeasurable.comp
    (map := fun pair : α × β => derivative.density pair.1 pair.2)
    (before := fun pair : γ × β => (function pair.1, pair.2))
    derivative.density_measurable
    (Space.pair_measurable (MeasurableMap.comp measurable (Space.first_measurable parameter target))
      (Space.second_measurable parameter target))
  reconstruct input := derivative.reconstruct (function input)

/-- A finite nonzero value times a quotient by it is the numerator. -/
private theorem mul_quotient {numerator denominator : NNReal}
    (nonzero : denominator ≠ NNReal.zero) :
    ENNReal.mul (.finite denominator) (ENNReal.ofReal (div numerator.toReal denominator.toReal)) =
      .finite numerator := by
  have quotient : NNReal.ofReal (div numerator.toReal denominator.toReal) =
      NNReal.div numerator denominator := by
    apply NNReal.ext
    rw [NNReal.toReal_div]
    exact NNReal.toReal_ofReal (div_nonnegative numerator.property denominator.property)
  change ENNReal.mul (.finite denominator)
    (.finite (NNReal.ofReal (div numerator.toReal denominator.toReal))) = _
  rw [ENNReal.finite_mul_finite, quotient, NNReal.mul_div_cancel numerator nonzero]

/-- The quotient of two jointly measurable densities' real readings, converted
once, is jointly measurable. -/
private theorem quotient_measurable {β : Type} {target : Space β}
    {numerator denominator : α → β → ENNReal}
    (numeratorMeasurable : ENNRealMeasurable (Space.product source target)
      (fun pair => numerator pair.1 pair.2))
    (denominatorMeasurable : ENNRealMeasurable (Space.product source target)
      (fun pair => denominator pair.1 pair.2)) :
    ENNRealMeasurable (Space.product source target) (fun pair =>
      ENNReal.ofReal (div (numerator pair.1 pair.2).toReal (denominator pair.1 pair.2).toReal)) :=
  ofReal_measurable.comp (measurable_div
    (MeasurableMap.comp toReal_measurable (ENNRealMeasurable.measurableMap numeratorMeasurable))
    (MeasurableMap.comp toReal_measurable (ENNRealMeasurable.measurableMap denominatorMeasurable)))

/-- The quotient rule. Against a common base, the kernel's density divided by
the reference's is the kernel's density against the reference. `positive` is
the base's absolute continuity with respect to the reference, stated pointwise;
`referenceFinite` and `finite` make the real readings the densities. -/
@[trust_claim] noncomputable def derivativeQuotient {β : Type} {target : Space β}
    {kernel reference base : Kernel source target}
    (derivative : Kernel.RadonNikodymDerivative kernel base)
    (referenceDerivative : Kernel.RadonNikodymDerivative reference base)
    (finite : ∀ input output, ENNReal.Finite (derivative.density input output))
    (referenceFinite : ∀ input output, ENNReal.Finite (referenceDerivative.density input output))
    (positive : ∀ input output, referenceDerivative.density input output ≠ ENNReal.zero) :
    Kernel.RadonNikodymDerivative kernel reference where
  density input output := ENNReal.ofReal (div (derivative.density input output).toReal
    (referenceDerivative.density input output).toReal)
  density_measurable := quotient_measurable derivative.density_measurable
    referenceDerivative.density_measurable
  reconstruct input := by
    change kernel input = (reference input).withDensity _
    have quotient : ENNRealMeasurable target (fun output =>
        ENNReal.ofReal (div (derivative.density input output).toReal
          (referenceDerivative.density input output).toReal)) :=
      Kernel.jointly_measurable_slice (density := fun input output =>
          ENNReal.ofReal (div (derivative.density input output).toReal
            (referenceDerivative.density input output).toReal))
        (quotient_measurable derivative.density_measurable
          referenceDerivative.density_measurable) input
    rw [derivative.reconstruct input, referenceDerivative.reconstruct input,
      Measure.withDensity_withDensity _
        (Kernel.jointly_measurable_slice referenceDerivative.density_measurable input) quotient]
    apply congrArg
    funext output
    obtain ⟨numerator, numeratorEqual⟩ := ENNReal.exists_finite_of_finite (finite input output)
    obtain ⟨denominator, denominatorEqual⟩ :=
      ENNReal.exists_finite_of_finite (referenceFinite input output)
    have nonzero : denominator ≠ NNReal.zero := fun zero => positive input output (by
      rw [denominatorEqual, zero]
      rfl)
    rw [numeratorEqual, denominatorEqual]
    exact (mul_quotient nonzero).symm

/-- The supported quotient rule. Against a common base, the kernel's density
divided by the reference's is the kernel's density against the reference,
provided the reference's density is nonzero almost everywhere under the kernel.
The quotient reads `t / 0` as zero, so where the reference's density vanishes
the reconstruction loses only mass the kernel does not have. `finite` and
`referenceFinite` make the real readings the densities, as in
`derivativeQuotient`. -/
@[trust_claim] noncomputable def derivativeSupportedQuotient {β : Type} {target : Space β}
    {kernel reference base : Kernel source target}
    (derivative : Kernel.RadonNikodymDerivative kernel base)
    (referenceDerivative : Kernel.RadonNikodymDerivative reference base)
    (finite : ∀ input output, ENNReal.Finite (derivative.density input output))
    (referenceFinite : ∀ input output, ENNReal.Finite (referenceDerivative.density input output))
    (covers : ∀ input, (kernel input).AE fun output =>
      referenceDerivative.density input output ≠ ENNReal.zero) :
    Kernel.RadonNikodymDerivative kernel reference where
  density input output := ENNReal.ofReal (div (derivative.density input output).toReal
    (referenceDerivative.density input output).toReal)
  density_measurable := quotient_measurable derivative.density_measurable
    referenceDerivative.density_measurable
  reconstruct input := by
    change kernel input = (reference input).withDensity _
    have quotient : ENNRealMeasurable target (fun output =>
        ENNReal.ofReal (div (derivative.density input output).toReal
          (referenceDerivative.density input output).toReal)) :=
      Kernel.jointly_measurable_slice (density := fun input output =>
          ENNReal.ofReal (div (derivative.density input output).toReal
            (referenceDerivative.density input output).toReal))
        (quotient_measurable derivative.density_measurable
          referenceDerivative.density_measurable) input
    have numeratorSlice := Kernel.jointly_measurable_slice derivative.density_measurable input
    have denominatorSlice :=
      Kernel.jointly_measurable_slice referenceDerivative.density_measurable input
    have vanishing : target.Measurable (fun output =>
        referenceDerivative.density input output = ENNReal.zero) :=
      denominatorSlice.eq_set (ENNRealMeasurable.constant target ENNReal.zero)
    have kernelNull : (kernel input) (fun output =>
        referenceDerivative.density input output = ENNReal.zero) = ENNReal.zero :=
      Measure.NullSet.mono (covers input) fun _ zero nonzero => nonzero zero
    rw [derivative.reconstruct input] at kernelNull
    have baseNull := (Measure.withDensity_apply_eq_zero_iff numeratorSlice vanishing).mp kernelNull
    rw [derivative.reconstruct input, referenceDerivative.reconstruct input,
      Measure.withDensity_withDensity _ denominatorSlice quotient]
    apply Measure.withDensity_congr_ae
    apply Measure.NullSet.mono baseNull
    intro output disagree
    obtain ⟨numerator, numeratorEqual⟩ := ENNReal.exists_finite_of_finite (finite input output)
    obtain ⟨denominator, denominatorEqual⟩ :=
      ENNReal.exists_finite_of_finite (referenceFinite input output)
    classical
    by_cases zero : referenceDerivative.density input output = ENNReal.zero
    · refine ⟨zero, fun numeratorZero => ?_⟩
      apply disagree
      show derivative.density input output = ENNReal.mul (referenceDerivative.density input output)
        (ENNReal.ofReal (div (derivative.density input output).toReal
          (referenceDerivative.density input output).toReal))
      rw [zero, numeratorZero, ENNReal.zero_mul]
    · have nonzero : denominator ≠ NNReal.zero := fun equal => zero (by
        rw [denominatorEqual, equal]
        rfl)
      exfalso
      apply disagree
      show derivative.density input output = ENNReal.mul (referenceDerivative.density input output)
        (ENNReal.ofReal (div (derivative.density input output).toReal
          (referenceDerivative.density input output).toReal))
      rw [numeratorEqual, denominatorEqual]
      exact (mul_quotient nonzero).symm

/-- The pointwise quotient rule is the supported one at a reference density
nonzero everywhere: both deliver the same density. -/
@[trust_claim] theorem derivativeQuotient_density_eq {β : Type} {target : Space β}
    {kernel reference base : Kernel source target}
    (derivative : Kernel.RadonNikodymDerivative kernel base)
    (referenceDerivative : Kernel.RadonNikodymDerivative reference base)
    (finite : ∀ input output, ENNReal.Finite (derivative.density input output))
    (referenceFinite : ∀ input output, ENNReal.Finite (referenceDerivative.density input output))
    (positive : ∀ input output, referenceDerivative.density input output ≠ ENNReal.zero) :
    (derivativeQuotient derivative referenceDerivative finite referenceFinite positive).density =
      (derivativeSupportedQuotient derivative referenceDerivative finite referenceFinite
        fun input => Measure.ae_of_forall (positive input)).density :=
  rfl

/-- A derivative at the right side of a rewrite is one at its left side, where
the rewrite's domain holds every point the request encodes. The density is
kept. -/
@[macro_inline, trust_claim] def derivativeOfRewrite {context : Ctx} {ty : Ty} {sourceGrade targetGrade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    {code : Code context sourceGrade ty} {code' : Code context targetGrade ty}
    {domain : Env base context → Prop} {reference : Kernel source result.space}
    (sourceInterpretation : Interpretation environment result code)
    (targetInterpretation : Interpretation environment result code')
    (same : ∀ input, domain input → ⟦sourceInterpretation⟧ input = ⟦targetInterpretation⟧ input)
    (within : ∀ parameter, domain (encode parameter))
    (derivative : Kernel.RadonNikodymDerivative (⟦targetInterpretation⟧.precomp encode @measurable)
      reference) :
    Kernel.RadonNikodymDerivative (⟦sourceInterpretation⟧.precomp encode @measurable) reference :=
  transportDerivative derivative (Kernel.ext fun parameter =>
    (same (encode parameter) (within parameter)).symm)

/-- An interpretation read at an equal program. -/
def retyped {context : Ctx} {ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {code code' : Code context grade ty} (same : code = code')
    (interpretation : Interpretation environment result code) :
    Interpretation environment result code' :=
  same ▸ interpretation

@[trust_claim] theorem retyped_kernel {context : Ctx} {ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {code code' : Code context grade ty} (same : code = code')
    (interpretation : Interpretation environment result code) :
    ⟦retyped same interpretation⟧ = ⟦interpretation⟧ := by
  subst same
  rfl

/-- A derivative of the kernel read at an equal program is one of the kernel
itself, with the same density. -/
@[macro_inline, trust_claim] def derivativeRetyped {context : Ctx} {ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {code code' : Code context grade ty}
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    {reference : Kernel source result.space} (same : code = code')
    (interpretation : Interpretation environment result code)
    (derivative : Kernel.RadonNikodymDerivative
      (⟦retyped same interpretation⟧.precomp encode @measurable) reference) :
    Kernel.RadonNikodymDerivative (⟦interpretation⟧.precomp encode @measurable) reference :=
  transportDerivative derivative (by rw [retyped_kernel])

/-- A derivative against the reference read at an equal program is one against
the reference itself, with the same density. -/
@[macro_inline, trust_claim] def referenceRetyped {context : Ctx} {ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {code code' : Code context grade ty}
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    {kernel : Kernel source result.space} (same : code = code')
    (interpretation : Interpretation environment result code)
    (derivative : Kernel.RadonNikodymDerivative kernel
      (⟦retyped same interpretation⟧.precomp encode @measurable)) :
    Kernel.RadonNikodymDerivative kernel (⟦interpretation⟧.precomp encode @measurable) :=
  transportReference derivative (by rw [retyped_kernel])

/-- A constant kernel read at a measurable map of a new source is the constant
kernel there. Certificates state Lebesgue measure as `Kernel.const source
volume`, and a template reads its reference at the request's encoding, so a
match at `Kernel.precomp` takes this spelling. -/
@[spelling] theorem const_precomp {other : Type} {origin : Space other}
    {target : Type} {targetSpace : Space target} (measure : Measure targetSpace)
    (function : other → α) (measurable : MeasurableMap origin source function) :
    (Kernel.const source measure).precomp function measurable = Kernel.const origin measure :=
  rfl

end RePPL.Ag.Continuous
