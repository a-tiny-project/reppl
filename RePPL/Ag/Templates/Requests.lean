import RePPL.Ag.Continuous.Tools
import RePPL.Ag.Continuous.Encoding
import RePPL.Ag.Weighted.Finite
import Problib.Inference.Population

/-! Requests that one template concludes in and another takes as a premise.

Each request here has one owner so that producers and consumers meet at one
type:

* `ChurchInvariantAnswer` is what an MCMC template delivers (`mh`) and
  what rejuvenation consumes (`rejuvenate`). Its delivery is a Church
  program over the current value, and the kernel at each parameter is that
  program's section at the encoded parameter (`churchKernelFamily`), the form
  `rejuvenate_step_invariant` reads. Its relation asks, at each parameter,
  that the kernel be Markov and leave the target's measure invariant. These
  are premises of Problib's `weighted_rejuvenate`, whose third, an s-finite
  kernel, follows from the first. `rejuvenate_properlyWeighted` is that law read
  off an invariant answer and a properly weighted answer for one target.
* `SFiniteReference` is the s-finiteness a template asks of a reference
  kernel. It is a class so that instance search closes it.
* `SFiniteKernel` is a reference's s-finiteness as a kernel, which a bind law
  consumes and its fibers' s-finiteness does not give. Instance search closes
  it at Lebesgue measure, at a program's law and through the first projection.
* `ChurchWeightedSamplerAnswer` is what an importance template delivers
  (`importance`) and what SMC starts from (`smc`): weighted draws
  properly weighted for a target program's unnormalized measure.
-/

set_option autoImplicit false

namespace RePPL.Ag.Templates

open Problib.Measure Problib.Inference
open RePPL.Ag.Continuous
open Ch Ch.Semantics

variable {α : Type} {source : Space α} {context : Ctx} {current : Ty}
  {environment : FirstOrderContext context}

section Shared

variable (source environment) (currentType : FirstOrder current) (encode : α → Env base context)
  (measurable : MeasurableMap source environment.space encode)

/-- Markov kernels on a value, delivered as a Church program over it: the
kernel at a parameter is the program's section at the encoded parameter. -/
@[implicit_reducible] def churchKernelFamily :
    Interface (α → Kernel currentType.space currentType.space) where
  Exhibit := (context, current) ⊢ Prob current
  realizes program kernel :=
    ∃ interpretation : Interpretation (FirstOrderContext.cons currentType environment) currentType
        program,
      ∀ parameter, sectionAt ⟦interpretation⟧ (encode parameter) = kernel parameter

/-- An invariant kernel: at every parameter, the kernel is Markov and leaves
the target's measure invariant. The measure may be unnormalized; invariance of
a measure is invariance of each positive multiple. -/
@[implicit_reducible] def invariantRequest {β : Type} {space : Space β} (delivery : Interface (α → Kernel space space)) :
    Request (Kernel source space) :=
  request delivery fun target kernel =>
    (∀ parameter point, Measure.IsProbability (kernel parameter point)) ∧
      ∀ parameter, KernelInvariant (target parameter) (kernel parameter)

/-- A Church program that leaves a target program invariant. MCMC templates
deliver this; `rejuvenate` consumes it. -/
abbrev ChurchInvariantAnswer {grade : Grade} (target : Code context grade current) :=
  Answer (churchLawSubject context grade current)
    ((invariantRequest source (churchKernelFamily environment currentType encode)).pullback
      (familyView source environment currentType encode measurable)) target

/-- A properly weighted sampler for a target program: at every parameter,
its weighted draws are properly weighted for the target's unnormalized measure.
-/
abbrev ChurchWeightedSamplerAnswer {grade : Grade} (target : Code context grade current) :=
  Answer (churchLawSubject context grade current)
    ((Weighted.weightedSamplerRequest (churchFamily source environment
      (.product currentType .nnreal) .prob encode measurable)).pullback
      (familyView source environment currentType encode measurable))
    target

end Shared

namespace Encoded

variable (source environment) (currentType : FirstOrder current)

/-- The class form of `ChurchInvariantAnswer`. -/
abbrev ChurchInvariantAnswer {grade : Grade} (target : Code context grade current)
    (encoding : Encoding source environment := by infer_encoding) :=
  Templates.ChurchInvariantAnswer source environment currentType encoding.encode
    encoding.measurable target

/-- The class form of `ChurchWeightedSamplerAnswer`. -/
abbrev ChurchWeightedSamplerAnswer {grade : Grade} (target : Code context grade current)
    (encoding : Encoding source environment := by infer_encoding) :=
  Templates.ChurchWeightedSamplerAnswer source environment currentType encoding.encode
    encoding.measurable target

end Encoded

/-- A reference kernel whose measure at every input is s-finite. Problib
carries s-finiteness as data, not as a class. Templates take this class as an
instance binder, so `cut_with` fills it by instance search and a call against
a known reference opens no goal. -/
class SFiniteReference {β γ : Type} {input : Space β} {output : Space γ}
    (reference : Kernel input output) : Type where
  finite : ∀ point, Measure.SFinite (reference point)

/-- Lebesgue measure on the Church reals, constant in the input, is an
s-finite reference. It is stated at `FirstOrder.real.space`, the codomain a
template sees, because instance search does not unfold that space to `borel`.
A reference typed at `borel` does not find it. -/
noncomputable instance {β : Type} (input : Space β) :
    SFiniteReference (Kernel.const (target := FirstOrder.real.space) input Real.volume) :=
  ⟨fun _ => Real.volumeSFinite⟩

/-- A reference kernel that is s-finite as a kernel: a countable sum of finite
kernels. Bind laws consume it, since a bind's density integrates against the
reference jointly in the input. `SFiniteReference` is the fiberwise property
an MH step consumes. Fiberwise s-finiteness does not give this one, and
neither class has an instance from the other: both carry data, so a bridge
would give Lebesgue measure two instances. -/
class SFiniteKernel {β γ : Type} {input : Space β} {output : Space γ}
    (reference : Kernel input output) : Type where
  sfinite : Kernel.IsSFinite reference

/-- Lebesgue measure on the Church reals, constant in the input, is an
s-finite kernel. Like the `SFiniteReference` instance, it is stated at
`FirstOrder.real.space`. -/
noncomputable instance {β : Type} (input : Space β) :
    SFiniteKernel (Kernel.const (target := FirstOrder.real.space) input Real.volume) :=
  ⟨Kernel.IsSFinite.const input Real.volumeSFinite⟩

/-- A program's law read through an encoding is an s-finite kernel: every
interpreted kernel is s-finite, and precomposition keeps it so. -/
noncomputable instance {grade : Grade} {ty : Ty} {result : FirstOrder ty}
    {program : Code context grade ty} {meaning : Interpretation environment result program}
    {encoding : Encoding source environment} :
    SFiniteKernel (encoding.read ⟦meaning⟧) :=
  ⟨meaning.meaning.sfinite.precomp encoding.encode encoding.measurable⟩

/-- A reference read through the first projection, ignoring a bound value, is
an s-finite kernel when the reference is. -/
noncomputable instance {β γ δ : Type} {input : Space β} {extra : Space δ} {output : Space γ}
    {reference : Kernel input output} [finite : SFiniteKernel reference] :
    SFiniteKernel (reference.precomp Prod.fst (Space.first_measurable input extra)) :=
  ⟨finite.sfinite.precomp Prod.fst (Space.first_measurable input extra)⟩

/-- Lebesgue measure on the Church reals, the same at every input. Its input
is whatever parameters the call reads it at, so one `lebesgue` serves every
program and every template's reference, and the instance above finds it
s-finite. -/
noncomputable abbrev lebesgue {β : Type} {input : Space β} :
    Kernel input FirstOrder.real.space :=
  Kernel.const input Real.volume

variable {currentType : FirstOrder current} {encode : α → Env base context}
  {measurable : MeasurableMap source environment.space encode}

/-- The bridge to Problib's rejuvenation law, read off two answers for one
target program: moving the properly weighted answer's weighted draws by the
invariant answer's kernel, and keeping each weight, keeps them properly
weighted. The kernel's s-finiteness is built from its Markov conjunct. -/
theorem rejuvenate_properlyWeighted {grade : Grade} {target : Code context grade current}
    (invariant : ChurchInvariantAnswer source environment currentType encode measurable target)
    (properlyWeighted : ChurchWeightedSamplerAnswer source environment currentType encode measurable target)
    (parameter : α) :
    ProperlyWeighted
      (familyView source environment currentType encode measurable invariant.target parameter)
      (((show Kernel source (Space.product currentType.space weightSpace) from
          properlyWeighted.witness) parameter).bind (keepWeight (invariant.witness parameter)
        (Kernel.IsSFinite.ofMarkov
          (((Request.pullback_sat _ _ _ _).mp invariant.satisfaction).1 parameter)))) := by
  have agree : properlyWeighted.target = invariant.target :=
    (churchLawSubject context grade current).functional properlyWeighted.denotation
      invariant.denotation
  have kept := (Request.pullback_sat _ _ _ _).mp invariant.satisfaction
  have weighted := (Request.pullback_sat _ _ _ _).mp properlyWeighted.satisfaction
  rw [agree] at weighted
  exact weighted_rejuvenate (kept.1 parameter) _ (kept.2 parameter) (weighted parameter)

end RePPL.Ag.Templates
