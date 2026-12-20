module
public import RePPL.Api

public import RePPL.Inference.Exact.Encoded
public import RePPL.Ch.Carrier.Stock.Real

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Density.SFiniteReference

open Probability.Measure
open RePPL.Inference.Exact.Encoded
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space

variable {α : Type} {source : Space α} {context : Ctx}
  {environment : FirstOrderContext context}

/-- A reference kernel whose measure at every input is s-finite. Probability
carries s-finiteness as data, not as a class. Templates take this class as an
instance binder, so `apply_rule` fills it by instance search and a call against
a known reference opens no goal. -/
class SFiniteReference {β γ : Type} {input : Space β} {output : Space γ}
    (reference : Kernel input output) : Type where
  finite : ∀ point, Measure.SFinite (reference point)

/-- Lebesgue measure on the Church reals, constant in the input, is an
s-finite reference. It is stated at `FirstOrder.real.space`, the codomain a
template sees, because instance search does not unfold that space to `borel`.
A reference typed at `borel` does not find it. -/
noncomputable instance {β : Type} (input : Space β) :
    SFiniteReference (Kernel.const (target := (FirstOrder.real .all).space) input
      Carrier.Stock.Real.real.measure) :=
  ⟨fun _ => Carrier.Stock.Real.real.finite⟩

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
    SFiniteKernel (Kernel.const (target := (FirstOrder.real .all).space) input
      Carrier.Stock.Real.real.measure) :=
  ⟨Kernel.IsSFinite.const input Carrier.Stock.Real.real.finite⟩

/-- A program's law read through an encoding is an s-finite kernel: every
interpreted kernel is s-finite, and precomposition keeps it so. -/
noncomputable instance {grade : Grade} {ty : Ty} {result : FirstOrder ty}
    {program : Code context grade ty}
    {meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program}
    {encoding : Encoding source environment} : SFiniteKernel (encoding.read meaning.kernel) :=
  ⟨meaning.kernel_isSFinite.precomp encoding.encode encoding.measurable⟩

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
    Kernel input (FirstOrder.real .all).space :=
  Kernel.const input Carrier.Stock.Real.real.measure


end RePPL.Inference.Density.SFiniteReference
