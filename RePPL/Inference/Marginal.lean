module

public import RePPL.Api
public import RePPL.Inference.Marginal.Collapsed
public import RePPL.Inference.Weighted.Law
public import RePPL.Inference.Weighted.ExactBridge

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.Collapsed

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open Inference.Core Inference.Core.Law
open RePPL.Inference.Exact.Law (weightedSamplerAt)

variable {Γ : Ctx} {g : Grade} {A : Ty} {source : Code Γ g A}

/-- Transfers any law-based inference `Answer` for a collapsed program
(`collapsed.exhibit.program`, i.e., residual followed by readback) back to the
original `source` program without modifying the delivered executable exhibit.

Takes a completed `Collapsed source` witness and a `LawAnswer` for
`collapsed.exhibit.program`, discharging `source`'s denotation and law
equality from `collapsed.sourceSafe` and `collapsed.law`.

Used inside marginalization rules and scripts (`collapsed.answer result`), or
invoked automatically when `marginalize` precedes `derive` in a `request`. -/
@[api marginalization, macro_inline] def answer (collapsed : Collapsed source)
    {request : Request (LawFamily (environment Γ) (space A))}
    (result : LawAnswer
      request collapsed.exhibit.program) :
    LawAnswer request source :=
  result.ofDenotation fun _ denotes => by
    obtain ⟨_, rfl⟩ := denotes
    exact ⟨collapsed.sourceSafe, Hom.ext fun input => (collapsed.law input).symm⟩

theorem answer_exhibit (collapsed : Collapsed source)
    {request : Request (LawFamily (environment Γ) (space A))}
    (result : LawAnswer
      request collapsed.exhibit.program) :
    (collapsed.answer result).exhibit = result.exhibit := rfl

@[macro_inline] def readbackAt (collapsed : Collapsed source)
    {readback : Code (collapsed.exhibit.result :: Γ) .prob A}
    (refines : Ch.Meaning.Rewrite.LawRefines collapsed.exhibit.readback readback)
    {X : QSpace} {encode : Hom X (environment (collapsed.exhibit.result :: Γ))} :
    LawAnswer (weightedSamplerAt encode A) collapsed.exhibit.readback :=
  Inference.Weighted.Law.unitAt collapsed.readbackSafe
    (Classical.choose (refines.meaning collapsed.readbackSafe))
    (fun _ => by rw [Classical.choose_spec (refines.meaning collapsed.readbackSafe)])

/-- Run a weighted sampler for the residual, then draw from a replacement
readback at the sampled state. The proof `refines` establishes that this
program preserves the conditional law. Both samplers use the same input map.

Use `collapsed.weightedWith refines residualAnswer`. -/
@[api marginalization, macro_inline] def weightedWith (collapsed : Collapsed source)
    {readback : Code (collapsed.exhibit.result :: Γ) .prob A}
    (refines : Ch.Meaning.Rewrite.LawRefines collapsed.exhibit.readback readback)
    {X : QSpace} {encode : Hom X (environment Γ)}
    (residual : LawAnswer (weightedSamplerAt encode collapsed.exhibit.result) collapsed.exhibit.residual) :
    LawAnswer (weightedSamplerAt encode A) source :=
  collapsed.answer (Inference.Weighted.Law.bindAt residual (collapsed.readbackAt refines))

/-- Run the residual's weighted sampler and draw from the normalized
conditional readback at the sampled state. The residual supplies the weight.
The state can have any Church type.

Use `collapsed.weighted residualAnswer` to obtain a sampler for the source. -/
@[api marginalization, macro_inline] def weighted (collapsed : Collapsed source)
    {X : QSpace} {encode : Hom X (environment Γ)}
    (residual : LawAnswer (weightedSamplerAt encode collapsed.exhibit.result) collapsed.exhibit.residual) :
    LawAnswer (weightedSamplerAt encode A) source :=
  collapsed.weightedWith (Ch.Meaning.Rewrite.LawRefines.refl _) residual

@[macro_inline] def weightedAt (collapsed : Collapsed source)
    {X : QSpace} {encode : Hom X (environment Γ)} :=
  collapsed.weighted (encode := encode)

/-- Draw a residual state and its weight, then run the plan's conditional
draw at that state, keeping the weight. -/
@[api marginalization, macro_inline] def ReadbackPlan.weighted {collapsed : Collapsed source}
    (plan : ReadbackPlan collapsed) {X : QSpace} {encode : Hom X (environment Γ)} :=
  collapsed.weightedWith plan.refines (encode := encode)

/-- Use an answer for the residual followed by the plan's conditional draw
as an answer for the original model. The inference code stays the same. -/
@[api marginalization, macro_inline] def ReadbackPlan.answer {collapsed : Collapsed source}
    (plan : ReadbackPlan collapsed) {request : Request (LawFamily (environment Γ) (space A))}
    (result : LawAnswer request (.bind collapsed.residual plan.program)) :
    LawAnswer request source :=
  collapsed.answer (((ProgramRewrite.identity _).bind plan).answer collapsed.programSafe result)

end RePPL.Inference.Marginal.Frame.Collapsed
