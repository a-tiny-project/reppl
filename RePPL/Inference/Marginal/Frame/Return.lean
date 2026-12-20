module

public import RePPL.Api
public import RePPL.Inference.Marginal.Frame.Close
public import RePPL.Inference.Marginal.Frame.Leaves

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel

open RePPL.Inference.Marginal.Frame.Close RePPL.Inference.Marginal.Frame.Leaves

variable {Γ Γ₀ Δ Δ₀ : Ctx} {A : Ty}

/-- Block-closing rule for marginalization judgments `J` at a source return
`Phrase.ret value`: packs all residual state needed by the deferred latent
cells and aliased return value into a tuple returned by the residual program,
producing the exit frame whose readback reconstructs the source output.

Requires `valueSafe : Safe value Measure.Set.univ` certifying global safety of
the returned λCh value. All frame definedness and packing obligations are
discharged structurally.

Applied automatically by `marginalize` at the end of a λCh program or loop
body before packaging the derivation with `Collapsed.mk`. -/
@[api marginalization]
theorem J.returned {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ} {b : Frame Δ Γ}
    (value : Val Γ A) (valueSafe : Safe value Measure.Set.univ) :
    J sourceBase residualBase b (Phrase.ret value)
      (Code.bind (Phrase.ret .unit) (Code.ret ((b.alias value).cells.pack
        (tuple (.unit :: localFront residualBase) (localVars residualBase)))))
      ⟨b.latents, (b.cells.weaken .unit).unpack (.var .head),
        Reads.ofAssignment _ ((localReads sourceBase residualBase (b.alias value)).subst
          (opening (P := .unit :: localFront residualBase) (b.alias value).cells))⟩ :=
  J.close (J.alias value valueSafe) .captureLocal

theorem J.returnInto {B : Ty} {L : Ctx}
    {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ}
    {b : Frame Δ Γ} {value : Val Γ A} (pack : Val Δ B) (kept : Thin L b.latents)
    {selected : Cells (.unit :: Δ) L}
    {cells : Cells (B :: Δ₀) L} {reads : Reads (B :: Δ₀) L (A :: Γ₀)}
    (valueSafe : Safe value Measure.Set.univ) (packSafe : Safe pack Measure.Set.univ)
    (selects : Cells.Selected kept (b.cells.weaken .unit) selected)
    (cellsThrough : Cells.Through (closingResidual (pack.weaken .unit) residualBase) cells selected)
    (readsThrough : Through.each (closing kept (pack.weaken .unit) residualBase)
      (Reads.vals _ reads) (restrict (Reads.vals _ (b.alias value).reads) sourceBase))
    (afterSafe : Frame.Defined ⟨L, cells, reads⟩) :
    J sourceBase residualBase b (Code.ret value)
      (Code.bind (Code.ret .unit) (Code.ret (pack.weaken .unit))) ⟨L, cells, reads⟩ :=
  J.close (J.alias value valueSafe) (.pack kept selects
    (fun _ => cellsThrough) (fun _ => readsThrough)
    (fun _ => Safe.rename _ _ packSafe) (fun _ => afterSafe))

end RePPL.Inference.Marginal.Frame
