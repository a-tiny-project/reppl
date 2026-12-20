module

public import RePPL.Api
public import RePPL.Ch.Meaning.Rewrite
public import RePPL.Inference.Marginal.Frame

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.Leaves

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append
open RePPL.Inference.Marginal.Frame

variable {Γ Γ₀ Δ Δ₀ : Ctx} {A B : Ty} {g h : Grade}

theorem J.refineSource {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ} {b : Frame Δ Γ}
    {M M' : Code Γ g A} {R : Code Δ h B} {b' : Frame (B :: Δ₀) (A :: Γ₀)}
    (judgment : J sourceBase residualBase b M R b') (refines : Rewrite.LawRefines M M') :
    J sourceBase residualBase b M' R b' := by
  refine ⟨fun safe => ?_⟩
  obtain ⟨safe', marg⟩ := judgment.holds safe
  obtain ⟨updated, same⟩ := refines.meaning marg.sourceSafe
  refine ⟨safe', marg.source_congr updated ?_⟩
  intro _ _ point
  unfold law
  rw [same]
  rfl

theorem J.lift {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ} {b : Frame Δ Γ}
    {M : Code Γ .prob A} {R : Code Δ h B} {b' : Frame (B :: Δ₀) (A :: Γ₀)}
    (judgment : J sourceBase residualBase b M R b') :
    J sourceBase residualBase b (Phrase.lift M) R b' :=
  ⟨fun safe =>
    let ⟨safe', marg⟩ := judgment.holds safe
    ⟨safe', marg.source_congr (Safe.lift marg.sourceSafe) (factors_lift M)⟩⟩

theorem Frame.alias_defined (b : Frame Δ Γ) (value : Val Γ A)
    (valueSafe : Safe value Measure.Set.univ) (safe : b.Defined) : (b.alias value).Defined :=
  ⟨b.cells.safe_weaken .unit safe.cells,
    Safe.rename _ _ (Safe.subst _ _ (b.reads.allSafe safe.reads) valueSafe),
    Reads.safe_rename _ _ b.reads safe.reads⟩

theorem Frame.alias_entry (b : Frame Δ Γ) (value : Val Γ A)
    (valueSafe : Safe value Measure.Set.univ) (safe : b.Defined) (aliased : (b.alias value).Defined)
    (tag : (space .unit).Carrier) (residual : (environment Δ).Carrier) :
    ((b.alias value).drawn aliased).entry (tag, residual) =
      ((b.drawn safe).alias .unit (Safe.Meaning.meaning value valueSafe)).entry (tag, residual) := by
  refine entry_congr _ (Cells.law_weaken .unit b.cells safe.cells aliased.cells tag residual)
    fun latent => Prod.ext ?_ (Reads.env_weaken .unit b.reads safe.reads aliased.reads.2 latent tag residual)
  exact (Safe.Meaning.rename_at _ (Safe.subst _ _ (b.reads.allSafe safe.reads) valueSafe) _ aliased.reads.1
      _ _ fun boundVar =>
        lookup_underFront (Renaming.weaken .unit) (tag, residual) residual (fun _ => rfl) b.latents latent
          boundVar).trans
    (Safe.Meaning.subst_at value valueSafe b.reads.subst (b.reads.allSafe safe.reads) _ _ _
      (b.reads.lookup_env safe.reads latent residual))

theorem J.alias {b : Frame Δ Γ} (value : Val Γ A) (valueSafe : Safe value Measure.Set.univ) :
    J .refl .refl b (Phrase.ret value) (Phrase.ret .unit) (b.alias value) := by
  refine ⟨fun safe => ⟨Frame.alias_defined b value valueSafe safe, ?_⟩⟩
  exact ((Marg.alias (b.drawn safe) value valueSafe .unit Safe.unit).strengthen (fun _ holds => holds)
    fun _ _ _ => trivial).exit_congr fun point _ =>
      Frame.alias_entry b value valueSafe safe _ point.1 point.2

noncomputable def deferred {stat param : Ty} {L : Ctx} (D : DrawFamily stat A)
    (statistic : Val (param :: L) stat) (statisticSafe : Safe statistic Measure.Set.univ) :
    Hom (Space.product (space param) (environment L)) (SFinite.object (space A)) :=
  Hom.comp (law D.draw D.drawSafe)
    (Space.pair (Safe.Meaning.meaning statistic statisticSafe) (Hom.constant _ (environment []) ()))

theorem Frame.defer_defined {stat param : Ty} (b : Frame Δ Γ) (D : DrawFamily stat A)
    (statistic : Val (param :: b.latents) stat) (statisticSafe : Safe statistic Measure.Set.univ)
    (safe : b.Defined) : (b.defer D statistic).Defined :=
  ⟨⟨Safe.var _, statisticSafe, b.cells.safe_weaken param safe.cells⟩, Safe.var _,
    Reads.safe_rename _ _ _ (Reads.safe_rename _ _ b.reads safe.reads)⟩

theorem Frame.defer_entry {stat param : Ty} (b : Frame Δ Γ) (D : DrawFamily stat A)
    (statistic : Val (param :: b.latents) stat) (statisticSafe : Safe statistic Measure.Set.univ)
    (safe : b.Defined) (grown : (b.defer D statistic).Defined) (s : (space param).Carrier)
    (residual : (environment Δ).Carrier) :
    ((b.defer D statistic).drawn grown).entry (s, residual) =
      ((b.drawn safe).delay (deferred D statistic statisticSafe)).entry (s, residual) := by
  have weakened : (b.reads.weaken param).Defined := Reads.safe_rename _ _ b.reads safe.reads
  refine entry_congr _ ?_ fun latent => ?_
  · rw [Drawn.delay_cells]
    show SFinite.bindContext _ _ _ = _
    rw [SFinite.bindContext_apply]
    refine SFinite.bind_congr (Cells.law_weaken param b.cells safe.cells _ s residual) fun latent => ?_
    rw [Space.curry_apply, Space.curry_apply, SFinite.bindContext_apply, grown_apply]
    refine SFinite.bind_congr ?_ fun _ => rfl
    exact congrArg
      (fun point => law D.draw D.drawSafe (Safe.Meaning.meaning statistic statisticSafe (point, latent), ()))
      (Safe.Values.var_apply _ _ _)
  · obtain ⟨value, latent⟩ := latent
    refine Prod.ext (Safe.Values.var_apply _ _ _) ?_
    exact (Reads.env_rename (Δ' := param :: Δ) (L' := A :: b.latents) (Renaming.weaken A) id (value, latent) (s, residual) latent (s, residual)
      (fun _ => rfl) (fun _ => rfl) (b.reads.weaken param) weakened grown.reads.2).trans
        (Reads.env_weaken param b.reads safe.reads weakened latent s residual)

/-- Latent-deferral rule for marginalization judgments `J`: moves a source
draw `M` out of the residual program and into a new conjugate cell of the exit
frame `b.defer D statistic`, leaving the residual to return only the
sufficient-statistic parameter value `Phrase.ret place`.

Requires `draws : DrawsAs b M D place statistic` certifying safety of `M`,
`place`, and `statistic` and identifying `M`'s law under `b` with draw family
`D` at `statistic(place, latents)`.

Applied automatically by `marginalize` whenever a prior or transition draw
matches a registered `@[frame_fact]` conjugate family. -/
@[api marginalization]
theorem J.defer {stat param : Ty} {b : Frame Δ Γ} {M : Code Γ g A} {D : DrawFamily stat A}
    {place : Val Δ param} {statistic : Val (param :: b.latents) stat}
    (draws : DrawsAs b M D place statistic) :
    J .refl .refl b M (Phrase.ret place) (b.defer D statistic) := by
  refine ⟨fun safe =>
    ⟨Frame.defer_defined b D statistic (draws.statisticSafe safe) safe, ?_⟩⟩
  exact ((Marg.delay (b.drawn safe) draws.sourceSafe place draws.placeSafe
    (deferred D statistic (draws.statisticSafe safe))
    fun residual _ latent => draws.draws safe residual latent).strengthen (fun _ holds => holds)
      fun _ _ _ => trivial).exit_congr fun point _ =>
        Frame.defer_entry b D statistic (draws.statisticSafe safe) safe _ point.1 point.2

end RePPL.Inference.Marginal.Frame.Leaves
