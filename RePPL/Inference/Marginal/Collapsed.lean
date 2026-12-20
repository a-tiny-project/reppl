module

public import RePPL.Api
public import RePPL.Inference.Marginal.Frame.Collapse
public import RePPL.Ch.Meaning.Rewrite
public import RePPL.Inference.Core.Law
public import RePPL.Inference.Core.ProgramRewrite
import RePPL.Inference.Core.RequestMetadata
meta import RePPL.Inference.Core.RequestMetadata

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type
open Ch.Meaning Ch.Meaning.Space.Types
open RePPL.Inference.Marginal.Frame
open Inference.Core Inference.Core.Law

/-- Delivery interface for analytical marginalization: delivers a `Collapse`
exhibit realizing the target unnormalized law family. -/
noncomputable def collapseInterface (Γ : Ctx) (A : Ty) :
    Core.Request.Interface (LawFamily (environment Γ) (space A)) where
  Exhibit := Collapse Γ A
  realizes := Collapse.Realizes

/-- Request for an analytically marginalized form of a generative model: asks
for a `Collapse` exhibit whose residual followed by conditional readback
denotes the exact same unnormalized measure as the source model at every input. -/
noncomputable def collapseRequest (Γ : Ctx) (A : Ty) :
    Core.Request (LawFamily (environment Γ) (space A)) :=
  Core.Request.request (collapseInterface Γ A) fun target law => law = target

/-- Pointwise characterization of a `Collapsed` marginalization guarantee:
at every input environment, the collapsed program denotes the exact same
measure as the source program. -/
theorem sat_collapseRequest_pointwise {Γ : Ctx} {A : Ty}
    (target witness : Core.Law.LawFamily (environment Γ) (space A)) :
    Core.Request.Sat (collapseRequest Γ A) target witness ↔
      ∀ θ, witness θ = target θ :=
  ⟨fun eq θ => congrArg (fun family => family θ) eq, fun h => Probability.QuasiBorel.Hom.ext h⟩

end RePPL.Inference.Marginal

namespace RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type
open Ch.Meaning Ch.Meaning.Space.Types Ch.Meaning.Rewrite
open Probability Probability.QuasiBorel
open Inference.Core Inference.Core.Law

variable {Γ : Ctx} {g : Grade} {A : Ty}

/-- Completed marginalization `Answer` for a λCh program `M`, delivering a
`Collapse Γ A` exhibit (residual computation, exit frame, and normalized `Prob`
readback) whose sequential composition has the exact same unnormalized law as
`M`, while the residual alone preserves `M`'s total mass.

Discharges safe denotation of `M`, safety of both residual and readback, and
exact law equivalence (`Collapse.Realizes`).

Constructed interactively with the `marginalize` or `marginalize!` tactic on a
`Collapsed M` goal (or inspected with `#program`), then lifted to `Mass`,
`WeightedSampler`, `NormalizedSampler`, or population answers via
`Collapsed.massAt`, `Collapsed.weighted`, `Collapsed.normalized`, and
`Collapsed.population`. -/
@[api marginalization]
abbrev Collapsed (M : Code Γ g A) :=
  RePPL.Inference.Core.Law.LawAnswer (Inference.Marginal.collapseRequest Γ A) M

namespace Collapsed

variable {M : Code Γ g A}

/-- Packages a closed frame marginalization derivation `J` starting from the
identity entry frame `Frame.same Γ`, together with a `Plain` presentation
equality `plain`, into a completed `Collapsed M` answer.

Takes `derivation : J .refl .refl (Frame.same Γ) M raw rawAfter` and a `Plain`
bridge to the cleaned `Collapse` exhibit, discharging `M`'s safety and
`Collapse.Realizes` via `J.collapse`.

Underlying constructor emitted by the `marginalize` tactic. Surface users run
`marginalize` rather than assembling `J` derivations and `Collapsed.mk` by hand. -/
@[api marginalization, reducible, macro_inline] def mk (grade : Grade) (result : Ty) (residual : Code Γ grade result)
    (after : Frame (result :: Γ) (A :: Γ)) (readback : Code (result :: Γ) .prob A)
    {rawResult : Ty} {raw : Code Γ grade rawResult} {rawAfter : Frame (rawResult :: Γ) (A :: Γ)}
    (derivation : J .refl .refl (Frame.same Γ) M raw rawAfter)
    (plain : Plain (Collapse.mk grade rawResult raw rawAfter rawAfter.readback)
      (Collapse.mk grade result residual after readback)) :
    Collapsed M where
  exhibit := Collapse.mk grade result residual after readback
  holds :=
    let ⟨sourceSafe, realizes⟩ := J.collapse derivation plain
    ⟨_, _, lawDenotation M sourceSafe, rfl, realizes⟩

/-- Keep the entire program as the residual when no draw should be deferred.
The supplied proof covers the whole computation. Readback returns its result.
The residual has the source grade, so a measure still needs a separate argument
to obtain a sampler. -/
@[api marginalization, reducible, macro_inline] def identity (safe : Safe M Measure.Set.univ) : Collapsed M :=
  mk g A M (Frame.same (A :: Γ)) (.ret (.var .head)) (J.identity M safe) (Plain.refl _)

/-- Transports a `Collapsed presentation` answer back to `M` along a syntactic
presentation equality `plain : Plain M presentation`, keeping the collapsed
exhibit unchanged.

Requires `plain` establishing definitional equivalence between `M` and its
plain presentation, and a completed `Collapsed presentation` answer.

Emitted internally by `marginalize` after normalizing surface λCh syntax into
plain core code. Surface users invoke `marginalize` directly. -/
@[api marginalization, reducible, macro_inline] def presented {presentation : Code Γ g A}
    (plain : Plain M presentation) (collapsed : Collapsed presentation) : Collapsed M where
  exhibit := collapsed.exhibit
  holds := plain.eq ▸ collapsed.holds

abbrev grade (collapsed : Collapsed M) : Grade := collapsed.exhibit.grade

abbrev result (collapsed : Collapsed M) : Ty := collapsed.exhibit.result

/-- The residual computation remaining after conjugate latent variables are
analytically eliminated.

It tracks sufficient statistics and scores exact predictive marginal
likelihoods, preserving the source model's exact total mass while avoiding
random draws for collapsed latents. -/
abbrev residual (collapsed : Collapsed M) : Code Γ collapsed.grade collapsed.result :=
  collapsed.exhibit.residual

/-- The exit belief frame connecting the residual output back to the source
model's result type. -/
abbrev after (collapsed : Collapsed M) : Frame (collapsed.result :: Γ) (A :: Γ) :=
  collapsed.exhibit.after

/-- The normalized conditional readback computation that samples any deferred
latent variables once from the posterior sufficient statistics produced by
`residual`. -/
abbrev readback (collapsed : Collapsed M) : Code (collapsed.result :: Γ) .prob A :=
  collapsed.exhibit.readback

/-- A rewrite of the conditional draw after marginalization. Indexing the
rewrite by `collapsed` keeps the residual program available to each inference
method that uses the rewritten draw. -/
@[api marginalization] abbrev ReadbackPlan (collapsed : Collapsed M) :=
  ProgramRewrite collapsed.readback

/-- Choose once how to recover the original result from a residual state.
For example, `collapsed.withReadback (memoOnDemand _)` compiles the remaining
memo tables. The same plan can serve a weighted sampler and a particle filter. -/
@[api marginalization, macro_inline] def withReadback (collapsed : Collapsed M)
    (readback : ProgramRewrite collapsed.readback) : ReadbackPlan collapsed :=
  readback

/-- The full collapsed program formed by running `residual` followed by
`readback`. Its unnormalized measure equals the source model's measure
identically at every parameter. -/
abbrev program (collapsed : Collapsed M) : Code Γ (collapsed.grade.join .prob) A :=
  collapsed.exhibit.program

theorem sourceSafe (collapsed : Collapsed M) : Safe M Measure.Set.univ := by
  obtain ⟨_, _, ⟨safe, _⟩, _, _⟩ := collapsed.holds
  exact safe

theorem realizes (collapsed : Collapsed M) :
    collapsed.exhibit.Realizes (Marginal.law M collapsed.sourceSafe) := by
  obtain ⟨_, _, ⟨_, rfl⟩, rfl, realizes⟩ := collapsed.holds
  exact realizes

theorem residualSafe (collapsed : Collapsed M) : Safe collapsed.residual Measure.Set.univ :=
  collapsed.realizes.residualSafe

theorem readbackSafe (collapsed : Collapsed M) : Safe collapsed.readback Measure.Set.univ :=
  collapsed.realizes.readbackSafe

theorem programSafe (collapsed : Collapsed M) : Safe collapsed.program Measure.Set.univ :=
  collapsed.realizes.programSafe

theorem law (collapsed : Collapsed M) (input : (environment Γ).Carrier) :
    Marginal.law M collapsed.sourceSafe input =
      Marginal.law collapsed.program collapsed.programSafe input :=
  congrArg (fun family : Hom (environment Γ) (SFinite.object (space A)) => family input)
    collapsed.realizes.law_eq

theorem mass_eq (collapsed : Collapsed M) (input : (environment Γ).Carrier) :
    SFinite.mass _ (Marginal.law M collapsed.sourceSafe input) =
      SFinite.mass _ (Marginal.law collapsed.residual collapsed.residualSafe input) :=
  collapsed.realizes.mass input

theorem refines (collapsed : Collapsed M) {program : Code Γ g A}
    (programSafe : Safe program Measure.Set.univ)
    (same : ∀ input, Marginal.law collapsed.program collapsed.programSafe input =
      Marginal.law program programSafe input) :
    LawRefines M program :=
  LawRefines.of_meaning_eq collapsed.sourceSafe programSafe
    (Hom.ext fun input => Space.Monad.Laws.embed_injective g (space A)
      (((collapsed.law input).trans (same input)).symm))

end Collapsed

request_reading {
  key := ``RePPL.Inference.Marginal.collapseRequest
  answer := ``Collapsed
  constant := ``Collapsed
  programs := #[`M]
  explanation := "Analytically eliminates conjugate latent variables into a residual program preserving the exact marginal likelihood, followed by a normalized conditional readback whose composition denotes the exact law of the source program."
  reading := {
    noun := "a marginalized form of `{program}`"
    run := "it collapses conjugate latents into a smaller residual program `{answer}.residual` followed by a normalized conditional readback `{answer}.readback`"
    returns := "a collapsed program with value type `{value}`"
    gloss := "For each choice of its parameters θ, `{program}` denotes a measure on `{value}`, \
      written ⟦`{program}` θ⟧. `{answer}` analytically eliminates conjugate latent variables \
      into `{answer}.residual`, preserving the exact marginal likelihood, followed by a \
      normalized conditional draw `{answer}.readback`. Running `{answer}` denotes the exact \
      same measure ⟦`{program}` θ⟧ at every θ, and `{answer}.residual` can be passed to \
      `WeightedSampler` or `Mass`."
    characterization? := some ``RePPL.Inference.Marginal.sat_collapseRequest_pointwise } }

end RePPL.Inference.Marginal.Frame
