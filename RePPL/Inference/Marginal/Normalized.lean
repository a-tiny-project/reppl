module

public import RePPL.Api
public import RePPL.Inference.Marginal.Collapsed
public import RePPL.Inference.Exact.Blocks.Normalized

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.Collapsed

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open Inference.Core Inference.Core.Law

theorem rescale_bind {X Y : Space.{0, 0} SFinite.realSource} (law : SFinite.Law X)
    (kernel : Hom X (SFinite.object Y))
    (belief : ∀ point, SFinite.mass Y (kernel point) = Real.ENNReal.one) :
    SFinite.rescale Y (SFinite.bind law kernel) = SFinite.bind (SFinite.rescale X law) kernel := by
  have mass : SFinite.mass Y (SFinite.bind law kernel) = SFinite.mass X law :=
    Marginal.mass_bind_of_belief (holds := fun _ => True)
      (Marginal.concentrated_of_forall fun _ => trivial) fun point _ => belief point
  show SFinite.scale Y
      (SFinite.reciprocal (SFinite.mass Y (SFinite.bind law kernel)), SFinite.bind law kernel) = _
  rw [mass, SFinite.scale_bind]
  rfl

variable {Γ : Ctx} {g : Grade} {A : Ty} {source : Code Γ g A}

def normalizedCode (collapsed : Collapsed source)
    (sampler : Code ((.real .nonneg) :: Γ) .prob collapsed.exhibit.result)
    (readback : Code (collapsed.exhibit.result :: Γ) .prob A) :
    Code ((.real .nonneg) :: Γ) .prob A :=
  ch% do
    let sampled ← sampler
    readback.rename (Renaming.lift (Renaming.weaken (.real .nonneg)))

@[macro_inline] def normalizedAtWith (collapsed : Collapsed source)
    {readback : Code (collapsed.exhibit.result :: Γ) .prob A}
    (refines : Ch.Meaning.Rewrite.LawRefines collapsed.exhibit.readback readback)
    {X : QSpace} {encode : Hom X (environment Γ)}
    (residual : Answer
      (churchLawSubject ((.real .nonneg) :: Γ) collapsed.exhibit.grade collapsed.exhibit.result)
      (_root_.RePPL.Inference.Exact.Normalized.Law.normalizedAt encode collapsed.exhibit.result)
      (collapsed.exhibit.residual.weaken (.real .nonneg))) :
    RePPL.Inference.Core.Law.LawAnswer
      (_root_.RePPL.Inference.Exact.Normalized.Law.normalizedAt encode A)
      (source.weaken (.real .nonneg)) where
  exhibit := collapsed.normalizedCode residual.exhibit readback
  holds := by
    obtain ⟨residualWeak, target⟩ :=
      (sem_churchLaw_iff (collapsed.exhibit.residual.weaken (.real .nonneg)) residual.target).mp
        residual.denotation
    obtain ⟨samplerSafe, drawn⟩ := residual.realization
    have satisfied := residual.satisfaction
    rw [target, drawn] at satisfied
    obtain ⟨sourceWeak, _⟩ := Safe.Substitution.weaken_safe source (bound := .real .nonneg)
      (region := Measure.Set.univ) (extended := Measure.Set.univ) (fun _ _ => trivial)
      collapsed.sourceSafe
    obtain ⟨readSafe, readSame⟩ := refines.meaning collapsed.readbackSafe
    obtain ⟨renamedSafe, _⟩ := Safe.Region.rename_safe readback
      (Renaming.lift (Renaming.weaken (.real .nonneg))) (region := Measure.Set.univ)
      (targetRegion := Measure.Set.univ)
      (fun input => (input.1, input.2.2))
      (fun input _ boundVar => by cases boundVar <;> rfl) (fun _ _ => trivial) readSafe
    refine ⟨_, _, lawDenotation _ sourceWeak, fun point guard => ?_,
      ⟨Safe.bind samplerSafe renamedSafe, rfl⟩⟩
    obtain ⟨total, x⟩ := point
    obtain ⟨mass, ready⟩ := guard
    show _ = SFinite.rescale _ _
    have sourceAt :
        Marginal.law (source.weaken (.real .nonneg)) sourceWeak (total, encode x) =
          Marginal.law source collapsed.sourceSafe (encode x) :=
      congrArg (Space.Monad.Laws.embed g (space A))
        (Safe.Meaning.rename_at source collapsed.sourceSafe (Renaming.weaken (.real .nonneg))
          sourceWeak (total, encode x) (encode x) fun _ => rfl)
    have sourceLaw :
        Marginal.law (source.weaken (.real .nonneg)) sourceWeak (total, encode x) =
          SFinite.bind (Marginal.law collapsed.residual collapsed.residualSafe (encode x))
            (Hom.comp (Marginal.law collapsed.readback collapsed.readbackSafe)
              (Space.pair (Hom.identity (space collapsed.result))
                (Hom.constant (space collapsed.result) (environment Γ) (encode x)))) :=
      sourceAt.trans
        ((collapsed.law (encode x)).trans
          (Marginal.law_bind collapsed.residual collapsed.readback collapsed.programSafe
            collapsed.residualSafe collapsed.readbackSafe (encode x)))
    have residualLaw :
        Marginal.law (collapsed.residual.weaken (.real .nonneg)) residualWeak (total, encode x) =
          Marginal.law collapsed.residual collapsed.residualSafe (encode x) :=
      congrArg (Space.Monad.Laws.embed collapsed.grade (space collapsed.result))
        (Safe.Meaning.rename_at collapsed.residual collapsed.residualSafe
          (Renaming.weaken (.real .nonneg)) residualWeak (total, encode x) (encode x) fun _ => rfl)
    have masses :
        (Marginal.law (source.weaken (.real .nonneg)) sourceWeak (total, encode x)).val
            Measure.Set.univ =
          (Marginal.law (collapsed.residual.weaken (.real .nonneg)) residualWeak
            (total, encode x)).val Measure.Set.univ :=
      (congrArg (SFinite.mass (space A)) sourceAt).trans
        ((collapsed.mass_eq (encode x)).trans
          (congrArg (SFinite.mass (space collapsed.result)) residualLaw).symm)
    have held :
        Marginal.law residual.exhibit samplerSafe (total, encode x) =
          SFinite.rescale _
            (Marginal.law (collapsed.residual.weaken (.real .nonneg)) residualWeak
              (total, encode x)) :=
      satisfied (total, x)
        ⟨masses.symm.trans mass,
          ⟨⟨masses ▸ ready.finite.univ_finite⟩, masses ▸ ready.nonzero⟩⟩
    have kernelLaw : ∀ point : (space collapsed.result).Carrier,
        Marginal.law (readback.rename (Renaming.lift (Renaming.weaken (.real .nonneg))))
            renamedSafe (point, total, encode x) =
          Marginal.law collapsed.readback collapsed.readbackSafe (point, encode x) := fun point =>
      congrArg (Space.Monad.Laws.embed .prob (space A))
        ((Safe.Meaning.rename_at readback readSafe
            (Renaming.lift (Renaming.weaken (.real .nonneg))) renamedSafe (point, total, encode x)
            (point, encode x) fun boundVar => by cases boundVar <;> rfl).trans
          (by rw [readSame]))
    refine (Marginal.law_bind residual.exhibit
        (readback.rename (Renaming.lift (Renaming.weaken (.real .nonneg))))
        (Safe.bind samplerSafe renamedSafe) samplerSafe renamedSafe (total, encode x)).trans ?_
    refine (SFinite.bind_congr
      (right := Hom.comp (Marginal.law collapsed.readback collapsed.readbackSafe)
        (Space.pair (Hom.identity (space collapsed.result))
          (Hom.constant (space collapsed.result) (environment Γ) (encode x))))
      (held.trans (congrArg (SFinite.rescale _) residualLaw)) fun point => kernelLaw point).trans ?_
    exact (rescale_bind (Marginal.law collapsed.residual collapsed.residualSafe (encode x))
        (Hom.comp (Marginal.law collapsed.readback collapsed.readbackSafe)
          (Space.pair (Hom.identity (space collapsed.result))
            (Hom.constant (space collapsed.result) (environment Γ) (encode x))))
        fun point =>
          Marginal.law_mass collapsed.readback collapsed.readbackSafe (point, encode x)).symm.trans
      (congrArg (SFinite.rescale _) sourceLaw.symm)

/-- Builds a `NormalizedSampler source` answer from a `Collapsed source`
witness, a `NormalizedSampler` for its `residual`, and a law-equivalent
replacement `readback`. Because `source` and `residual` share the same total
mass, the candidate normalizer input passes straight through unchanged.

Requires `refines : LawRefines collapsed.exhibit.readback readback` and a
`NormalizedAnswer` for `collapsed.exhibit.residual`, and discharges normalized
conditional law equality whenever the supplied candidate matches the finite
nonzero total mass.

Surface usage: called as `collapsed.normalizedWith refines residualNorm` when
customizing readback inside a `request s : NormalizedSampler model` script. -/
@[api marginalization, macro_inline] def normalizedWith (collapsed : Collapsed source)
    {readback : Code (collapsed.exhibit.result :: Γ) .prob A}
    (refines : Ch.Meaning.Rewrite.LawRefines collapsed.exhibit.readback readback)
    {α : Type} {parameters : Probability.Measure.Space α}
    {inputs : Ch.Carrier.Space.FirstOrderContext Γ}
    {encoding : Inference.Exact.Encoded.Encoding parameters inputs}
    (residual : Inference.Exact.Blocks.ExactBlock.Encoded.NormalizedAnswer parameters inputs
      collapsed.exhibit.residual encoding) :
    Inference.Exact.Blocks.ExactBlock.Encoded.NormalizedAnswer parameters inputs source encoding :=
  collapsed.normalizedAtWith refines residual

/-- Builds a `NormalizedSampler source` answer from a `Collapsed source`
witness and a `NormalizedSampler` for its `residual`, followed by
`collapsed.exhibit.readback`. Because the normalized `Prob` readback preserves
total mass, the candidate normalizer parameter is unchanged.

Requires a `Collapsed source` witness and an `Encoded.NormalizedAnswer` for
`collapsed.exhibit.residual`, and discharges exact normalized-law equality at
every valid positive finite normalizer.

Surface usage: run `marginalize` then `derive` inside
`request s : NormalizedSampler model := by`, or call
`collapsed.normalized residualNorm` directly. -/
@[api marginalization, macro_inline] def normalized (collapsed : Collapsed source)
    {α : Type} {parameters : Probability.Measure.Space α}
    {inputs : Ch.Carrier.Space.FirstOrderContext Γ}
    {encoding : Inference.Exact.Encoded.Encoding parameters inputs}
    (residual : Inference.Exact.Blocks.ExactBlock.Encoded.NormalizedAnswer parameters inputs
      collapsed.exhibit.residual encoding) :
    Inference.Exact.Blocks.ExactBlock.Encoded.NormalizedAnswer parameters inputs source encoding :=
  collapsed.normalizedWith (Ch.Meaning.Rewrite.LawRefines.refl _) residual

/-- Finish a normalized residual sampler at the given input map, keeping
the candidate normalizer unchanged. -/
@[api marginalization, macro_inline] def ReadbackPlan.normalizedAt {collapsed : Collapsed source}
    (plan : ReadbackPlan collapsed) {X : QSpace} {encode : Hom X (environment Γ)} :=
  collapsed.normalizedAtWith plan.refines (encode := encode)

/-- Finish a normalized residual sampler at a first-order encoding. The
residual and the full program have the same mass. -/
@[api marginalization, macro_inline] def ReadbackPlan.normalized {collapsed : Collapsed source}
    (plan : ReadbackPlan collapsed) {α : Type} {parameters : Probability.Measure.Space α}
    {inputs : Ch.Carrier.Space.FirstOrderContext Γ}
    {encoding : Inference.Exact.Encoded.Encoding parameters inputs} :=
  collapsed.normalizedWith plan.refines (encoding := encoding)

end RePPL.Inference.Marginal.Frame.Collapsed
