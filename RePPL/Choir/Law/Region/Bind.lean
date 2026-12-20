module

public import RePPL.Choir.Law.Region.Answers
public import RePPL.Choir.Law.Region.Fragment
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Region

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.Safe
open Probability Probability.QuasiBorel

/-- A bind first tilts the source by the continuation's mass, then binds the
two samplers. Fragment-derived continuation safety covers every result the
generated source sampler may visit, including its zero-mass fallback lanes.
The caller's source and density readings remain regional. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.answers_bind {context : Ctx}
    {first result : Ty} {left right : Grade} (source : Code context left first)
    (body : Code (first :: context) right result)
    (density : Val (result :: context) (.real .nonneg))
    (continued : Dialect.Region.Built (first :: context) result)
    (started : Dialect.Region.Built context first)
    (sourceAllowed : Dialect.Region.supported source = true)
    (bodyAllowed : Dialect.Region.supported body = true)
    (bodyAnswers : Dialect.Region.Answers body
      (density.rename (Renaming.lift (Renaming.weaken first))) continued)
    (sourceAnswers : Dialect.Region.Answers source continued.1 started) :
    Dialect.Region.Answers (Phrase.bind source body) density
      (started.1, Phrase.bind (left := .prob) (right := .prob) started.2 continued.2) := by
  intro scope programSafe densitySafe
  have sourceSafe := Dialect.Region.code_safe source sourceAllowed scope
  have bodySafe := Dialect.Region.code_safe body bodyAllowed (scope.extend first)
  obtain ⟨liftedSafe, _⟩ := Region.rename_safe density
    (Renaming.lift (Renaming.weaken first))
    (region := scope.extend result) (targetRegion := (scope.extend first).extend result)
    (fun point => (point.1, point.2.2))
    (fun _ _ boundVar => by cases boundVar <;> rfl) (fun _ member => member) densitySafe
  obtain ⟨bodyMass, bodySampler, bodyLaw⟩ :=
    bodyAnswers (scope.extend first) bodySafe liftedSafe
  obtain ⟨mass, sampler, sourceLaw⟩ := sourceAnswers scope sourceSafe bodyMass
  have samplerSafe := Meaning.bind_safe started.2 continued.2 sampler bodySampler
  refine ⟨mass, samplerSafe, fun input => ?_⟩
  let under : Hom (Meaning.Space.Types.space first) (scope.extend first).space := Hom.comp
    (scope.extendMap first)
    (Space.pair (Hom.identity (Meaning.Space.Types.space first))
      (Hom.constant (Meaning.Space.Types.space first) scope.space input))
  let bodyKernel := Hom.comp (Laws.embed right (Meaning.Space.Types.space result))
    (Hom.comp (meaningOn body (scope.extend first) bodySafe) under)
  let samplerKernel := Hom.comp (Laws.embed .prob (Meaning.Space.Types.space result))
    (Hom.comp (meaningOn continued.2 (scope.extend first) bodySampler) under)
  have kernel : Hom.comp (SFinite.weight (Dialect.Region.densityAt density scope densitySafe input))
        bodyKernel =
      Hom.comp (SFinite.scale (Meaning.Space.Types.space result))
        (Space.pair (Dialect.Region.densityAt continued.1 scope bodyMass input) samplerKernel) := by
    apply Hom.ext
    intro point
    have law := bodyLaw (scope.extendMap first (point, input))
    rw [Dialect.Region.densityAt_lift density scope densitySafe liftedSafe point input] at law
    exact law
  calc
    SFinite.weight (Dialect.Region.densityAt density scope densitySafe input)
        (Laws.embed (Grade.join left right) (Meaning.Space.Types.space result)
          (meaningOn (Phrase.bind source body) scope programSafe input)) =
      SFinite.weight (Dialect.Region.densityAt density scope densitySafe input)
        (SFinite.bind
          (Laws.embed left (Meaning.Space.Types.space first)
            (meaningOn source scope sourceSafe input))
          bodyKernel) :=
      congrArg (SFinite.weight (Dialect.Region.densityAt density scope densitySafe input))
        (Meaning.bind_embed source body programSafe sourceSafe bodySafe input)
    _ = SFinite.bind
        (Laws.embed left (Meaning.Space.Types.space first)
          (meaningOn source scope sourceSafe input))
        (Hom.comp (SFinite.weight (Dialect.Region.densityAt density scope densitySafe input))
          bodyKernel) := SFinite.weight_bind _ _ _
    _ = SFinite.bind
        (SFinite.weight (Dialect.Region.densityAt continued.1 scope bodyMass input)
          (Laws.embed left (Meaning.Space.Types.space first)
            (meaningOn source scope sourceSafe input)))
        samplerKernel := by rw [kernel, ← SFinite.bind_weight]
    _ = SFinite.scale (Meaning.Space.Types.space result)
        (Real.ENNReal.finite (meaningOn started.1 scope mass input),
          SFinite.bind
            (Laws.embed .prob (Meaning.Space.Types.space first)
              (meaningOn started.2 scope sampler input))
            samplerKernel) := by rw [sourceLaw input, ← SFinite.scale_bind]
    _ = SFinite.scale (Meaning.Space.Types.space result)
        (Real.ENNReal.finite (meaningOn started.1 scope mass input),
          Laws.embed .prob (Meaning.Space.Types.space result)
            (meaningOn (Phrase.bind started.2 continued.2) scope samplerSafe input)) :=
      congrArg
        (fun law =>
          SFinite.scale (Meaning.Space.Types.space result)
            (Real.ENNReal.finite (meaningOn started.1 scope mass input), law))
        (Meaning.bind_embed started.2 continued.2 samplerSafe sampler bodySampler input).symm

end RePPL.Choir.Region
