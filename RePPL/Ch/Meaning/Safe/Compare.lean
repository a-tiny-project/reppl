module

public import RePPL.Ch.Meaning.Safe.Substitution
meta import Trust.Claim

/-! Regional case splits and sequencing read global morphisms at each
included environment. These carrier equations support the current global
meaning laws without interpreting a second program language. -/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.Compare

open Probability Probability.QuasiBorel

namespace Region

variable {context : Syntax.Core.Ctx} {codomain : Space Space.Types.randomSource}

/-- A sum case split on a region reads the global case split at the region's
environment, when the scrutinees and the branches do. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.Region.cases_sumCases
    {left right : Syntax.Type.Ty} {region : Region context}
    {tag : Hom region.space (Space.Types.space (.sum left right))}
    {leftBody : Hom (region.leftCases tag).space codomain}
    {rightBody : Hom (region.rightCases tag).space codomain}
    {globalTag : Hom (Space.Types.environment context) (Space.Types.space (.sum left right))}
    {globalLeft : Hom (Space.Types.environment (left :: context)) codomain}
    {globalRight : Hom (Space.Types.environment (right :: context)) codomain}
    (point : region.space.Carrier) (tags : tag point = globalTag point.val)
    (lefts : ∀ inner, leftBody inner = globalLeft inner.val)
    (rights : ∀ inner, rightBody inner = globalRight inner.val) :
    Hom.cases (Hom.leftRegion_measurable tag) (Hom.comp leftBody (region.leftCasesMap tag))
        (Hom.comp rightBody (region.rightCasesMap tag)) point =
      Space.Operations.sumCases globalTag globalLeft globalRight point.val := by
  rw [Space.Operations.sumCases_apply]
  by_cases member : Hom.leftRegion tag point
  · have spec : tag point = .inl _ := Hom.leftPayload_spec tag ⟨point, member⟩
    rw [Hom.cases_inside (Hom.leftRegion_measurable tag) _ _ point member, ← tags, spec]
    exact lefts _
  · have spec : tag point = .inr _ := Hom.rightPayload_spec tag ⟨point, member⟩
    rw [Hom.cases_outside (Hom.leftRegion_measurable tag) _ _ point member, ← tags, spec]
    exact rights _

/-- A Boolean case split on a region reads the global choice at the region's
environment, when the conditions and the branches do. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.Region.holds_choose {result : Syntax.Type.Ty}
    {region : Region context} {tag : Hom region.space (Space.Types.space .bool)}
    {thenBody : Hom (region.restrict (region.holds tag)).space (Space.Types.space result)}
    {elseBody : Hom (region.restrict (Measure.Set.complement (region.holds tag))).space
      (Space.Types.space result)}
    {globalTag : Hom (Space.Types.environment context) (Space.Types.space .bool)}
    {globalThen globalElse : Hom (Space.Types.environment context) (Space.Types.space result)}
    (point : region.space.Carrier) (tags : tag point = globalTag point.val)
    (thens : ∀ inner, thenBody inner = globalThen inner.val)
    (elses : ∀ inner, elseBody inner = globalElse inner.val) :
    Hom.cases (region.holds_measurable tag) (Hom.comp thenBody (region.restrictMap _))
        (Hom.comp elseBody (region.restrictMap _)) point =
      Space.Operations.choose globalTag globalThen globalElse point.val := by
  show _ = (match globalTag point.val with
    | true => globalThen point.val
    | false => globalElse point.val)
  by_cases member : tag point = true
  · rw [Hom.cases_inside (region.holds_measurable tag) _ _ point member, ← tags, member]
    exact thens _
  · have outside : tag point = false := Bool.eq_false_iff.mpr member
    rw [Hom.cases_outside (region.holds_measurable tag) _ _ point member, ← tags, outside]
    exact elses _

end Region

/-- A sequence on a safe region, read at the s-finite grade, is the s-finite
glue of the source and the continuation. -/
@[trust_claim] theorem glueSequence_embed :
    (left right : Syntax.Type.Grade) →
      {context domain codomain : Space Space.Types.randomSource} →
      (source : Hom context (Space.Monad.laws left domain)) →
      {region : Measure.Set (Space.product context domain).Carrier} →
      (measurable : (Space.product context domain).toMeasurable.Measurable region) →
      (kernel : Hom ((Space.product context domain).subtype region)
        (Space.Monad.laws right codomain)) →
      (safe : ∀ point,
        SFinite.safe (Hom.comp (Space.Monad.Laws.embed left domain) source) region point) →
      (point : context.Carrier) →
      Space.Monad.Laws.embed (Syntax.Type.Grade.join left right) codomain
          (glueSequence left right source measurable kernel safe point) =
        SFinite.glue (Hom.comp (Space.Monad.Laws.embed left domain) source) measurable
          (Hom.comp (Space.Monad.Laws.embed right codomain) kernel) point
  | .prob, .prob, _, _, _, source, _, measurable, kernel, safe, point =>
      SFinite.glueProbability_val source measurable kernel ⟨point, safe point⟩
  | .prob, .sfin, _, _, _, _, _, _, _, _, _ => rfl
  | .sfin, .prob, _, _, _, _, _, _, _, _, _ => rfl
  | .sfin, .sfin, _, _, _, _, _, _, _, _, _ => rfl

/-- The old sequence, read at the s-finite grade, binds the source against the
continuation. -/
@[trust_claim] theorem sequence_embed :
    (left right : Syntax.Type.Grade) →
      {parameter domain codomain : Space Space.Types.randomSource} →
      (source : Hom parameter (Space.Monad.laws left domain)) →
      (body : Hom (Space.product domain parameter) (Space.Monad.laws right codomain)) →
      (point : parameter.Carrier) →
      Space.Monad.Laws.embed (Syntax.Type.Grade.join left right) codomain
          (Space.Monad.Laws.sequence left right source body point) =
        SFinite.bindContext (Hom.comp (Space.Monad.Laws.embed left domain) source)
          (Hom.comp (Hom.comp (Space.Monad.Laws.embed right codomain) body)
            (Space.swap parameter domain))
          point
  | .prob, .prob, _, _, _, source, body, point => by
      show SFinite.ofProbability (Probability.bindContext _ _ point) = _
      rw [Probability.bindContext_apply, SFinite.ofProbability_bind, SFinite.bindContext_apply]
      rfl
  | .prob, .sfin, _, _, _, _, _, _ => rfl
  | .sfin, .prob, _, _, _, _, _, _ => rfl
  | .sfin, .sfin, _, _, _, _, _, _ => rfl

/-- A sequence on a safe region is the global sequence at a point whose source
law and whose continuation, on the fiber of the region over that point, are
the global ones. -/
@[trust_claim] theorem glueSequence_sequence (left right : Syntax.Type.Grade)
    {context other domain codomain : Space Space.Types.randomSource}
    (source : Hom context (Space.Monad.laws left domain))
    {region : Measure.Set (Space.product context domain).Carrier}
    (measurable : (Space.product context domain).toMeasurable.Measurable region)
    (kernel : Hom ((Space.product context domain).subtype region) (Space.Monad.laws right codomain))
    (safe : ∀ point,
      SFinite.safe (Hom.comp (Space.Monad.Laws.embed left domain) source) region point)
    (globalSource : Hom other (Space.Monad.laws left domain))
    (globalBody : Hom (Space.product domain other) (Space.Monad.laws right codomain))
    (point : context.Carrier) (globalPoint : other.Carrier)
    (sources : source point = globalSource globalPoint)
    (kernels : ∀ value (member : region (point, value)),
      kernel ⟨(point, value), member⟩ = globalBody (value, globalPoint)) :
    glueSequence left right source measurable kernel safe point =
      Space.Monad.Laws.sequence left right globalSource globalBody globalPoint := by
  apply Space.Monad.Laws.embed_injective (Syntax.Type.Grade.join left right) codomain
  rw [glueSequence_embed, sequence_embed]
  rw [SFinite.glue_completion_at _ measurable
      (Hom.comp (Space.Monad.Laws.embed right codomain) kernel)
      (Hom.comp (Space.Monad.Laws.embed right codomain)
        (Hom.comp globalBody (Space.pair (Space.second _ _) (Hom.constant _ other globalPoint))))
      (fun value member => by
        exact congrArg (Space.Monad.Laws.embed right codomain).toFun (kernels value member).symm)
      (safe point)]
  rw [SFinite.bindContext_apply, SFinite.bindContext_apply]
  exact SFinite.bind_congr (congrArg (Space.Monad.Laws.embed left domain).toFun sources) fun _ =>
    rfl

variable {context : Syntax.Core.Ctx}

end RePPL.Ch.Meaning.Safe.Compare
