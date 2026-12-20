module

import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Fix.Weighted
meta import Trust.Claim

/-!
# The skeleton of a weighted sampler at `fix`

A weighted sampler of `fix init body` recurses as `fix init body'`, and its
termination is a property of the sampler, not of the target. The skeleton is
the sampler with its weights dropped: a body in the target's own context, with
the target's `again`, in which each child that never names `again` is the
sampler's child read through `fst` (`unweigh`) and every call, bind and case
split is the target's. The skeleton relates to the sampler under the
projection tests `(t, t ∘ fst)` (`projection`), which hold the pair `(1, 1)`,
so mass one carries from the skeleton to the sampler (`skeleton_promote`).
No hypothesis about how the sampler draws enters: the skeleton draws as the
sampler does.

The relation is `KeepingAt projection` and is built by the same cases as the
weighted relation: an own child by `keeping_unweigh`, a call and a case split
by the family-generic `keeping_call` and `keeping_cases`, and a bind by
`keeping_bind_projection`, where the sampler's `reweigh` keeps the
continuation's value and so is invisible to the tests.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fix.Skeleton

open Probability Probability.QuasiBorel
open SFinite (Agree Keeps)
open RePPL.Ch.Meaning.Fix.Weighted

variable {state result : Syntax.Type.Ty} {context : Syntax.Core.Ctx}

/-- A skeleton's tests: every measurable test of a result, paired with the
test read at a weighted result's value. -/
def projection : Family :=
  fun ty t t' => Measure.ENNRealMeasurable (Space.Types.space ty).toMeasurable t ∧
    t' = fun pair => t pair.1

@[trust_claim] theorem projection_measurable {ty : Syntax.Type.Ty}
    {t : (Space.Types.space ty).Carrier → Real.ENNReal}
    {t' : (Space.Types.space (.product ty weight)).Carrier → Real.ENNReal}
    (paired : projection ty t t') :
    Measure.ENNRealMeasurable (Space.Types.space (.product ty weight)).toMeasurable t' := by
  obtain ⟨measurable, rfl⟩ := paired
  exact Measure.ENNRealMeasurable.comp measurable (Space.first _ _).toMeasurable

/-- A sampler child's results with their weights dropped. -/
@[reducible] def unweigh {current : Syntax.Core.Ctx} {grade : Syntax.Type.Grade}
    {ty : Syntax.Type.Ty}
    (sampler : Syntax.Core.Phrase current (.code grade (.product ty weight))) :
    Syntax.Core.Phrase current (.code (Syntax.Type.Grade.join grade .sfin) ty) :=
  ch% do
    let sample ← sampler
    lift (pure sample.1)

@[trust_claim] theorem first_safe {current : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (region : Safe.Region (.product ty weight :: current)) :
    Safe (Syntax.Core.Phrase.lift (.ret (.projectFirst (.var .head))) :
      Syntax.Core.Phrase (.product ty weight :: current) (.code .sfin ty)) region :=
  Safe.lift (Safe.ret (Safe.projectFirst (Safe.var _)))

@[trust_claim] theorem unweigh_safe {current : Syntax.Core.Ctx} {grade : Syntax.Type.Grade}
    {ty : Syntax.Type.Ty} {sampler : Syntax.Core.Phrase current (.code grade (.product ty weight))}
    (safe : Safe sampler Measure.Set.univ) : Safe (unweigh sampler) Measure.Set.univ :=
  Safe.Meaning.bind_safe sampler _ safe (first_safe _)

/-- An unweighed sampler integrates a test as the sampler integrates it at its
results' values. -/
@[trust_claim] theorem lintegral_unweigh {current : Syntax.Core.Ctx} {grade : Syntax.Type.Grade}
    {ty : Syntax.Type.Ty} (sampler : Syntax.Core.Phrase current (.code grade (.product ty weight)))
    (safe : Safe sampler Measure.Set.univ) (unweighed : Safe (unweigh sampler) Measure.Set.univ)
    (input : (Space.Types.environment current).Carrier)
    {t : (Space.Types.space ty).Carrier → Real.ENNReal}
    (measurable : Measure.ENNRealMeasurable (Space.Types.space ty).toMeasurable t) :
    Measure.lintegral
        (Space.Monad.Laws.embed (Syntax.Type.Grade.join grade .sfin) (Space.Types.space ty)
          (Safe.Meaning.meaning (unweigh sampler) unweighed input)).val t =
      Measure.lintegral
        (Space.Monad.Laws.embed grade (Space.Types.space (.product ty weight))
          (Safe.Meaning.meaning sampler safe input)).val (fun pair => t pair.1) := by
  rw [Safe.Meaning.bind_embed_everywhere sampler _ unweighed safe (first_safe _), SFinite.bind_val,
    Measure.Measure.lintegral_bind _ _ measurable]
  refine Measure.lintegral_congr _ fun drawn => ?_
  change Measure.lintegral (Safe.Meaning.meaning
      (Syntax.Core.Phrase.lift (.ret (.projectFirst (.var .head)))) (first_safe _)
      (drawn, input)).val t = t drawn.1
  rw [Safe.Meaning.lift_ret_at]
  change Measure.lintegral (Measure.Measure.dirac _ _) _ = _
  rw [Measure.lintegral_dirac _ _ measurable]
  let point : (Space.Types.environment (.product ty weight :: current)).Carrier := (drawn, input)
  exact congrArg t ((Safe.Rules.projectFirst_apply _ _ (Safe.var _) point).trans
    (congrArg Prod.fst (Safe.Values.var_apply _ _ point)))

section Cases

variable {current current' : Syntax.Core.Ctx} (paired : Paired state result context current current')

/-- A child that never names `again`: the skeleton reads, through `fst`, the
sampler's child substituted into the sampler's context. -/
@[trust_claim] theorem keeping_unweigh {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    (exhibit : Syntax.Core.Phrase paired.scope.erased (.code grade (.product ty weight)))
    (safe : Safe exhibit Measure.Set.univ) :
    KeepingAt projection paired ((unweigh exhibit).rename paired.insert)
      ((exhibit.subst paired.values).rename paired.insert') := by
  have substituted : Safe (exhibit.subst paired.values) Measure.Set.univ :=
    Safe.subst _ paired.values (Paired.values_safe paired) safe
  refine keeping_inserted paired (unweigh exhibit) (exhibit.subst paired.values)
    (unweigh_safe safe) substituted fun input t t' paired_ => ?_
  obtain ⟨measurable, rfl⟩ := paired_
  rw [lintegral_unweigh exhibit safe (unweigh_safe safe) _ measurable,
    paired.meaning_values exhibit safe substituted input]

/-- A bind that names `again`: the skeleton binds the source's skeleton into
the continuation's, and the sampler's `reweigh` keeps the continuation's
value. -/
@[trust_claim] theorem keeping_bind_projection {left right left' right' : Syntax.Type.Grade}
    {first ty : Syntax.Type.Ty} {source : Syntax.Core.Phrase current (.code left first)}
    {body : Syntax.Core.Phrase (first :: current) (.code right ty)}
    {source' : Syntax.Core.Phrase current' (.code left' (.product first weight))}
    {body' : Syntax.Core.Phrase (.product first weight :: current')
      (.code right' (.product ty weight))}
    (named : paired.scope.omits (.bind source body) = false)
    (named' : paired.scope'.omits (.bind source' (reweigh body')) = false)
    (sources : KeepingAt projection paired source source')
    (bodies : KeepingAt projection (.weighted first paired) body body') :
    KeepingAt projection paired (.bind source body) (.bind source' (reweigh body')) := by
  intro region region'
  obtain ⟨sourceReads, sourceReads', sourceKeeps⟩ := sources region region'
  obtain ⟨bodyReads, bodyReads', bodyKeeps⟩ :=
    bodies (region.extend first) (region'.extend (.product first weight))
  obtain ⟨reweighs, reweighValue⟩ := reweigh_operator paired.scope' (everywhere state context)
    body' bodyReads'
  obtain ⟨reads, value⟩ := Induction.fixChild_bind_operator paired.scope (everywhere state context)
    source body named sourceReads bodyReads
  obtain ⟨reads', value'⟩ := Induction.fixChild_bind_operator paired.scope'
    (everywhere state context) source' (reweigh body') named' sourceReads' reweighs
  refine ⟨reads, reads', fun f g agree q q' related t t' paired_ => ?_⟩
  have measurable' := projection_measurable paired_
  obtain ⟨measurable, rfl⟩ := paired_
  rw [value f q, value' g q', SFinite.bind_val, SFinite.bind_val,
    Measure.Measure.lintegral_bind _ _ measurable, Measure.Measure.lintegral_bind _ _ measurable']
  refine sourceKeeps f g agree q q' related _ _ ⟨?_, funext fun drawn => ?_⟩
  · exact Measure.Kernel.lintegral_measurable
      (SFinite.toKernel (Hom.comp
        (((Safe.fixChild (paired.scope.cons first) body (Safe.denoteOn body (region.extend first))
              (Safe.fixRead body (paired.scope.cons first) (everywhere state context)
                (region.extend first))).get
            bodyReads).operator
          f)
        (Hom.comp (region.extendMap first) (Space.pair (Hom.identity _) (Hom.constant _ _ q)))))
      measurable
  · change Measure.lintegral
        (((Safe.fixChild (paired.scope'.cons (.product first weight)) (reweigh body')
              (Safe.denoteOn (reweigh body') (region'.extend (.product first weight)))
              (Safe.fixRead (reweigh body') (paired.scope'.cons (.product first weight))
                (everywhere state context) (region'.extend (.product first weight)))).get
            reweighs).operator g
          ((region'.extendMap (.product first weight)) (drawn, q'))).val _ =
      Measure.lintegral
        (((Safe.fixChild (paired.scope.cons first) body (Safe.denoteOn body (region.extend first))
              (Safe.fixRead body (paired.scope.cons first) (everywhere state context)
                (region.extend first))).get
            bodyReads).operator f
          ((region.extendMap first) (drawn.1, q))).val t
    rw [reweighValue g, SFinite.bind_val, Measure.Measure.lintegral_bind _ _ measurable']
    have inner : ∀ drawnNext : (Space.Types.space (.product ty weight)).Carrier,
        Measure.lintegral (SFinite.toKernel (Hom.comp
            (SFinite.unit (Space.Types.space (.product ty weight)))
            (Hom.comp (Safe.meaningOn multiply
                ((region'.extend (.product first weight)).extend (.product ty weight))
                (multiply_safe _))
              (Hom.comp ((region'.extend (.product first weight)).extendMap (.product ty weight))
                (Space.pair (Hom.identity _)
                  (Hom.constant _ _ ((region'.extendMap (.product first weight)) (drawn, q'))))))) drawnNext)
          (fun pair => t pair.1) = t drawnNext.1 := by
      intro drawnNext
      show Measure.lintegral (SFinite.unit (Space.Types.space (.product ty weight))
          (Safe.meaningOn multiply
            ((region'.extend (.product first weight)).extend (.product ty weight))
            (multiply_safe _)
            (((region'.extend (.product first weight)).extendMap (.product ty weight))
              (drawnNext, (region'.extendMap (.product first weight)) (drawn, q'))))).val _ = _
      rw [multiply_meaningOn]
      change Measure.lintegral (Measure.Measure.dirac _ _) _ = _
      rw [Measure.lintegral_dirac _ _ measurable']
      rfl
    rw [Measure.lintegral_congr _ inner]
    refine (bodyKeeps f g agree _ _ ?_ t _ ⟨measurable, rfl⟩).symm
    show (drawn.1, paired.erase q.val) = (drawn.1, paired.down (paired.erase' q'.val))
    rw [show paired.erase q.val = paired.down (paired.erase' q'.val) from related]

/-- A skeleton bind names `again` where the target bind does, when its parts
do. -/
@[trust_claim] theorem skeleton_omits_bind {left right left' right' : Syntax.Type.Grade}
    {first ty : Syntax.Type.Ty} {source : Syntax.Core.Phrase current (.code left first)}
    {body : Syntax.Core.Phrase (first :: current) (.code right ty)}
    {source' : Syntax.Core.Phrase current (.code left' first)}
    {body' : Syntax.Core.Phrase (first :: current) (.code right' ty)}
    (sources : paired.scope.omits source' = paired.scope.omits source)
    (bodies : (Paired.weighted first paired).scope.omits body' =
      (Paired.weighted first paired).scope.omits body) :
    paired.scope.omits (.bind source' body') = paired.scope.omits (.bind source body) := by
  rw [Safe.FixScope.omits_bind paired.scope source' body',
    Safe.FixScope.omits_bind paired.scope source body, sources]
  exact congrArg (paired.scope.omits source && ·) bodies

/-- A skeleton case split on the target's scrutinee names `again` where the
target split does, when its branches do. -/
@[trust_claim] theorem skeleton_omits_cases {grade grade' : Syntax.Type.Grade}
    {left right ty : Syntax.Type.Ty} {scrutinee : Syntax.Core.Phrase current (.val (.sum left right))}
    {first : Syntax.Core.Phrase (left :: current) (.code grade ty)}
    {second : Syntax.Core.Phrase (right :: current) (.code grade ty)}
    {first' : Syntax.Core.Phrase (left :: current) (.code grade' ty)}
    {second' : Syntax.Core.Phrase (right :: current) (.code grade' ty)}
    (firsts : (Paired.plain left paired).scope.omits first' =
      (Paired.plain left paired).scope.omits first)
    (seconds : (Paired.plain right paired).scope.omits second' =
      (Paired.plain right paired).scope.omits second) :
    paired.scope.omits (.sumCases scrutinee first' second') =
      paired.scope.omits (.sumCases scrutinee first second) := by
  rw [Safe.FixScope.omits_sumCases, Safe.FixScope.omits_sumCases]
  exact congr (congrArg (fun named named' => paired.scope.omits scrutinee && named && named')
    firsts) seconds

end Cases

/-- A skeleton that keeps the projection tests with a sampler body at their
roots recurses safely from any initial state safe everywhere. -/
@[trust_claim] theorem skeleton_safe {init : Syntax.Core.Phrase context (.val state)}
    {skeleton : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context)
      (.code .sfin result)}
    {body' : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin (.product result weight)) ::
      context) (.code .sfin (.product result weight))}
    (keeping : KeepingAt projection .root skeleton body') (initSafe : Safe init Measure.Set.univ) :
    Safe (.fix init skeleton) Measure.Set.univ := by
  obtain ⟨reads, _, _⟩ := keeping (everywhere state context).body
    (everywhere state context).body
  exact Law.fix_safe initSafe (everywhere state context)
    (Safe.Invariant.anyState_measurableOver Measure.Set.univ) (fun _ => trivial) reads

/-- A sampler body whose skeleton promotes promotes: where the skeleton keeps
the projection tests with the sampler's body at their roots, mass one at every
initial state carries from the skeleton's recursion to the sampler's. -/
@[trust_claim] theorem skeleton_promote {init : Syntax.Core.Phrase context (.val state)}
    {skeleton : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context)
      (.code .sfin result)}
    {body' : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin (.product result weight)) ::
      context) (.code .sfin (.product result weight))}
    (keeping : KeepingAt projection .root skeleton body') (initSafe : Safe init Measure.Set.univ)
    (promoted : Safe (Syntax.Core.Code.promote (.fix init skeleton)) Measure.Set.univ) :
    Safe (Syntax.Core.Code.promote (.fix init body')) Measure.Set.univ := by
  obtain ⟨reads, reads', keeps⟩ := keeping (everywhere state context).body
    (everywhere state context).body
  have root : ∀ point,
      everywhere state context ((Safe.denoteOn init Measure.Set.univ).get initSafe point,
        point.val) := fun _ => trivial
  have safe' : Safe (.fix init body') Measure.Set.univ :=
    Law.fix_safe initSafe (everywhere state context)
      (Safe.Invariant.anyState_measurableOver Measure.Set.univ) root reads'
  exact Induction.promote_fix_of_agree promoted safe' (related := Same) (initSafe := initSafe)
    (initSafe' := initSafe) (root := root) (root' := root) (reads := reads) (reads' := reads')
    ⟨Measure.ENNRealMeasurable.constant _ _, rfl⟩
    (Induction.keeps_operator reads reads' keeps fun x x' same => by
      show (x.val.1, x.val.2) = (x'.val.1, x'.val.2)
      rw [show x.val = x'.val from same])
    (fun point' => ⟨point', rfl⟩)

/-- The sampler terminates where its skeleton does: mass one of the skeleton's
recursion at every environment promotes the sampler's. -/
@[trust_claim] theorem skeleton_terminates {init : Syntax.Core.Phrase context (.val state)}
    {skeleton : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context)
      (.code .sfin result)}
    {body' : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin (.product result weight)) ::
      context) (.code .sfin (.product result weight))}
    (keeping : KeepingAt projection .root skeleton body') (initSafe : Safe init Measure.Set.univ)
    (mass : ∀ point : (Safe.Region.space (Measure.Set.univ : Safe.Region context)).Carrier,
      Measure.Measure.IsProbability
        (((Safe.denoteOn (.fix init skeleton) Measure.Set.univ).get
          (skeleton_safe keeping initSafe)) point).val) :
    Safe (Syntax.Core.Code.promote (.fix init body')) Measure.Set.univ :=
  skeleton_promote keeping initSafe (Safe.promote (skeleton_safe keeping initSafe) fun input => by
    rw [Safe.Meaning.meaning_apply, Safe.meaningOn_eq_get]
    exact mass ⟨input, trivial⟩)

/-- The skeleton terminates where its sampler does: the converse of
`skeleton_terminates`, so T stated at the skeleton and at the sampler are one
premise. Both recursions have equal mass at every environment, because their
bodies keep the projection tests, which hold the pair `(1, 1)`. -/
@[trust_claim] theorem skeleton_mass_of_promote {init : Syntax.Core.Phrase context (.val state)}
    {skeleton : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context)
      (.code .sfin result)}
    {body' : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin (.product result weight)) ::
      context) (.code .sfin (.product result weight))}
    (keeping : KeepingAt projection .root skeleton body') (initSafe : Safe init Measure.Set.univ)
    (promoted : Safe (Syntax.Core.Code.promote (.fix init body')) Measure.Set.univ) :
    ∀ point : (Safe.Region.space (Measure.Set.univ : Safe.Region context)).Carrier,
      Measure.Measure.IsProbability
        (((Safe.denoteOn (.fix init skeleton) Measure.Set.univ).get
          (skeleton_safe keeping initSafe)) point).val := fun point => by
  obtain ⟨reads, reads', keeps⟩ := keeping (everywhere state context).body
    (everywhere state context).body
  have root : ∀ point,
      everywhere state context ((Safe.denoteOn init Measure.Set.univ).get initSafe point,
        point.val) := fun _ => trivial
  have same := Induction.fix_mass (safe := skeleton_safe keeping initSafe)
    (safe' := Safe.promote_body promoted) (related := Same) (initSafe := initSafe)
    (initSafe' := initSafe) (root := root) (root' := root) (reads := reads) (reads' := reads')
    (point := point) (point' := point)
    ⟨Measure.ENNRealMeasurable.constant _ _, rfl⟩
    (Induction.keeps_operator reads reads' keeps fun x x' same => by
      show (x.val.1, x.val.2) = (x'.val.1, x'.val.2)
      rw [show x.val = x'.val from same])
    rfl
  rw [← Safe.meaningOn_eq_get]
  exact ⟨same.trans (Safe.promote_probability promoted point).univ_eq_one⟩

end RePPL.Ch.Meaning.Fix.Skeleton
