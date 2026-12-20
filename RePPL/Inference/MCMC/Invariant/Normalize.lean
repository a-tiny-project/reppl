module

public import RePPL.Inference.MCMC.Invariant.Bind
public import Probability.QuasiBorel.SFinite.Probability.Normalize

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Invariant.Normalize

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding Ch.Meaning
open Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad
open MCMC.Invariant.Law (sectionLaw invariantAt)
open MCMC.Invariant.Bind (ret_law)

section Laws

variable {D S : Space.{0, 0} SFinite.realSource}

theorem normalized_fixed (family : Hom D (SFinite.object S)) (index : D.Carrier)
    (law : SFinite.Law S) (same : family index = law) (step : Hom S (SFinite.object S))
    (reads : ∀ point, step point =
      Sum.elim (fun normalized => SFinite.ofProbability normalized) (fun _ => SFinite.pure S point)
        (SFinite.normalizeTotal family index)) :
    SFinite.bind law step = law := by
  subst same
  by_cases ready : Probability.Measure.Measure.IsNormalizable (family index).val
  · obtain ⟨normalized, found, value⟩ := SFinite.normalizeTotal_normalizable family index ready
    have constant : step =
        Hom.constant S (SFinite.object S) (SFinite.ofProbability normalized) :=
      Hom.ext fun point => by
        rw [reads point, found]
        rfl
    rw [constant, SFinite.bind_const]
    apply SFinite.Law.ext
    rw [SFinite.scale_val, SFinite.ofProbability_val, value]
    exact Probability.Measure.Measure.smul_normalize (family index).val ready
  · have outside : SFinite.normalizeTotal family index = _ :=
      Hom.cases_outside (SFinite.normalizable_measurable family) _ _ index fun member =>
        ready ((SFinite.normalizable_iff family index).mp member)
    have stays : step = SFinite.unit S :=
      Hom.ext fun point => by
        rw [reads point, outside]
        rfl
    rw [stays]
    exact SFinite.bind_unit _

end Laws

section Programs

variable {context : Ctx} {current : Ty}

def normalizedStep (target : Code context .sfin current) : Code (current :: context) .prob current :=
  ch% current ⊢ do
    let result ← normalizeTotal target
    match result with
    | inl draw => force draw
    | inr _ => pure current

variable {target : Code context .sfin current}

theorem branches_safe :
    Safe
      (Phrase.sumCases (grade := .prob)
        (.var .head : Val (Normalized current :: current :: context) (Normalized current))
        (Phrase.force (.var .head)) (Phrase.ret (.var (.tail (.tail .head)))))
      Measure.Set.univ :=
  Safe.sumCases (Safe.var _)
    (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.force (Safe.var _)))
    (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.ret (Safe.var _)))

theorem normalizedStep_safe (targetSafe : Safe target Measure.Set.univ) :
    Safe (normalizedStep target) Measure.Set.univ :=
  Safe.bind (Safe.normalizeTotal (Safe.rename _ _ targetSafe)) branches_safe

theorem normalizedStep_apply (targetSafe : Safe target Measure.Set.univ)
    (safe : Safe (normalizedStep target) Measure.Set.univ)
    (input : (environment context).Carrier) (point : (space current).Carrier) :
    Laws.embed .prob (space current) (meaning (normalizedStep target) safe (point, input)) =
      Sum.elim (fun normalized => SFinite.ofProbability normalized)
        (fun _ => SFinite.pure (space current) point)
        (SFinite.normalizeTotal (meaning target targetSafe) input) := by
  have weakSafe : Safe (target.weaken current) Measure.Set.univ := Safe.rename _ _ targetSafe
  have normalSafe : Safe (Code.normalizeTotal (target.weaken current)) Measure.Set.univ :=
    Safe.normalizeTotal weakSafe
  have forceSafe : Safe
      (Phrase.force (.var .head) :
        Code (.thunk .prob current :: Normalized current :: current :: context) .prob current)
      Measure.Set.univ := Safe.force (Safe.var _)
  have staySafe : Safe
      (Phrase.ret (.var (.tail (.tail .head))) :
        Code (.sum .unit .unit :: Normalized current :: current :: context) .prob current)
      Measure.Set.univ := Safe.ret (Safe.var _)
  refine (bind_embed_everywhere _ _ safe normalSafe branches_safe (point, input)).trans ?_
  have same : Safe.meaningOn (target.weaken current) Measure.Set.univ weakSafe
      ⟨(point, input), trivial⟩ = meaning target targetSafe input :=
    (meaning_apply _ weakSafe (point, input)).symm.trans
      (rename_at target targetSafe (Renaming.weaken current) weakSafe (point, input) input
        fun _ => rfl)
  have classed : meaning (Code.normalizeTotal (target.weaken current)) normalSafe (point, input) =
      Laws.unit .prob _
        (Safe.normalizedValue current (SFinite.normalizeTotal (meaning target targetSafe) input)) :=
    ((meaning_apply _ normalSafe (point, input)).trans
      (Safe.normalizeTotal_apply _ normalSafe weakSafe ⟨(point, input), trivial⟩)).trans
      (congrArg (fun found => Laws.unit .prob _ (Safe.normalizedValue current found))
        (SFinite.normalizeTotal_congr_at _ _ same))
  rw [classed, Ch.Meaning.Space.Laws.embed_unit]
  refine (SFinite.pure_bind _ _).trans ?_
  show Laws.embed .prob (space current)
      (meaning _ (branches_safe (context := context) (current := current))
        (Safe.normalizedValue current (SFinite.normalizeTotal (meaning target targetSafe) input),
          point, input)) = _
  rw [sumCases_everywhere _ _ _ branches_safe (Safe.var _) forceSafe staySafe,
    Ch.Meaning.Space.Operations.sumCases_apply, Safe.Values.var_apply]
  cases SFinite.normalizeTotal (meaning target targetSafe) input with
  | inl normalized =>
      show Laws.embed .prob (space current)
          (meaning (Phrase.force (.var .head)) forceSafe (normalized, _, point, input)) =
        SFinite.ofProbability normalized
      rw [Safe.Values.force_apply _ forceSafe (Safe.var _), Safe.Values.var_apply]
      rfl
  | inr class_ =>
      show Laws.embed .prob (space current)
          (meaning (Phrase.ret (.var (.tail (.tail .head)))) staySafe (_, _, point, input)) =
        SFinite.pure (space current) point
      rw [ret_law (Safe.var _) staySafe, Safe.Values.var_apply]
      rfl

end Programs

section Answers

variable {context : Ctx} {current : Ty} {X : Core.Law.QSpace}
  {encode : Hom X (environment context)}

/-- **Normalized.** An s-finite target has an invariant transition: draw from
the target rescaled to mass one where it is normalizable, and stay otherwise.
It asks only that the target is safe, and holds at any encoding. -/
@[macro_inline] def normalizedAt {target : Code context .sfin current}
    (targetSafe : Safe target Measure.Set.univ) :
    Core.Law.LawAnswer (invariantAt encode current)
      target where
  exhibit := normalizedStep target
  holds := by
    refine ⟨_, _, Core.Law.lawDenotation _ targetSafe, fun x => ?_,
      ⟨normalizedStep_safe targetSafe, rfl⟩⟩
    exact normalized_fixed (meaning target targetSafe) (encode x) _ rfl _ fun point =>
      normalizedStep_apply targetSafe (normalizedStep_safe targetSafe) (encode x) point

end Answers

end RePPL.Inference.MCMC.Invariant.Normalize
