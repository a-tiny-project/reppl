module

public import RePPL.Inference.MCMC.Invariant.Law
public import Probability.QuasiBorel.SFinite.Scale

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Invariant.Scale

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding Ch.Meaning
open Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad
open MCMC.Invariant.Law (sectionLaw invariantAt)

theorem scaled_fixed {S : Space.{0, 0} SFinite.realSource} (weight : Real.ENNReal)
    (law : SFinite.Law S) (kernel : Hom S (SFinite.object S))
    (fixed : SFinite.bind law kernel = law) :
    SFinite.bind (SFinite.scale S (weight, law)) kernel = SFinite.scale S (weight, law) :=
  (SFinite.scale_bind weight law kernel).symm.trans
    (congrArg (fun kept => SFinite.scale S (weight, kept)) fixed)

variable {context : Ctx} {current : Ty} {X : Core.Law.QSpace.{0}}
  {encode : Hom X (environment context)}

@[macro_inline] def proportionalAt {grade scaledGrade : Grade} {target : Code context grade current}
    {scaled : Code context scaledGrade current}
    (scaledSafe : Safe target Measure.Set.univ → Safe scaled Measure.Set.univ)
    (proportional : ∀ (targetSafe : Safe target Measure.Set.univ)
      (safe : Safe scaled Measure.Set.univ) (input : (environment context).Carrier),
      ∃ weight : Real.ENNReal,
        Laws.embed scaledGrade (space current) (meaning scaled safe input) =
          SFinite.scale (space current)
            (weight, Laws.embed grade (space current) (meaning target targetSafe input)))
    (next : Core.Law.LawAnswer
      (invariantAt encode current) target) :
    Core.Law.LawAnswer
      (invariantAt encode current) scaled where
  exhibit := next.exhibit
  holds := by
    obtain ⟨_, _, ⟨targetSafe, rfl⟩, satisfied, realized⟩ := next.holds
    refine ⟨_, _, Core.Law.lawDenotation _ (scaledSafe targetSafe), fun x => ?_, realized⟩
    obtain ⟨weight, same⟩ := proportional targetSafe (scaledSafe targetSafe) (encode x)
    exact ((congrArg (fun law => SFinite.bind law _) same).trans
      (scaled_fixed weight _ _ (satisfied x))).trans same.symm

theorem scored_proportional {grade : Grade} {weight : Val context (.real .nonneg)}
    {target : Code context grade current} (weightSafe : Safe weight Measure.Set.univ)
    (targetSafe : Safe target Measure.Set.univ)
    (safe : Safe (Phrase.bind (Phrase.score weight) (target.weaken .unit)) Measure.Set.univ)
    (input : (environment context).Carrier) :
    Laws.embed (Grade.join .sfin grade) (space current)
        (meaning (Phrase.bind (Phrase.score weight) (target.weaken .unit)) safe input) =
      SFinite.scale (space current)
        (Real.ENNReal.finite (meaning weight weightSafe input),
          Laws.embed grade (space current) (meaning target targetSafe input)) := by
  have weakSafe : Safe (target.weaken .unit) Measure.Set.univ := Safe.rename target _ targetSafe
  refine (bind_embed_everywhere (Phrase.score weight) (target.weaken .unit) safe
    (Safe.score weightSafe) weakSafe input).trans ?_
  have scoreLaw :
      Laws.embed .sfin (space .unit)
          (meaning (Phrase.score weight) (Safe.score weightSafe) input) =
        SFinite.scale (space .unit)
          (Real.ENNReal.finite (meaning weight weightSafe input),
            SFinite.pure (space .unit) ()) := by
    rw [Safe.Rules.score_apply weight _ weightSafe input, Space.Primitive.scoreValue_apply]
    exact (SFinite.scale_pure (space := space .unit)
      (Real.ENNReal.finite (meaning weight weightSafe input)) ()).symm
  refine (congrArg (fun law => SFinite.bind law _) scoreLaw).trans ?_
  rw [← SFinite.scale_bind, SFinite.pure_bind]
  exact congrArg
    (fun law => SFinite.scale (space current)
      (Real.ENNReal.finite (meaning weight weightSafe input), law))
    (congrArg (Laws.embed grade (space current))
      (rename_at target targetSafe (Renaming.weaken .unit) weakSafe
        (((), input) : (environment (.unit :: context)).Carrier) input fun _ => rfl))

@[macro_inline] def scoredAt {grade : Grade} {weight : Val context (.real .nonneg)}
    {target : Code context grade current} (weightSafe : Safe weight Measure.Set.univ)
    (next : Core.Law.LawAnswer
      (invariantAt encode current) target) :
    Core.Law.LawAnswer
      (invariantAt encode current)
      (Phrase.bind (Phrase.score weight) (target.weaken .unit)) :=
  proportionalAt
    (fun targetSafe => Safe.bind (Safe.score weightSafe) (Safe.rename target _ targetSafe))
    (fun targetSafe safe input => ⟨_, scored_proportional weightSafe targetSafe safe input⟩) next

end RePPL.Inference.MCMC.Invariant.Scale
