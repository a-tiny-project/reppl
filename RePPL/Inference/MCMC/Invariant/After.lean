module

public import RePPL.Inference.MCMC.Invariant.Bind
public import RePPL.Inference.MCMC.Invariant.Scale

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Invariant.After

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding Ch.Meaning
open Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad
open MCMC.Invariant.Law (sectionLaw invariantAt)
open MCMC.Invariant.Bind (swapFront)
open MCMC.Invariant.Scale (scaled_fixed)
open Weighted.Law (extendEncoding)

variable {context : Ctx} {held current : Ty}

def afterStep (point : Code context .prob held)
    (step : Code (current :: held :: context) .prob current) :
    Code (current :: context) .prob current :=
  ch% current ⊢ do
    let held ← point
    step.rename swapFront

variable {point : Code context .prob held} {step : Code (current :: held :: context) .prob current}

theorem afterStep_safe (pointSafe : Safe point Measure.Set.univ)
    (stepSafe : Safe step Measure.Set.univ) : Safe (afterStep point step) Measure.Set.univ :=
  Safe.bind (Safe.rename point _ pointSafe) (Safe.rename step _ stepSafe)

theorem afterStep_apply (pointSafe : Safe point Measure.Set.univ)
    (stepSafe : Safe step Measure.Set.univ) (safe : Safe (afterStep point step) Measure.Set.univ)
    (input : (environment context).Carrier) (value : (space current).Carrier)
    (at_ : (space held).Carrier)
    (lands : Laws.embed .prob (space held) (meaning point pointSafe input) =
      SFinite.pure (space held) at_) :
    Laws.embed .prob (space current) (meaning (afterStep point step) safe (value, input)) =
      Laws.embed .prob (space current) (meaning step stepSafe (value, at_, input)) := by
  have weakSafe : Safe (point.weaken current) Measure.Set.univ := Safe.rename point _ pointSafe
  have movedSafe : Safe (step.rename swapFront) Measure.Set.univ := Safe.rename step _ stepSafe
  refine (bind_embed_everywhere (point.weaken current) (step.rename swapFront) safe weakSafe
    movedSafe ((value, input) : (environment (current :: context)).Carrier)).trans ?_
  have pointLaw :
      Laws.embed .prob (space held)
          (meaning (point.weaken current) weakSafe
            ((value, input) : (environment (current :: context)).Carrier)) =
        SFinite.pure (space held) at_ :=
    (congrArg (Laws.embed .prob (space held))
      (rename_at point pointSafe (Renaming.weaken current) weakSafe
        ((value, input) : (environment (current :: context)).Carrier) input fun _ => rfl)).trans
      lands
  refine (congrArg (fun law => SFinite.bind law _) pointLaw).trans ?_
  refine (SFinite.pure_bind _ _).trans ?_
  exact congrArg (Laws.embed .prob (space current))
    (rename_at step stepSafe swapFront movedSafe
      ((at_, value, input) : (environment (held :: current :: context)).Carrier)
      ((value, at_, input) : (environment (current :: held :: context)).Carrier)
      (fun boundVar => by
        cases boundVar with
        | head => rfl
        | tail rest =>
          cases rest with
          | head => rfl
          | tail _ => rfl))

variable {X : Core.Law.QSpace.{0}} {encode : Hom X (environment context)}

/-- **After a point.** A bind `x ← source; body` whose first step is a
weighted point mass, matched by the probability program `point`, has an
invariant transition when its body has one at that point. The transition
reruns `point` and then the body's step. It holds at any encoding. -/
@[macro_inline] def afterAt {left right : Grade} {source : Code context left held}
    {body : Code (held :: context) right current}
    (sourceSafe : Safe source Measure.Set.univ) (pointSafe : Safe point Measure.Set.univ)
    (weighted : ∀ input : (environment context).Carrier,
      ∃ (weight : Real.ENNReal) (at_ : (space held).Carrier),
        Laws.embed left (space held) (meaning source sourceSafe input) =
            SFinite.scale (space held) (weight, SFinite.pure (space held) at_) ∧
          Laws.embed .prob (space held) (meaning point pointSafe input) =
            SFinite.pure (space held) at_)
    (next : Core.Law.LawAnswer
      (invariantAt (extendEncoding held encode) current) body) :
    Core.Law.LawAnswer
      (invariantAt encode current) (.bind source body) where
  exhibit := afterStep point next.exhibit
  holds := by
    obtain ⟨_, _, ⟨bodySafe, rfl⟩, nextSatisfied, ⟨stepSafe, rfl⟩⟩ := next.holds
    refine ⟨_, _, Core.Law.lawDenotation _ (Safe.bind sourceSafe bodySafe), fun x => ?_,
      ⟨afterStep_safe pointSafe stepSafe, rfl⟩⟩
    obtain ⟨weight, at_, sourceLaw, pointLaw⟩ := weighted (encode x)
    have target :
        Laws.embed (Grade.join left right) (space current)
            (meaning (Phrase.bind source body) (Safe.bind sourceSafe bodySafe) (encode x)) =
          SFinite.scale (space current)
            (weight, Laws.embed right (space current) (meaning body bodySafe (at_, encode x))) := by
      refine (bind_embed_everywhere source body (Safe.bind sourceSafe bodySafe) sourceSafe
        bodySafe (encode x)).trans ?_
      refine (congrArg (fun law => SFinite.bind law _) sourceLaw).trans ?_
      rw [← SFinite.scale_bind, SFinite.pure_bind]
      rfl
    have held := nextSatisfied (at_, x)
    refine ((congrArg (fun law => SFinite.bind law _) target).trans ?_).trans target.symm
    refine scaled_fixed weight _ _ ?_
    refine (SFinite.bind_congr rfl fun value => ?_).trans held
    exact afterStep_apply pointSafe stepSafe (afterStep_safe pointSafe stepSafe) (encode x) value
      at_ pointLaw

end RePPL.Inference.MCMC.Invariant.After
