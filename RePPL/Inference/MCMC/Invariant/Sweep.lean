module

public import RePPL.Api
public import RePPL.Inference.MCMC.Invariant.Bind
public import RePPL.Ch.Meaning.Fold.Rule

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Invariant.Sweep

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding Ch.Meaning
open Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad
open MCMC.Invariant.Law (sectionLaw invariantAt)
open MCMC.Invariant.Bind (ret_law)
open Weighted.Law (extendEncoding)
open Ch.Meaning.FirstOrder.Fold (kernel)

universe a

theorem kernel_fixed {S : Space.{0, 0} SFinite.realSource} {α : Type a} (law : SFinite.Law S)
    (step : α → Hom S (SFinite.object S))
    (fixed : ∀ item, SFinite.bind law (step item) = law) (items : List α) :
    SFinite.bind law (kernel step items) = law := by
  induction items with
  | nil => exact SFinite.bind_unit law
  | cons item items holds =>
      exact ((SFinite.bind_assoc law (step item) (kernel step items)).symm.trans
        (congrArg (fun before => SFinite.bind before (kernel step items)) (fixed item))).trans holds

section Programs

variable {context : Ctx} {current index : Ty}

def sweepPlace : Renaming (current :: index :: context) (index :: current :: current :: context)
  | _, .head => .tail .head
  | _, .tail .head => .head
  | _, .tail (.tail boundVar) => .tail (.tail (.tail boundVar))

def sweepProgram (step : Code (current :: index :: context) .prob current)
    (positions : Val context (.list index)) : Code (current :: context) .prob current :=
  let update := step.rename sweepPlace
  ch% start ⊢ Code.foldM (pure start) update positions

variable {step : Code (current :: index :: context) .prob current}
  {positions : Val context (.list index)}

theorem sweepProgram_safe (stepSafe : Safe step Measure.Set.univ)
    (positionsSafe : Safe positions Measure.Set.univ) :
    Safe (sweepProgram step positions) Measure.Set.univ :=
  Ch.Meaning.Fold.Rule.Fold.foldM_safe (Safe.ret (Safe.var _)) (Safe.rename step _ stepSafe)
    (Safe.rename positions _ positionsSafe)

theorem sectionLaw_sweepProgram (stepSafe : Safe step Measure.Set.univ)
    (positionsSafe : Safe positions Measure.Set.univ)
    (safe : Safe (sweepProgram step positions) Measure.Set.univ)
    (input : (environment context).Carrier) :
    sectionLaw
        (Hom.comp (Laws.embed .prob (space current)) (meaning (sweepProgram step positions) safe))
        input =
      kernel
        (fun position : (space index).Carrier =>
          sectionLaw (Hom.comp (Laws.embed .prob (space current)) (meaning step stepSafe))
            ((position, input) : (environment (index :: context)).Carrier))
        (Ch.Meaning.FirstOrder.List.decode (meaning positions positionsSafe input)) := by
  refine Hom.ext fun point => ?_
  have startSafe : Safe (Phrase.ret (.var .head) : Code (current :: context) .prob current)
      Measure.Set.univ := Safe.ret (Safe.var _)
  have placedSafe : Safe
      (step.rename (sweepPlace (context := context) (current := current) (index := index)))
      Measure.Set.univ := Safe.rename step _ stepSafe
  have weakSafe : Safe (positions.weaken current) Measure.Set.univ :=
    Safe.rename positions _ positionsSafe
  have steps :
      Ch.Meaning.Fold.Rule.Fold.stepKernel
          (step.rename (sweepPlace (context := context) (current := current) (index := index)))
          placedSafe ((point, input) : (environment (current :: context)).Carrier) =
        fun position : (space index).Carrier =>
          sectionLaw (Hom.comp (Laws.embed .prob (space current)) (meaning step stepSafe))
            ((position, input) : (environment (index :: context)).Carrier) := by
    funext position
    refine Hom.ext fun held => ?_
    exact congrArg (Laws.embed .prob (space current))
      (rename_at step stepSafe sweepPlace placedSafe
        ((position, held, point, input) :
          (environment (index :: current :: current :: context)).Carrier)
        ((held, position, input) : (environment (current :: index :: context)).Carrier)
        (fun boundVar => by
          cases boundVar with
          | head => rfl
          | tail rest =>
            cases rest with
            | head => rfl
            | tail _ => rfl))
  have started :
      Laws.embed .prob (space current)
          (meaning (Phrase.ret (.var .head) : Code (current :: context) .prob current) startSafe
            (point, input)) =
        SFinite.pure (space current) point :=
    (ret_law (Safe.var _) startSafe (point, input)).trans
      (congrArg (SFinite.pure (space current))
        ((Safe.Values.var_apply (context := current :: context) Var.head (Safe.var _)
          (point, input)).trans rfl))
  have listed : meaning (positions.weaken current) weakSafe (point, input) =
      meaning positions positionsSafe input :=
    rename_at positions positionsSafe (Renaming.weaken current) weakSafe (point, input) input
      fun _ => rfl
  refine (Ch.Meaning.Fold.Rule.foldM_embed _ _ _ safe startSafe placedSafe weakSafe
    (point, input)).trans ?_
  rw [started, SFinite.pure_bind, listed]
  exact congrArg
    (fun kernels : (space index).Carrier → Hom (space current) (SFinite.object (space current)) =>
      kernel kernels (Ch.Meaning.FirstOrder.List.decode (meaning positions positionsSafe input))
        point)
    steps

end Programs

section Answers

variable {context : Ctx} {current index : Ty} {X : Core.Law.QSpace}
  {encode : Hom X (environment context)}

/-- Dynamic coordinate-sweep rule (`InvariantSampler target`): folds a
position-indexed invariant transition `step` over a runtime list of indices
`positions : Val context (.list index)`, updating the state once per position
while leaving `target`'s unnormalized `Measure` law invariant.

Requires global safety of `target` and `positions` plus one index-parameterized
`InvariantSampler (target.weaken index)` premise holding at every index value
(at any parameter encoding, with no first-order restriction on `current` or
`index`).

Surface usage inside `request k : InvariantSampler model := by`:
`apply_rule sweepAt (positions := myPositions) (step := ...)` for Gibbs or
componentwise-MH sweeps over variable-length index lists. -/
@[api rules, macro_inline] def sweepAt {grade : Grade} {target : Code context grade current}
    {positions : Val context (.list index)} (targetSafe : Safe target Measure.Set.univ)
    (positionsSafe : Safe positions Measure.Set.univ)
    (step : Core.Law.LawAnswer
      (invariantAt (extendEncoding index encode) current) (target.weaken index)) :
    Core.Law.LawAnswer (invariantAt encode current)
      target where
  exhibit := sweepProgram step.exhibit positions
  holds := by
    obtain ⟨_, _, ⟨weakSafe, rfl⟩, stepSatisfied, ⟨stepSafe, rfl⟩⟩ := step.holds
    refine ⟨_, _, Core.Law.lawDenotation _ targetSafe, fun x => ?_,
      ⟨sweepProgram_safe stepSafe positionsSafe, rfl⟩⟩
    let input := encode x
    have same : ∀ position : (space index).Carrier,
        Laws.embed grade (space current)
            (meaning (target.weaken index) weakSafe (position, input)) =
          Laws.embed grade (space current) (meaning target targetSafe input) := fun position =>
      congrArg (Laws.embed grade (space current))
        (rename_at target targetSafe (Renaming.weaken index) weakSafe (position, input) input
          fun _ => rfl)
    have fixed : ∀ position : (space index).Carrier,
        SFinite.bind (Laws.embed grade (space current) (meaning target targetSafe input))
            (sectionLaw
              (Hom.comp (Laws.embed .prob (space current)) (meaning step.exhibit stepSafe))
              ((position, input) : (environment (index :: context)).Carrier)) =
          Laws.embed grade (space current) (meaning target targetSafe input) := fun position => by
      have held := stepSatisfied (position, x)
      rw [← same position]
      exact held
    exact (congrArg
      (SFinite.bind (Laws.embed grade (space current) (meaning target targetSafe input)))
      (sectionLaw_sweepProgram stepSafe positionsSafe
        (sweepProgram_safe stepSafe positionsSafe) input)).trans
      (kernel_fixed (Laws.embed grade (space current) (meaning target targetSafe input))
        (fun position : (space index).Carrier =>
          sectionLaw
            (Hom.comp (Laws.embed .prob (space current)) (meaning step.exhibit stepSafe))
            ((position, input) : (environment (index :: context)).Carrier))
        fixed (Ch.Meaning.FirstOrder.List.decode (meaning positions positionsSafe input)))

end Answers

end RePPL.Inference.MCMC.Invariant.Sweep
