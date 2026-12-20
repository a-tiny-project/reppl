module
public import RePPL.Inference.MCMC.Then

public import RePPL.Inference.SMC.Population.Law
public import RePPL.Inference.MCMC.Invariant.Then
public import RePPL.Ch.Meaning.Square.Carries

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.SMC.Population.Move

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad Ch.Meaning.Safe.Meaning
open Ch.Meaning.Square
open MCMC.Invariant.Law (sectionLaw)
open SMC.Population.Law (laneEmpirical weightedPopulationAt sat_weightedPopulationAt_empirical)

variable {context : Ctx} {current next : Ty} {X : Core.Law.QSpace}
  {encode : Hom X (environment context)} {left right : Grade}
  {count size : Nat} [NeZero count] [NeZero size]
  {source : Code context left current} {target : Code context right next}
  {step : Code (.tensor [count] (.product current (.real .nonneg)) :: context) .prob
    (.tensor [size] (.product next (.real .nonneg)))}
  {stepLaw : Core.Law.LawFamily
    (environment (.tensor [count] (.product current (.real .nonneg)) :: context))
    (space (.tensor [size] (.product next (.real .nonneg))))}
  {targetLaw : Core.Law.LawFamily (environment context) (space next)}

@[macro_inline] def advanceAt
    (population : Core.Law.LawAnswer
      (weightedPopulationAt encode current count) source)
    (targetReads : Core.Answer.Sem (Core.Law.churchLawSubject context right next) target targetLaw)
    (stepReads : Core.Answer.Sem (Core.Law.churchLawSubject
      (.tensor [count] (.product current (.real .nonneg)) :: context) .prob
      (.tensor [size] (.product next (.real .nonneg)))) step stepLaw)
    (transition : X.Carrier → Hom (space current) (SFinite.object (space next)))
    (carries : ∀ x, SFinite.bind (population.target (encode x)) (transition x) =
      targetLaw (encode x))
    (square : ∀ x draws, Commutes (laneEmpirical count current) (transition x)
      (sectionLaw stepLaw (encode x)) (laneEmpirical size next) draws) :
    Core.Law.LawAnswer
      (weightedPopulationAt encode next size) target where
  exhibit := .bind population.exhibit step
  holds := by
    obtain ⟨populationSafe, populationReading⟩ := population.realization
    obtain ⟨stepSafe, rfl⟩ := stepReads
    have safe := Safe.bind populationSafe stepSafe
    refine ⟨targetLaw, _, targetReads, ?_, ⟨safe, rfl⟩⟩
    apply (sat_weightedPopulationAt_empirical _ _ _ _ _).mpr
    intro x
    have proper := (sat_weightedPopulationAt_empirical _ _ _ _ _).mp population.satisfaction x
    rw [populationReading] at proper
    dsimp only [Hom.comp_apply] at proper ⊢
    have pasted := Carries.Commutes.under
      (Laws.embed .prob _ (meaning population.exhibit populationSafe (encode x))) (square x)
    rw [proper, carries x] at pasted
    exact (congrArg (fun law => SFinite.bind law (laneEmpirical size next))
      (bind_embed_everywhere population.exhibit step safe populationSafe stepSafe (encode x))).trans
      pasted.symm

@[macro_inline] def preserveAt
    {step : Code (.tensor [count] (.product current (.real .nonneg)) :: context) .prob
      (.tensor [size] (.product current (.real .nonneg)))}
    {stepLaw : Core.Law.LawFamily
      (environment (.tensor [count] (.product current (.real .nonneg)) :: context))
      (space (.tensor [size] (.product current (.real .nonneg))))}
    (population : Core.Law.LawAnswer
      (weightedPopulationAt encode current count) source)
    (stepReads : Core.Answer.Sem (Core.Law.churchLawSubject
      (.tensor [count] (.product current (.real .nonneg)) :: context) .prob
      (.tensor [size] (.product current (.real .nonneg)))) step stepLaw)
    (unbiased : ∀ x draws,
      SFinite.bind (sectionLaw stepLaw (encode x) draws) (laneEmpirical size current) =
        laneEmpirical count current draws) :
    Core.Law.LawAnswer
      (weightedPopulationAt encode current size) source :=
  advanceAt population population.denotation stepReads
    (fun _ => SFinite.unit (space current)) (fun _ => SFinite.bind_unit _)
    (fun x draws => (SFinite.bind_unit _).trans (unbiased x draws).symm)

theorem thenProgram_square {middle : Ty} {middleCount : Nat} [NeZero middleCount]
    {first : Code (.tensor [count] (.product current (.real .nonneg)) :: context) .prob
      (.tensor [middleCount] (.product middle (.real .nonneg)))}
    {second : Code (.tensor [middleCount] (.product middle (.real .nonneg)) :: context) .prob
      (.tensor [size] (.product next (.real .nonneg)))}
    (firstSafe : Safe first Measure.Set.univ) (secondSafe : Safe second Measure.Set.univ)
    (forward : Hom (space current) (SFinite.object (space middle)))
    (rest : Hom (space middle) (SFinite.object (space next)))
    (input : (environment context).Carrier)
    (one : ∀ draws, Commutes (laneEmpirical count current) forward
      (sectionLaw (Hom.comp (Laws.embed .prob _) (meaning first firstSafe)) input)
      (laneEmpirical middleCount middle) draws)
    (two : ∀ draws, Commutes (laneEmpirical middleCount middle) rest
      (sectionLaw (Hom.comp (Laws.embed .prob _) (meaning second secondSafe)) input)
      (laneEmpirical size next) draws) :
    ∀ draws, Commutes (laneEmpirical count current) (Hom.comp (SFinite.extend rest) forward)
      (sectionLaw (Hom.comp (Laws.embed .prob _)
        (meaning (MCMC.Then.thenProgram first second)
          (MCMC.Invariant.Then.thenProgram_safe firstSafe secondSafe))) input)
      (laneEmpirical size next) draws := by
  rw [MCMC.Invariant.Then.sectionLaw_thenProgram firstSafe secondSafe]
  intro draws
  exact Commutes.seq (fun _ => True) (one draws)
    (fun _ _ agree => SFinite.bind_congr rfl fun point => agree point trivial)
    (fun point _ => two point)

end RePPL.Inference.SMC.Population.Move
