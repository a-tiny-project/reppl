module
public import RePPL.Inference.SMC.Forms.Population

public import RePPL.Inference.SMC.Population.Step
public import RePPL.Inference.MCMC.Invariant.Bind

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.SMC.Population.Map

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad Ch.Meaning.Safe.Meaning
open Ch.Meaning.Square
open SMC.Forms.Population (populationTy lanewiseProgram laneValueSubstitution laneValueSubstitution_safe)
open MCMC.Invariant.Law (sectionLaw)
open MCMC.Invariant.Bind (ret_law)

variable {context : Ctx} {current next : Ty} (count : Nat)
  {value : Val (current :: context) next} (valueSafe : Safe value Measure.Set.univ)

noncomputable def valueAt (input : (environment context).Carrier) :
    Hom (space current) (space next) :=
  Hom.comp (meaning value valueSafe)
    (Space.pair (Hom.identity _) (Hom.constant _ _ input))

include valueSafe in
theorem lanewise_safe : Safe (lanewiseProgram count value) Measure.Set.univ :=
  Safe.ret (Safe.tabulate (Safe.pair
    (Safe.subst value (laneValueSubstitution count) (laneValueSubstitution_safe count) valueSafe)
    (Safe.projectSecond (Safe.tensorIndex (Safe.var _) (Safe.var _)))))

theorem lanewise_meaning (input : (environment context).Carrier)
    (draws : (space (populationTy count current)).Carrier) :
    Law.lanes count next
        (meaning (Phrase.tabulate (.pair (value.subst (laneValueSubstitution count))
          (.projectSecond (.tensorIndex (.var (.tail .head)) (.var .head)))))
          (Safe.tabulate (Safe.pair
            (Safe.subst value _ (laneValueSubstitution_safe count) valueSafe)
            (Safe.projectSecond (Safe.tensorIndex (Safe.var _) (Safe.var _))))) (draws, input)) =
      SFinite.populationMap (valueAt valueSafe input) count (Law.lanes count current draws) := by
  funext lane
  rw [Law.lanes_apply, Safe.Values.tabulate_apply _ _ (Safe.pair
    (Safe.subst value _ (laneValueSubstitution_safe count) valueSafe)
    (Safe.projectSecond (Safe.tensorIndex (Safe.var _) (Safe.var _))))]
  rw [Safe.Rules.pair_apply _ _ _
    (Safe.subst value _ (laneValueSubstitution_safe count) valueSafe)
    (Safe.projectSecond (Safe.tensorIndex (Safe.var _) (Safe.var _)))]
  apply Prod.ext
  · change meaning (value.subst (laneValueSubstitution count)) _ ((lane, ()), draws, input) =
      meaning value valueSafe ((draws (lane, ())).1, input)
    apply subst_at value valueSafe (laneValueSubstitution count) (laneValueSubstitution_safe count)
    intro ty boundVar
    cases boundVar with
    | head =>
        erw [Safe.Rules.projectFirst_apply _ _ (Safe.tensorIndex (Safe.var _) (Safe.var _)),
          Safe.Rules.tensorIndex_apply _ _ _ (Safe.var _) (Safe.var _),
          Safe.Values.var_apply, Safe.Values.var_apply]
        rfl
    | tail boundVar =>
        exact Safe.Values.var_apply _ _ _
  · rw [Safe.Rules.projectSecond_apply _ _ (Safe.tensorIndex (Safe.var _) (Safe.var _)),
      Safe.Rules.tensorIndex_apply _ _ _ (Safe.var _) (Safe.var _),
      Safe.Values.var_apply, Safe.Values.var_apply]
    rfl

variable [NeZero count]

theorem lanewise_square (input : (environment context).Carrier)
    (draws : (space (populationTy count current)).Carrier) :
    Commutes (Law.laneEmpirical count current)
      (Hom.comp (SFinite.unit _) (valueAt valueSafe input))
      (sectionLaw (Hom.comp (Laws.embed .prob _) (meaning (lanewiseProgram count value)
        (lanewise_safe count valueSafe))) input)
      (Law.laneEmpirical count next) draws := by
  unfold Commutes
  change SFinite.map (valueAt valueSafe input) (Law.laneEmpirical count current draws) =
    SFinite.bind (Laws.embed .prob _ (meaning (lanewiseProgram count value)
      (lanewise_safe count valueSafe) (draws, input))) (Law.laneEmpirical count next)
  unfold lanewiseProgram
  erw [ret_law (Safe.tabulate (Safe.pair
    (Safe.subst value _ (laneValueSubstitution_safe count) valueSafe)
    (Safe.projectSecond (Safe.tensorIndex (Safe.var _) (Safe.var _))))), SFinite.pure_bind]
  change _ = SFinite.empirical _ count (Nat.pos_of_neZero count) (Law.lanes count next _)
  rw [lanewise_meaning, SFinite.empirical_populationMap]
  rfl

/-- A value read on every lane, with the lane's weight kept, is a population
step for the kernel that returns it. -/
@[macro_inline] def stepAt {X : Core.Law.QSpace} {encode : Hom X (environment context)} :
    Step.StepAnswer encode count count (Phrase.ret value : Code (current :: context) .prob next) where
  exhibit := lanewiseProgram count value
  holds := by
    refine ⟨_, _, ⟨Safe.ret valueSafe, rfl⟩, fun x draws => ?_,
      ⟨lanewise_safe count valueSafe, rfl⟩⟩
    have same : Hom.comp (SFinite.unit _) (valueAt valueSafe (encode x)) =
        sectionLaw (Hom.comp (Laws.embed .prob _) (meaning (Phrase.ret value) (Safe.ret valueSafe)))
          (encode x) :=
      Hom.ext fun arrived => (ret_law valueSafe (Safe.ret valueSafe) (arrived, encode x)).symm
    exact same ▸ lanewise_square count valueSafe (encode x) draws

/-- A population for a source answers the source followed by a value: the
population, then the value's step. -/
@[macro_inline] def mapAt {X : Core.Law.QSpace} {encode : Hom X (environment context)}
    {grade : Grade} {source : Code context grade current}
    (population : Core.Law.LawAnswer
      (Law.weightedPopulationAt encode current count) source) :
    Core.Law.LawAnswer
      (Law.weightedPopulationAt encode next count) (.bind source (.ret value)) :=
  Step.advance population (stepAt count valueSafe)

end RePPL.Inference.SMC.Population.Map
