module
public import RePPL.Distributions.Categorical.Law
public import RePPL.Inference.SMC.Forms.Population

public import RePPL.Inference.SMC.Population.Law
public import RePPL.Inference.MCMC.Invariant.Bind

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.SMC.Population.Pick

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad Ch.Meaning.Safe.Meaning
open SMC.Forms.Population
open MCMC.Invariant.Law (sectionLaw)
open MCMC.Invariant.Bind (ret_law)

variable {context : Ctx} {result : Ty} (count : Nat) [NeZero count]

theorem uniform_safe :
    Safe (uniformLane (context := context) (ty := result) count) Measure.Set.univ :=
  Distributions.Categorical.Law.code_safe (Safe.tabulate (Safe.literal _ _))

theorem pick_safe : Safe (pickProgram (context := context) (ty := result) count) Measure.Set.univ :=
  Safe.bind (uniform_safe count) (Safe.ret (Safe.tensorIndex (Safe.var _) (Safe.var _)))

theorem uniform_meaning (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier) :
    meaning (uniformLane count) (uniform_safe count) (draws, input) =
      Space.Primitive.categoricalValue count (Hom.constant (space (.index [count])) (space (.real .nonneg)) Real.NNReal.one) := by
  unfold uniformLane
  erw [Distributions.Categorical.Law.code_law _ (Safe.tabulate (Safe.literal _ _)) _]
  apply congrArg (Space.Primitive.categoricalValue count)
  apply Hom.ext
  intro lane
  rw [Safe.Values.tabulate_apply _ _ (Safe.literal _ _), Safe.Rules.literal_apply]
  exact Real.NNReal.ofRat_one

private theorem uniform_measure :
    (Probability.StandardBorel.toGiry (Ch.Syntax.FirstOrder.index [count]).standardBorel
      (Space.Primitive.categoricalValue count (Hom.constant (space (.index [count])) (space (.real .nonneg)) Real.NNReal.one))).val =
      Measure.Measure.smul (Real.ENNReal.finite (churchLanes count).share)
        (Measure.Measure.listSum ((churchLanes count).list.map
          (Measure.Measure.dirac (Measure.Space.discrete (Shape.Index [count]))))) := by
  have law := uniformLane_apply count Ch.Carrier.Space.FirstOrderContext.nil
    Ch.Syntax.FirstOrder.unit () (fun _ => ((), Real.NNReal.one))
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_apply] at law
  change (Probability.StandardBorel.toGiry _
    (Probability.map (Hom.identity _)
      (meaning (uniformLane count)
        (uniformLaneFirstOrder count Ch.Carrier.Space.FirstOrderContext.nil Ch.Syntax.FirstOrder.unit).safe
        ((Hom.constant _ _ ((), Real.NNReal.one)), ())))).val = _ at law
  rw [Probability.map_id, uniform_meaning] at law
  exact law

omit [NeZero count] in
private theorem enumerate_fin :
    Shape.enumerate [count] = (List.finRange count).map fun lane =>
      ((lane, ()) : Shape.Index [count]) := by
  simp only [Shape.enumerate, List.map_cons, List.map_nil]
  induction List.finRange count with
  | nil => rfl
  | cons _ _ rest =>
      simp only [List.flatMap_cons, List.map_cons, List.singleton_append]
      exact congrArg _ rest

private theorem share_fin :
    (churchLanes count).share = (SFinite.lanes count (Nat.pos_of_neZero count)).share := by
  have counts := (Probability.Inference.count_bijection (Probability.Inference.Lanes.fin count)
    (churchLanes count) (laneIndex count)).2
  unfold Probability.Inference.Lanes.share
  simp only [counts]
  rfl

theorem uniform_integral (test : (space (.index [count])).Carrier → Real.ENNReal) :
    Measure.lintegral
        (SFinite.ofProbability (Space.Primitive.categoricalValue count
          (Hom.constant (space (.index [count])) (space (.real .nonneg)) Real.NNReal.one))).val test =
      Real.ENNReal.mul (Real.ENNReal.finite (SFinite.lanes count (Nat.pos_of_neZero count)).share)
        (Real.ENNReal.additiveLaws.listSum ((List.finRange count).map fun lane => test (lane, ()))) := by
  have measurable : Measure.ENNRealMeasurable (Measure.Space.discrete (Shape.Index [count])) test :=
    Measure.ENNRealMeasurable.from_discrete _
  have mapped := Measure.lintegral_map
    (SFinite.ofProbability (Space.Primitive.categoricalValue count
      (Hom.constant (space (.index [count])) (space (.real .nonneg)) Real.NNReal.one))).val (fun value => value)
    (Probability.StandardBorel.forward_measurable (Ch.Syntax.FirstOrder.index [count]).standardBorel) measurable
  rw [← mapped]
  change Measure.lintegral
    (Probability.StandardBorel.toGiry (Ch.Syntax.FirstOrder.index [count]).standardBorel
      (Space.Primitive.categoricalValue count (Hom.constant (space (.index [count])) (space (.real .nonneg)) Real.NNReal.one))).val test = _
  rw [uniform_measure, Measure.lintegral_smul_measure, Measure.lintegral_listSum, List.map_map]
  rw [share_fin]
  rw [show (churchLanes count).list = Shape.enumerate [count] from rfl,
    enumerate_fin, List.map_map]
  apply congrArg (Real.ENNReal.mul _)
  apply congrArg Real.ENNReal.additiveLaws.listSum
  apply List.map_congr_left
  intro lane _
  exact Measure.lintegral_dirac _ _ measurable

theorem pick_bind (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier) :
    Laws.embed .prob (space (.product result (.real .nonneg)))
        (meaning (pickProgram count) (pick_safe count) (draws, input)) =
      SFinite.bind (SFinite.ofProbability (Space.Primitive.categoricalValue count
        (Hom.constant (space (.index [count])) (space (.real .nonneg)) Real.NNReal.one)))
        (Hom.comp (SFinite.unit _) draws) := by
  unfold pickProgram
  erw [bind_embed_everywhere _ _ (pick_safe count) (uniform_safe count)
    (Safe.ret (Safe.tensorIndex (Safe.var _) (Safe.var _))), uniform_meaning]
  apply SFinite.bind_congr rfl
  intro index
  erw [ret_law (Safe.tensorIndex (Safe.var _) (Safe.var _))]
  rw [Safe.Rules.tensorIndex_apply _ _ _ (Safe.var _) (Safe.var _),
    Safe.Values.var_apply, Safe.Values.var_apply]
  rfl

theorem pick_law (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier) :
    Laws.embed .prob (space (.product result (.real .nonneg)))
        (meaning (pickProgram count) (pick_safe count) (draws, input)) =
      SFinite.uniformLanes (space result) count (Nat.pos_of_neZero count)
        (Law.lanes count result draws) := by
  rw [pick_bind]
  apply SFinite.Law.ext
  apply Measure.Measure.ext
  intro region measurable
  let test := Measure.ennrealIndicator region fun _ => Real.ENNReal.one
  have testMeasurable : Measure.ENNRealMeasurable
      (space (.product result (.real .nonneg))).toMeasurable test :=
    Measure.ENNRealMeasurable.indicator @measurable (Measure.ENNRealMeasurable.constant _ _)
  rw [Measure.apply_eq_lintegral_indicator _ @measurable,
    Measure.apply_eq_lintegral_indicator _ @measurable]
  change Measure.lintegral _ test = Measure.lintegral _ test
  rw [SFinite.bind_val, Measure.Measure.lintegral_bind _ _ testMeasurable]
  have each : ∀ index, Measure.lintegral
      ((Hom.comp (SFinite.unit _) draws) index).val test = test (draws index) :=
    fun index => Measure.lintegral_dirac _ _ testMeasurable
  simp only [SFinite.toKernel_apply, each]
  rw [uniform_integral]
  change _ = Measure.lintegral (SFinite.laneAverage count (Nat.pos_of_neZero count) _ _).val _
  rw [SFinite.lintegral_laneAverage]
  apply congrArg (Real.ENNReal.mul _)
  apply congrArg Real.ENNReal.additiveLaws.listSum
  apply List.map_congr_left
  intro lane _
  exact (Measure.lintegral_dirac _ _ testMeasurable).symm

@[macro_inline] def pickAt {X : Core.Law.QSpace} {encode : Hom X (environment context)}
    {grade : Grade} {source : Code context grade result}
    (population : Core.Law.LawAnswer
      (Law.weightedPopulationAt encode result count) source) :
    Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt encode result) source where
  exhibit := .bind population.exhibit (pickProgram count)
  holds := by
    obtain ⟨populationSafe, reading⟩ := population.realization
    have safe := Safe.bind populationSafe (pick_safe count)
    refine ⟨population.target, _, population.denotation, ?_, ⟨safe, rfl⟩⟩
    have proper := (Law.sat_weightedPopulationAt _ _ _ _ _).mp population.satisfaction
    intro x
    have same : Laws.embed .prob _
        (meaning (.bind population.exhibit (pickProgram count)) safe (encode x)) =
      Law.pickedLaneLaw count result population.witness (encode x) := by
      rw [reading]
      erw [bind_embed_everywhere _ _ safe populationSafe (pick_safe count)]
      apply SFinite.bind_congr rfl
      intro draws
      exact pick_law count (encode x) draws
    erw [same]
    exact proper x

end RePPL.Inference.SMC.Population.Pick
