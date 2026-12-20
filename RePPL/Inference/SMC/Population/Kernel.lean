module

public import RePPL.Inference.SMC.Population.Law
public import RePPL.Inference.SMC.LawWeighting
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.SMC.Population.Kernel

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Space.Types

variable {Γ : Ctx} {g : Grade} {τ : Ty}
  {e : Ch.Carrier.Space.FirstOrderContext Γ} {o : Ch.Syntax.FirstOrder τ}
  {p : Code Γ g τ} {α : Type} {source : Measure.Space α}
  {encode : α → Env Ch.Carrier.Base.base Γ}
  {measurable : Measure.MeasurableMap source e.space encode}
  {count : Nat} [NeZero count]

omit [NeZero count] in
private theorem lanes_read
    {code : Code Γ .prob (.tensor [count] (.product τ (.real .nonneg)))}
    (reading : Safe.FirstOrder.FirstOrderInterpretation e
      (.tensor [count] (.product o (.real .nonneg))) code)
    (point : Env Ch.Carrier.Base.base Γ) :
    ((Probability.map (SFinite.populationMap (Space.Comparison.toAtomic o) count)
        (Probability.map (Law.lanes count τ)
          (Safe.Meaning.meaning code reading.safe
            (FirstOrder.Values.ofAtomicEnvironmentHom e point)))).val.val.map
        (SFinite.populationRead fun value => value)
        (SFinite.populationRead_measurable count (SFinite.standardRead o.standardBorel))).map
      (Inference.reindex (Forms.Population.laneIndex count).forward)
      (Inference.reindex_measurable o.space (Forms.Population.laneIndex count).forward) =
      reading.kernel point := by
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
    FirstOrder.Values.lawMeasure_eq, Probability.map_val, Probability.map_val]
  dsimp only [Measure.Giry.map]
  rw [Measure.Measure.map_comp, Measure.Measure.map_comp, Measure.Measure.map_comp]
  rfl

omit [NeZero count] in
private theorem population_after_lanes :
    Hom.comp (SFinite.populationMap (Space.Comparison.ofAtomic o) count)
        (Hom.comp (SFinite.populationMap (Space.Comparison.toAtomic o) count)
          (Law.lanes count τ)) = Law.lanes count τ :=
  Hom.ext fun population => funext fun lane =>
    Prod.ext (Space.Comparison.ofAtomic_toAtomic o (population (lane, ())).1) rfl

open Forms.Population Ch.Meaning.Safe.Meaning in
theorem empirical_iff_kernel
    {code : Code Γ .prob (populationTy count τ)}
    (reading : Safe.FirstOrder.FirstOrderInterpretation e (populationType count o) code)
    (point : Env Ch.Carrier.Base.base Γ)
    (target : SFinite.Law (space τ)) :
    SFinite.bind
      (SFinite.ofProbability
        (meaning code reading.safe (FirstOrder.Values.ofAtomicEnvironmentHom e point)))
      (Law.laneEmpirical count τ) = target ↔
    Inference.EmpiricalInvariant (churchLanes count)
      ((SFinite.map (Space.Comparison.toAtomic o) target).val.map
        (fun value => value) (SFinite.standardRead o.standardBorel))
      (reading.kernel point) := by
  let sampled := meaning code reading.safe (FirstOrder.Values.ofAtomicEnvironmentHom e point)
  constructor
  · intro equality
    have proper : SFinite.ProperlyWeightedLaw count (Nat.pos_of_neZero count) target
        (Probability.map (Law.lanes count τ) sampled) := by
      change SFinite.bind (SFinite.ofProbability (Probability.map (Law.lanes count τ) sampled)) _ = _
      rw [SFinite.ofProbability_map, SFinite.bind_map]
      exact equality
    have mapped := proper.map (Space.Comparison.toAtomic o)
    have invariant := (SFinite.properlyWeightedLaw_iff_empiricalInvariant o.standardBorel).mp mapped
    have reindexed := (Inference.empirical_invariant_reindex
      (other := churchLanes count) (laneIndex count)).mpr invariant
    change Inference.EmpiricalInvariant _ _
      ((((Probability.map (SFinite.populationMap (Space.Comparison.toAtomic o) count)
        (Probability.map (Law.lanes count τ)
          (meaning code reading.safe (FirstOrder.Values.ofAtomicEnvironmentHom e point)))).val.val.map
        (SFinite.populationRead fun value => value)
        (SFinite.populationRead_measurable count (SFinite.standardRead o.standardBorel))).map
      (Inference.reindex (laneIndex count).forward)
      (Inference.reindex_measurable o.space (laneIndex count).forward))) at reindexed
    rw [lanes_read (o := o) reading point] at reindexed
    exact reindexed
  · intro invariant
    rw [← lanes_read (o := o) reading point] at invariant
    have unindexed := (Inference.empirical_invariant_reindex
      (lanes := SFinite.lanes count (Nat.pos_of_neZero count)) (other := churchLanes count)
      (laneIndex count)).mp invariant
    have outProper := (SFinite.properlyWeightedLaw_iff_empiricalInvariant o.standardBorel).mpr unindexed
    have restored := outProper.map (Space.Comparison.ofAtomic o)
    have law : ∀ law : SFinite.Law (space τ),
        SFinite.map (Space.Comparison.ofAtomic o)
            (SFinite.map (Space.Comparison.toAtomic o) law) = law := fun law => by
      change Hom.comp (SFinite.map _) (SFinite.map _) law = law
      rw [← SFinite.map_comp]
      have identity : Hom.comp (Space.Comparison.ofAtomic o) (Space.Comparison.toAtomic o) =
          Hom.identity (space τ) :=
        Hom.ext fun value => Space.Comparison.ofAtomic_toAtomic o value
      rw [identity, SFinite.map_id]
      rfl
    have populations : Probability.map (SFinite.populationMap (Space.Comparison.ofAtomic o) count)
        (Probability.map (SFinite.populationMap (Space.Comparison.toAtomic o) count)
          (Probability.map (Law.lanes count τ) sampled)) =
        Probability.map (Law.lanes count τ) sampled := by
      change Hom.comp (Probability.map _)
        (Hom.comp (Probability.map _) (Probability.map _)) sampled = _
      rw [← Probability.map_comp, ← Probability.map_comp]
      congr 2
      apply Hom.ext
      intro population
      funext lane
      exact Prod.ext (Space.Comparison.ofAtomic_toAtomic o (population (lane, ())).1) rfl
    change SFinite.ProperlyWeightedLaw count (Nat.pos_of_neZero count)
      (SFinite.map (Space.Comparison.ofAtomic o)
        (SFinite.map (Space.Comparison.toAtomic o) (target)))
      (Probability.map (SFinite.populationMap (Space.Comparison.ofAtomic o) count)
        (Probability.map (SFinite.populationMap (Space.Comparison.toAtomic o) count)
          (Probability.map (Law.lanes count τ) sampled))) at restored
    rw [law, populations] at restored
    change SFinite.bind (SFinite.ofProbability (Probability.map (Law.lanes count τ) sampled))
      (SFinite.empirical (space τ) count (Nat.pos_of_neZero count)) = _ at restored
    rw [SFinite.ofProbability_map, SFinite.bind_map] at restored
    exact restored

section

open Forms.Population Ch.Meaning.Safe.Meaning
open Ch.Carrier.Space (FirstOrderContext)
open Safe.FirstOrder (FirstOrderInterpretation)

theorem laneEmpirical_read
    (draws : Shape.Index [count] → τ.denote Ch.Carrier.Base.base × Real.NNReal) :
    ((SFinite.map (Space.Comparison.toAtomic o)
      (Law.laneEmpirical count τ
        (Space.Comparison.ofAtomic (populationType count o) draws))).val.map
      (fun value => value) (SFinite.standardRead o.standardBorel)) =
    Inference.empirical (churchLanes count) o.space draws := by
  let raw := Space.Comparison.ofAtomic (populationType count o) draws
  let initial := Probability.pure (SFinite.Population (space τ) count) (Law.lanes count τ raw)
  have proper : SFinite.ProperlyWeightedLaw count (Nat.pos_of_neZero count)
      (Law.laneEmpirical count τ raw) initial := by
    unfold SFinite.ProperlyWeightedLaw SFinite.empiricalBarycenter initial
    rw [SFinite.ofProbability_pure, SFinite.pure_bind]
    rfl
  have mapped := proper.map (Space.Comparison.toAtomic o)
  have initialInvariant := (SFinite.properlyWeightedLaw_iff_empiricalInvariant o.standardBorel).mp mapped
  have reindexed := (Inference.empirical_invariant_reindex
    (other := churchLanes count) (laneIndex count)).mpr initialInvariant
  have start :
      (((Probability.map (SFinite.populationMap (Space.Comparison.toAtomic o) count) initial).val.val.map
        (SFinite.populationRead fun value => value)
        (SFinite.populationRead_measurable count (SFinite.standardRead o.standardBorel))).map
        (Inference.reindex (laneIndex count).forward)
        (Inference.reindex_measurable o.space (laneIndex count).forward)) =
      Measure.Measure.dirac (Inference.populationSpace (Shape.Index [count]) o.space) draws := by
    simp only [initial, Probability.map_pure]
    change ((Measure.Measure.dirac _
      (SFinite.populationMap (Space.Comparison.toAtomic o) count (Law.lanes count τ raw))).map _ _).map _ _ = _
    rw [Measure.Measure.map_dirac, Measure.Measure.map_dirac]
    congr 1
    funext index
    rcases index with ⟨index, tail⟩
    cases tail
    change (Space.Comparison.toAtomic o
      (Space.Comparison.ofAtomic o ((draws (index, ())).1)), (draws (index, ())).2) = draws (index, ())
    exact Prod.ext (Space.Comparison.toAtomic_ofAtomic o (draws (index, ())).1) rfl
  rw [start] at reindexed
  have startMean := reindexed.mean
  rw [Measure.Measure.dirac_bind] at startMean
  exact startMean.symm

theorem resampleInvariant_of_empirical
    {code : Code (populationTy count τ :: Γ) .prob (populationTy count τ)}
    (reading : FirstOrderInterpretation
      (FirstOrderContext.cons (populationType count o) e)
      (populationType count o) code)
    (preserves : ∀ point : (Ch.Meaning.Space.Types.environment (populationTy count τ :: Γ)).Carrier,
      SFinite.bind (SFinite.ofProbability (meaning code reading.safe point))
        (Law.laneEmpirical count τ) = Law.laneEmpirical count τ point.1)
    (input : Env Ch.Carrier.Base.base Γ) :
    Inference.ResampleInvariant (churchLanes count) (churchLanes count)
      (Exact.Weighting.sectionAt reading.kernel input) := by
  apply Measure.Kernel.ext
  intro draws
  have delivered := (empirical_iff_kernel (o := o) reading (draws, input)
    (Law.laneEmpirical count τ
      (Space.Comparison.ofAtomic (populationType count o) draws))).mp
    (preserves (FirstOrder.Values.ofAtomicEnvironmentHom
      (FirstOrderContext.cons (populationType count o) e) (draws, input)))
  exact delivered.mean.trans (laneEmpirical_read (o := o) draws)

end

@[trust_claim] theorem counted
    (answer : SMC.Templates.ChurchWeightedPopulationAnswer source e o encode measurable count p)
    (sourceSafe : Safe p Measure.Set.univ)
    (populationSafe : Safe answer.exhibit Measure.Set.univ) (parameter : α) :
    SFinite.ProperlyWeightedLaw count (Nat.pos_of_neZero count)
      (Space.Monad.Laws.embed g (space τ)
        (Safe.Meaning.meaning p sourceSafe (Exact.Encoded.lawEncoding measurable parameter)))
      (Probability.map (Law.lanes count τ)
        (Safe.Meaning.meaning answer.exhibit populationSafe
          (Exact.Encoded.lawEncoding measurable parameter))) := by
  let drawn := Safe.Meaning.meaning answer.exhibit populationSafe
    (Exact.Encoded.lawEncoding measurable parameter)
  obtain ⟨reading, read⟩ := answer.realization
  have proper := SMC.LawWeighting.weightedPopulation_properlyWeightedLaw answer parameter
    (Probability.map (SFinite.populationMap (Space.Comparison.toAtomic o) count)
      (Probability.map (Law.lanes count τ) drawn)) (by
        rw [← read, Measure.Kernel.precomp_apply]
        exact lanes_read reading (encode parameter))
  obtain ⟨safe, target⟩ := (Core.Law.sem_churchLaw_iff p answer.target).mp answer.denotation
  have mapped := proper.map (Space.Comparison.ofAtomic o)
  simp only [Weighted.Law.atParameter, target] at mapped
  have law : ∀ law : SFinite.Law (space τ),
      SFinite.map (Space.Comparison.ofAtomic o)
          (SFinite.map (Space.Comparison.toAtomic o) law) = law := fun law => by
    change Hom.comp (SFinite.map _) (SFinite.map _) law = law
    rw [← SFinite.map_comp]
    have identity : Hom.comp (Space.Comparison.ofAtomic o) (Space.Comparison.toAtomic o) =
        Hom.identity (space τ) :=
      Hom.ext fun value => Space.Comparison.ofAtomic_toAtomic o value
    rw [identity, SFinite.map_id]
    rfl
  have populations : Probability.map (SFinite.populationMap (Space.Comparison.ofAtomic o) count)
      (Probability.map (SFinite.populationMap (Space.Comparison.toAtomic o) count)
        (Probability.map (Law.lanes count τ) drawn)) =
      Probability.map (Law.lanes count τ) drawn := by
    change Hom.comp (Probability.map _)
      (Hom.comp (Probability.map _) (Probability.map _)) drawn = _
    rw [← Probability.map_comp, ← Probability.map_comp, population_after_lanes]
  rw [law, populations] at mapped
  exact mapped

@[macro_inline, trust_claim] def toLaw
    (answer : SMC.Templates.ChurchWeightedPopulationAnswer source e o encode measurable count p) :
    Core.Law.LawAnswer
      (Law.weightedPopulationAt (Exact.Encoded.lawEncoding measurable) τ count) p where
  exhibit := answer.exhibit
  holds := by
    let sourceSafe := (Exact.Plan.law_meaning answer).safe
    let populationSafe := (Classical.choose answer.realization).safe
    refine ⟨_, _, Core.Law.lawDenotation p sourceSafe, ?_, ⟨populationSafe, rfl⟩⟩
    apply (Law.sat_weightedPopulationAt_empirical _ _ _ _ _).mpr
    intro parameter
    have proper := counted answer sourceSafe populationSafe parameter
    change SFinite.bind (SFinite.ofProbability (Probability.map (Law.lanes count τ) _)) _ = _ at proper
    rw [SFinite.ofProbability_map, SFinite.bind_map] at proper
    exact proper

@[macro_inline, trust_claim] def ofLaw
    (answer : Core.Law.LawAnswer
      (Law.weightedPopulationAt (Exact.Encoded.lawEncoding measurable) τ count) p) :
    SMC.Templates.ChurchWeightedPopulationAnswer source e o encode measurable count p where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨sourceSafe, target⟩ := (Core.Law.sem_churchLaw_iff p answer.target).mp answer.denotation
    obtain ⟨populationSafe, population⟩ := answer.realization
    have satisfied := (Law.sat_weightedPopulationAt_empirical _ _ _ _ _).mp answer.satisfaction
    rw [target, population] at satisfied
    let program : Safe.FirstOrder.FirstOrderInterpretation e o p := ⟨sourceSafe⟩
    let delivered : Safe.FirstOrder.FirstOrderInterpretation e
      (.tensor [count] (.product o (.real .nonneg))) answer.exhibit := ⟨populationSafe⟩
    refine Exact.Plan.law_view_of program
      ⟨delivered.kernel.precomp encode measurable,
        SMC.Templates.weightedPopulation_sat fun parameter => ?_, delivered, rfl⟩
    let drawn := Safe.Meaning.meaning answer.exhibit populationSafe
      (Exact.Encoded.lawEncoding measurable parameter)
    have proper : SFinite.ProperlyWeightedLaw count (Nat.pos_of_neZero count)
        (Space.Monad.Laws.embed g (space τ)
          (Safe.Meaning.meaning p sourceSafe (Exact.Encoded.lawEncoding measurable parameter)))
        (Probability.map (Law.lanes count τ) drawn) := by
      change SFinite.bind (SFinite.ofProbability (Probability.map (Law.lanes count τ) drawn)) _ = _
      rw [SFinite.ofProbability_map, SFinite.bind_map]
      exact satisfied parameter
    have mapped := proper.map (Space.Comparison.toAtomic o)
    have invariant := (SFinite.properlyWeightedLaw_iff_empiricalInvariant o.standardBorel).mp mapped
    have reindexed := (Inference.empirical_invariant_reindex
      (other := Forms.Population.churchLanes count)
      (Forms.Population.laneIndex count)).mpr invariant
    dsimp only [drawn] at reindexed
    erw [lanes_read (o := o) delivered (encode parameter)] at reindexed
    rw [Measure.Kernel.precomp_apply,
      Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
      ← FirstOrder.Values.lawMeasure_embed]
    exact reindexed

@[macro_inline, trust_claim] abbrev toKernel (o : Ch.Syntax.FirstOrder τ)
    (answer : Core.Law.LawAnswer
      (Law.weightedPopulationAt (Exact.Encoded.lawEncoding measurable) τ count) p) :
    SMC.Templates.ChurchWeightedPopulationAnswer source e o encode measurable count p :=
  ofLaw answer

@[trust_claim] theorem toKernel_target (o : Ch.Syntax.FirstOrder τ)
    (answer : Core.Law.LawAnswer
      (Law.weightedPopulationAt (Exact.Encoded.lawEncoding measurable) τ count) p) :
    (toKernel (e := e) (source := source) (encode := encode) o answer).target = answer.target :=
  (Core.Law.churchLawSubject Γ g τ).functional (toKernel o answer).denotation answer.denotation

@[trust_claim] theorem meaning (o : Ch.Syntax.FirstOrder τ)
    (answer : Core.Law.LawAnswer
      (Law.weightedPopulationAt (Exact.Encoded.lawEncoding measurable) τ count) p) :
    Safe.FirstOrder.FirstOrderInterpretation e o p :=
  ⟨((Core.Law.sem_churchLaw_iff p answer.target).mp answer.denotation).choose⟩

@[trust_claim] theorem view (o : Ch.Syntax.FirstOrder τ)
    (answer : Core.Law.LawAnswer
      (Law.weightedPopulationAt (Exact.Encoded.lawEncoding measurable) τ count) p) :
    ∃ (reading : Safe.FirstOrder.FirstOrderInterpretation e o p) (witness : _),
      Core.Request.Sat
          (SMC.Templates.weightedPopulationRequest source o count
            (Forms.Population.churchPopulationFamily source e o encode measurable count))
          (reading.kernel.precomp encode measurable) witness ∧
        Core.Request.Realizes
          (Forms.Population.churchPopulationFamily source e o encode measurable count)
          answer.exhibit witness :=
  Exact.Plan.law_view (toKernel o answer)

@[trust_claim] theorem answers_iff (o : Ch.Syntax.FirstOrder τ)
    {exhibit : Code Γ .prob (.tensor [count] (.product τ (.real .nonneg)))} :
    Core.Agreement.Answers (Core.Law.churchLawSubject Γ g τ)
        (Law.weightedPopulationAt (Exact.Encoded.lawEncoding measurable) τ count) p exhibit ↔
      Core.Agreement.Answers (Core.Law.churchLawSubject Γ g τ)
        ((SMC.Templates.weightedPopulationRequest source o count
            (Forms.Population.churchPopulationFamily source e o encode measurable count)).pullback
          (Exact.Plan.familyView source e o encode measurable))
        p exhibit :=
  ⟨fun answers => (ofLaw (o := o) ⟨exhibit, answers⟩).holds,
    fun answers => (toLaw ⟨exhibit, answers⟩).holds⟩

end RePPL.Inference.SMC.Population.Kernel
