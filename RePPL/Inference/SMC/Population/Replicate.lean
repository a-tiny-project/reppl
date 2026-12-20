module

public import RePPL.Inference.SMC.Population.Law
public import RePPL.Inference.SMC.Forms.Population
public import RePPL.Ch.Meaning.Space.Tensor.Marginal
meta import Trust.Claim
public import RePPL.Inference.Weighted.Request

@[expose] public section

/-!
# Replication at the law

Running a weighted sampler independently across `count` lanes produces a
weighted population for the same target at every environment an encoding reaches
(`replicateAt`). No first-order restriction is placed on the target's result
type or context.
-/

set_option autoImplicit false

namespace RePPL.Inference.SMC.Population.Replicate

open Probability Probability.QuasiBorel
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning
open RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Safe.Values RePPL.Ch.Meaning.Space.Types
open RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.Space.Tensor
open RePPL.Inference.SMC.Forms.Population
open RePPL.Inference.SMC.Population.Law

/-- Replicating a safe weighted sampler across `count` lanes is safe on every
environment. -/
@[trust_claim] theorem replicate_safe {context : Ctx} (count : Nat) {ty : Ty}
    {draw : Code context .prob (.product ty (.real .nonneg))}
    (drawSafe : Safe draw Measure.Set.univ) :
    Safe (replicateProgram count draw) Measure.Set.univ :=
  Safe.vmap (Safe.tabulate (Safe.var _))
    (Safe.safe_restrict _ (fun _ _ => trivial)
      (Safe.rename _ _ drawSafe))

private theorem tabulate_var_apply {context : Ctx} (count : Nat)
    (input : (environment context).Carrier) (index : Shape.Index [count]) :
    meaning (.tabulate (.var .head) : Val context (.tensor [count] (.index [count])))
        (Safe.tabulate (Safe.var _)) input index =
      index := by
  rw [tabulate_apply (.var .head) _ (Safe.var _) input index, var_apply]
  rfl

/-- Each lane of the replicated draws has the same law as a single draw. -/
@[trust_claim] theorem replicate_lane {context : Ctx} (count : Nat) {ty : Ty}
    {draw : Code context .prob (.product ty (.real .nonneg))}
    (drawSafe : Safe draw Measure.Set.univ) (input : (environment context).Carrier)
    (lane : Fin count) :
    Probability.map (Hom.comp (SFinite.laneAt (space ty) lane) (lanes count ty))
        (meaning (replicateProgram count draw) (replicate_safe count drawSafe) input) =
      meaning draw drawSafe input := by
  change Probability.map (Hom.comp (SFinite.laneAt (space ty) lane) (lanes count ty))
      (meaning (.vmap (.tabulate (.var .head)) (draw.rename (Renaming.weaken (.index [count]))))
        (replicate_safe count drawSafe) input) = _
  have renamedSafe : Safe (draw.rename (Renaming.weaken (.index [count]))) Measure.Set.univ :=
    Safe.rename _ _ drawSafe
  rw [vmap_apply (.tabulate (.var .head)) (draw.rename (Renaming.weaken (.index [count])))
    (replicate_safe count drawSafe) (Safe.tabulate (Safe.var _)) renamedSafe input]
  change Probability.map (Hom.comp (SFinite.laneAt (space ty) lane) (lanes count ty))
      (Probability.map (ofEntries [count] (.product ty (.real .nonneg)))
        (Laws.product .prob [count] _ input)) = _
  rw [← Hom.comp_apply, ← Probability.map_comp]
  have project :
      Hom.comp (Hom.comp (SFinite.laneAt (space ty) lane) (lanes count ty))
          (ofEntries [count] (.product ty (.real .nonneg))) =
        Space.project (fun _ : Shape.Index [count] => space (.product ty (.real .nonneg)))
          (lane, ()) :=
    Hom.ext fun _ => rfl
  let family := vmapFactor (grade := .prob)
    (meaning (.tabulate (.var .head) : Val context (.tensor [count] (.index [count])))
      (Safe.tabulate (Safe.var _)))
    (meaning (draw.rename (Renaming.weaken (.index [count]))) renamedSafe)
  have proj := Laws.product_project [count]
    (domain := space (.product ty (.real .nonneg))) family input (lane, ())
  rw [project]
  refine proj.trans ?_
  show meaning (draw.rename (Renaming.weaken (.index [count]))) renamedSafe
      ((meaning (.tabulate (.var .head) : Val context (.tensor [count] (.index [count])))
        (Safe.tabulate (Safe.var _)) input (lane, ())), input) = _
  rw [tabulate_var_apply]
  exact rename_at draw drawSafe (Renaming.weaken (.index [count])) renamedSafe
    ((lane, ()), input) input (fun _ => rfl)

/-- A population sampler whose every lane marginal weights to `target` has
expected empirical measure `target`. -/
@[trust_claim] theorem empiricalBarycenter_of_marginals {space : Space SFinite.realSource}
    {count : Nat} (positive : 0 < count) {target : SFinite.Law space}
    {sampler : Probability.Law (SFinite.Population space count)}
    (each : ∀ index,
      SFinite.bind (SFinite.ofProbability (Probability.map (SFinite.laneAt space index) sampler))
        (SFinite.weightedLane space) = target) :
    SFinite.ProperlyWeightedLaw count positive target sampler := by
  apply SFinite.Law.ext
  apply (Probability.Measure.Measure.eq_iff_lintegral _ _).mpr
  intro function measurable
  let test := SFinite.measurableTest measurable
  change Probability.Measure.lintegral
      (SFinite.empiricalBarycenter count positive sampler).val test =
    Probability.Measure.lintegral target.val test
  rw [SFinite.lintegral_empiricalBarycenter positive sampler test]
  have sumMeas :
      Probability.Measure.ENNRealMeasurable (SFinite.Population space count).toMeasurable
        fun population =>
          Probability.Real.ENNReal.additiveLaws.listSum ((List.finRange count).map fun lane =>
            Probability.Real.ENNReal.mul (Probability.Real.ENNReal.finite (population lane).2)
              (test (population lane).1)) :=
    Probability.Measure.ENNRealMeasurable.listSum_map (List.finRange count) fun lane =>
      (SFinite.weight_measurable (SFinite.laneTest test)).comp
        (SFinite.laneAt space lane).toMeasurable
  erw [Probability.Measure.lintegral_smul _ _ sumMeas,
    Probability.Measure.lintegral_listSum_map _ _ fun lane =>
      (SFinite.weight_measurable (SFinite.laneTest test)).comp
        (SFinite.laneAt space lane).toMeasurable]
  have term : ∀ lane : Fin count,
      Probability.Measure.lintegral sampler.val.val (fun population =>
          Probability.Real.ENNReal.mul (Probability.Real.ENNReal.finite (population lane).2)
            (test (population lane).1)) =
        Probability.Measure.lintegral target.val test := by
    intro lane
    have tested := congrArg (fun law : SFinite.Law space => Probability.Measure.lintegral law.val test)
      (each lane)
    rw [SFinite.bind_val, Probability.Measure.Measure.lintegral_bind _ _ (SFinite.weight_measurable test),
      SFinite.ofProbability_map, SFinite.map_val,
      Probability.Measure.lintegral_map _ _ _
        ((SFinite.toKernel (SFinite.weightedLane space)).lintegral_measurable
          (SFinite.weight_measurable test)),
      SFinite.ofProbability_val] at tested
    refine Eq.trans ?_ tested
    apply Probability.Measure.lintegral_congr
    intro population
    exact (SFinite.lintegral_weightedLane test (population lane)).symm
  have listEq : ((List.finRange count).map fun lane =>
      Probability.Measure.lintegral sampler.val.val (fun population =>
        Probability.Real.ENNReal.mul (Probability.Real.ENNReal.finite (population lane).2)
          (test (population lane).1))) =
      (List.finRange count).map (fun _ => Probability.Measure.lintegral target.val test) :=
    List.map_congr_left fun lane _ => term lane
  change Probability.Real.ENNReal.mul (Probability.Real.ENNReal.finite (SFinite.lanes count positive).share)
      (Probability.Real.ENNReal.additiveLaws.listSum _) = _
  erw [listEq]
  exact (SFinite.lanes count positive).average_const (Probability.Measure.lintegral target.val test)

/-- Replicating a weighted sampler `count` times produces a weighted population
for the same target at any encoding and any context/result type. -/
@[macro_inline, trust_claim] def replicateAt {context : Ctx} {grade : Grade} {current : Ty}
    {X : Core.Law.QSpace} {encode : Hom X (environment context)} (count : Nat) [NeZero count]
    {target : Code context grade current}
    (initial : Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode current) target) :
    Core.Law.LawAnswer (weightedPopulationAt encode current count) target where
  exhibit := replicateProgram count initial.exhibit
  holds := by
    obtain ⟨targetLaw, drawLaw, denotes, satisfied, drawSafe, realizations⟩ := initial.holds
    refine ⟨targetLaw, Hom.comp (Laws.embed .prob _) (meaning (replicateProgram count initial.exhibit)
      (replicate_safe count drawSafe)), denotes, ?_, replicate_safe count drawSafe, rfl⟩
    refine (sat_weightedPopulationAt_empirical encode current count targetLaw
      (Hom.comp (Laws.embed .prob _) (meaning (replicateProgram count initial.exhibit)
        (replicate_safe count drawSafe)))).mpr ?_
    intro x
    show SFinite.bind (SFinite.ofProbability _)
        (Hom.comp (SFinite.empirical (space current) count (Nat.pos_of_neZero count))
          (lanes count current)) = _
    rw [← SFinite.bind_map, ← SFinite.ofProbability_map]
    apply empiricalBarycenter_of_marginals (Nat.pos_of_neZero count)
    intro index
    have laneEq : Probability.map (SFinite.laneAt (space current) index)
        (Probability.map (lanes count current)
          (meaning (replicateProgram count initial.exhibit) (replicate_safe count drawSafe)
            (encode x))) =
        meaning initial.exhibit drawSafe (encode x) := by
      rw [← Hom.comp_apply, ← Probability.map_comp]
      exact replicate_lane count drawSafe (encode x) index
    rw [laneEq]
    have weighted := satisfied x
    rw [realizations] at weighted
    exact weighted

end RePPL.Inference.SMC.Population.Replicate
