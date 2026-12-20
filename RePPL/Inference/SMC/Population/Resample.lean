module

public import RePPL.Inference.SMC.Population.Kernel
public import RePPL.Inference.SMC.Population.Step
public import RePPL.Inference.MCMC.Invariant.Bind
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.SMC.Population.Resample

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Ch.Syntax.Binding
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad Ch.Meaning.Safe.Meaning
open Forms.Population
open MCMC.Invariant.Law (sectionLaw)
open MCMC.Invariant.Bind (ret_law)

variable {context : Ctx} {result : Ty} (count : Nat)

theorem weights_safe : Safe (weightsValue (context := context) (ty := result) count)
    Measure.Set.univ :=
  Safe.tabulate (Safe.projectSecond (Safe.tensorIndex (Safe.var _) (Safe.var _)))

theorem total_safe : Safe (totalWeightValue (context := context) (ty := result) count)
    Measure.Set.univ :=
  Safe.reduce _ _ (weights_safe count)

theorem mean_safe : Safe (meanWeightValue (context := context) (ty := result) count)
    Measure.Set.univ :=
  Safe.binary _ (Safe.literal _ _) (total_safe count)

theorem positive_safe : Safe (positiveTotalValue (context := context) (ty := result) count)
    Measure.Set.univ := by
  exact Safe.iteOn (Safe.binary _ (Safe.literal _ _) (Safe.unary _ (total_safe count)))
    (Safe.inr Safe.unit) (Safe.inl Safe.unit)

theorem gather_safe : Safe (gatherValue (context := context) (ty := result) count)
    Measure.Set.univ :=
  Safe.tabulate (Safe.pair
    (Safe.projectFirst (Safe.tensorIndex (Safe.var _) (Safe.tensorIndex (Safe.var _) (Safe.var _))))
    (Safe.rename (meanWeightValue count) _ (mean_safe count)))

variable [NeZero count]

theorem ancestor_safe : Safe (ancestorDraw (context := context) (ty := result) count)
    Measure.Set.univ := by
  unfold ancestorDraw
  exact Distributions.Categorical.Law.code_safe
    (Safe.rename (weightsValue count) _ (weights_safe count))

theorem ancestors_safe : Safe (ancestorsProgram (context := context) (ty := result) count)
    Measure.Set.univ := by
  unfold ancestorsProgram
  apply Safe.sumCases (positive_safe count)
  · exact Safe.safe_restrict _ (fun _ _ => trivial) (Safe.ret (Safe.tabulate (Safe.var _)))
  · apply Safe.safe_restrict _ (fun _ _ => trivial)
    exact Safe.vmap (Safe.tabulate (Safe.var _))
      (Safe.safe_restrict _ (fun _ _ => trivial)
        (Safe.rename (ancestorDraw count) _ (ancestor_safe count)))

theorem resample_safe : Safe (resampleProgram (context := context) (ty := result) count)
    Measure.Set.univ :=
  Safe.bind (ancestors_safe count) (Safe.ret (gather_safe count))

omit [NeZero count] in
noncomputable def weights (draws : (space (populationTy count result)).Carrier) :
    (space (.tensor [count] (.real .nonneg))).Carrier :=
  Hom.comp (Space.second (space result) (space (.real .nonneg))) draws

omit [NeZero count] in
theorem weights_meaning (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier) :
    meaning (weightsValue count) (weights_safe count) (draws, input) = weights count draws := by
  apply Hom.ext
  intro index
  unfold weightsValue
  erw [Safe.Values.tabulate_apply _ _ (Safe.projectSecond (Safe.tensorIndex (Safe.var _) (Safe.var _))),
    Safe.Rules.projectSecond_apply _ _ (Safe.tensorIndex (Safe.var _) (Safe.var _)),
    Safe.Rules.tensorIndex_apply _ _ _ (Safe.var _) (Safe.var _),
    Safe.Values.var_apply, Safe.Values.var_apply]
  rfl

theorem ancestor_meaning (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier) (child : Shape.Index [count]) :
    meaning (ancestorDraw count) (ancestor_safe count) (child, draws, input) =
      Space.Primitive.categoricalValue count (weights count draws) := by
  unfold ancestorDraw
  erw [Distributions.Categorical.Law.code_law _
    (Safe.rename (weightsValue count) _ (weights_safe count)) _]
  apply congrArg (Space.Primitive.categoricalValue count)
  rw [← weights_meaning count input draws]
  exact rename_at _ (weights_safe count) _ _ _ _ (fun boundVar => by cases boundVar <;> rfl)

theorem total_meaning (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier) :
    meaning (totalWeightValue count) (total_safe count) (draws, input) =
      Probability.Inference.totalWeight (churchLanes count) (fun index => draws index) := by
  unfold totalWeightValue
  erw [Safe.Values.reduce_apply _ _ _ _ (weights_safe count), weights_meaning]
  exact nnrealReduce_sum count (fun index => (draws index).2)

theorem mean_meaning (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier) :
    meaning (meanWeightValue count) (mean_safe count) (draws, input) =
      Probability.Inference.meanWeight (churchLanes count) (fun index => draws index) := by
  unfold meanWeightValue
  erw [Safe.Values.binary_apply _ _ _ _ (Safe.literal _ _) (total_safe count),
    Safe.Rules.literal_apply, total_meaning]
  change Real.NNReal.mul (Real.NNReal.ofRat (Shape.reciprocalCount [count]) (Domain.holdsRat_nonneg (Shape.reciprocalCount_nonneg [count]))) _ = _
  rw [reciprocalCount_share]
  rfl

open Classical in
theorem positive_meaning (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier) :
    meaning (positiveTotalValue count) (positive_safe count) (draws, input) =
      cond (Measure.boolIndicator (fun value => Real.Construction.Dedekind.lt value
        (Real.NNReal.toReal (Probability.Inference.totalWeight (churchLanes count)
          (fun index => draws index)))) (Ch.Carrier.Base.base.rat 0)) (Sum.inr ()) (Sum.inl ()) := by
  unfold positiveTotalValue
  erw [Safe.Values.ite_apply _ _ _ _
    (Safe.binary _ (Safe.literal _ _) (Safe.unary _ (total_safe count)))
    (Safe.inr Safe.unit) (Safe.inl Safe.unit)]
  erw [Safe.Values.binary_apply _ _ _ _ (Safe.literal _ _) (Safe.unary _ (total_safe count)),
    Safe.Rules.literal_apply, Safe.Values.unary_apply _ _ _ (total_safe count), total_meaning]
  erw [Safe.Rules.inr_apply _ _ Safe.unit, Safe.Rules.inl_apply _ _ Safe.unit, Safe.Rules.unit_apply]
  rfl

theorem gather_meaning (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier)
    (parents : (space (.tensor [count] (.index [count]))).Carrier)
    (child : Shape.Index [count]) :
    meaning (gatherValue count) (gather_safe count) (parents, draws, input) child =
      ((draws (parents child)).1,
        Probability.Inference.meanWeight (churchLanes count) (fun index => draws index)) := by
  unfold gatherValue
  erw [Safe.Values.tabulate_apply _ _ (Safe.pair
    (Safe.projectFirst (Safe.tensorIndex (Safe.var _) (Safe.tensorIndex (Safe.var _) (Safe.var _))))
    (Safe.rename (meanWeightValue count) _ (mean_safe count)))]
  erw [Safe.Rules.pair_apply _ _ _
    (Safe.projectFirst (Safe.tensorIndex (Safe.var _) (Safe.tensorIndex (Safe.var _) (Safe.var _))))
    (Safe.rename (meanWeightValue count) _ (mean_safe count))]
  apply Prod.ext
  · erw [Safe.Rules.projectFirst_apply _ _
      (Safe.tensorIndex (Safe.var _) (Safe.tensorIndex (Safe.var _) (Safe.var _))),
      Safe.Rules.tensorIndex_apply _ _ _ (Safe.var _) (Safe.tensorIndex (Safe.var _) (Safe.var _)),
      Safe.Rules.tensorIndex_apply _ _ _ (Safe.var _) (Safe.var _),
      Safe.Values.var_apply, Safe.Values.var_apply, Safe.Values.var_apply]
    rfl
  · change meaning ((meanWeightValue count).rename
      (Renaming.comp (Renaming.weaken (.tensor [count] (.index [count])))
        (Renaming.weaken (.index [count]))))
      (Safe.rename (meanWeightValue count) _ (mean_safe count)) (child, parents, draws, input) = _
    rw [← mean_meaning count input draws]
    exact rename_at _ (mean_safe count) _ _ _ _ (fun boundVar => by cases boundVar <;> rfl)

theorem ancestorDraws_safe : Safe
    (.vmap (.tabulate (.var .head))
      ((ancestorDraw (context := context) (ty := result) count).rename
        (Renaming.lift (Renaming.weaken .unit)))) Measure.Set.univ :=
  Safe.vmap (Safe.tabulate (Safe.var _))
    (Safe.safe_restrict _ (fun _ _ => trivial)
      (Safe.rename (ancestorDraw count) _ (ancestor_safe count)))

omit [NeZero count] in
theorem identity_meaning (input : (environment context).Carrier) :
    meaning (.ret (.tabulate (.var .head) : Val context (.tensor [count] (.index [count]))))
      (Safe.ret (Safe.tabulate (Safe.var _))) input =
      Probability.pure (space (.tensor [count] (.index [count]))) (Hom.identity (space (.index [count]))) := by
  erw [Safe.Rules.ret_everywhere_of _ _ (Safe.tabulate (Safe.var _))]
  apply congrArg (Probability.pure _)
  apply Hom.ext
  intro index
  erw [Safe.Values.tabulate_apply _ _ (Safe.var _), Safe.Values.var_apply]
  rfl

private theorem cases_congr {context other : Ctx} {left right result : Ty} {grade : Grade}
    {test : Val context (.sum left right)} {otherTest : Val other (.sum left right)}
    {first : Code (left :: context) grade result} {second : Code (right :: context) grade result}
    {otherFirst : Code (left :: other) grade result} {otherSecond : Code (right :: other) grade result}
    (safe : Safe (.sumCases test first second) Measure.Set.univ)
    (otherSafe : Safe (.sumCases otherTest otherFirst otherSecond) Measure.Set.univ)
    (testSafe : Safe test Measure.Set.univ) (otherTestSafe : Safe otherTest Measure.Set.univ)
    (firstSafe : Safe first Measure.Set.univ) (secondSafe : Safe second Measure.Set.univ)
    (otherFirstSafe : Safe otherFirst Measure.Set.univ) (otherSecondSafe : Safe otherSecond Measure.Set.univ)
    (input : (environment context).Carrier) (otherInput : (environment other).Carrier)
    (tests : meaning test testSafe input = meaning otherTest otherTestSafe otherInput)
    (firstEqual : ∀ value, meaning first firstSafe (value, input) = meaning otherFirst otherFirstSafe (value, otherInput))
    (secondEqual : ∀ value, meaning second secondSafe (value, input) = meaning otherSecond otherSecondSafe (value, otherInput)) :
    meaning (.sumCases test first second) safe input =
      meaning (.sumCases otherTest otherFirst otherSecond) otherSafe otherInput := by
  rw [sumCases_everywhere test first second safe testSafe firstSafe secondSafe,
    sumCases_everywhere otherTest otherFirst otherSecond otherSafe otherTestSafe otherFirstSafe otherSecondSafe]
  simp only [Space.Operations.sumCases_apply]
  rw [← tests]
  cases meaning test testSafe input with
  | inl value => exact firstEqual value
  | inr value => exact secondEqual value

private theorem vmap_congr {context other : Ctx} {shape : Shape} {argument result : Ty} {grade : Grade}
    {values : Val context (.tensor shape argument)} {otherValues : Val other (.tensor shape argument)}
    {body : Code (argument :: context) grade result} {otherBody : Code (argument :: other) grade result}
    (safe : Safe (.vmap values body) Measure.Set.univ)
    (otherSafe : Safe (.vmap otherValues otherBody) Measure.Set.univ)
    (valuesSafe : Safe values Measure.Set.univ) (otherValuesSafe : Safe otherValues Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (otherBodySafe : Safe otherBody Measure.Set.univ)
    (input : (environment context).Carrier) (otherInput : (environment other).Carrier)
    (valuesEqual : meaning values valuesSafe input = meaning otherValues otherValuesSafe otherInput)
    (bodyEqual : ∀ value, meaning body bodySafe (value, input) = meaning otherBody otherBodySafe (value, otherInput)) :
    meaning (.vmap values body) safe input = meaning (.vmap otherValues otherBody) otherSafe otherInput := by
  rw [Safe.Values.vmap_apply values body safe valuesSafe bodySafe,
    Safe.Values.vmap_apply otherValues otherBody otherSafe otherValuesSafe otherBodySafe]
  exact Space.Tensor.vmapValue_congr_at _ _ _ _ valuesEqual bodyEqual

theorem ancestors_congr {other : Ctx} {next : Ty}
    (input : (environment context).Carrier) (otherInput : (environment other).Carrier)
    (draws : (space (populationTy count result)).Carrier)
    (otherDraws : (space (populationTy count next)).Carrier)
    (equal : weights count draws = weights count otherDraws) :
    meaning (ancestorsProgram count) (ancestors_safe count) (draws, input) =
      meaning (ancestorsProgram count) (ancestors_safe count) (otherDraws, otherInput) := by
  have total : Probability.Inference.totalWeight (churchLanes count) (fun index => draws index) =
      Probability.Inference.totalWeight (churchLanes count) (fun index => otherDraws index) := by
    apply congrArg Real.NNReal.additiveLaws.listSum
    apply List.map_congr_left
    intro index _
    exact congrArg (fun weight => weight index) equal
  have guard : meaning (positiveTotalValue count) (positive_safe count) (draws, input) =
      meaning (positiveTotalValue count) (positive_safe count) (otherDraws, otherInput) := by
    rw [positive_meaning, positive_meaning, total]
  apply cases_congr (ancestors_safe count) (ancestors_safe count)
    (positive_safe count) (positive_safe count)
    (Safe.ret (Safe.tabulate (Safe.var _))) (ancestorDraws_safe count)
    (Safe.ret (Safe.tabulate (Safe.var _))) (ancestorDraws_safe count)
    (draws, input) (otherDraws, otherInput) guard
  · intro payload
    simp only [identity_meaning]
  · intro payload
    apply vmap_congr (ancestorDraws_safe count) (ancestorDraws_safe count)
      (Safe.tabulate (Safe.var _)) (Safe.tabulate (Safe.var _))
      (Safe.rename (ancestorDraw count) _ (ancestor_safe count))
      (Safe.rename (ancestorDraw count) _ (ancestor_safe count))
      (payload, draws, input) (payload, otherDraws, otherInput)
    · apply Hom.ext
      intro index
      simp only [Safe.Values.tabulate_apply _ _ (Safe.var _), Safe.Values.var_apply]
      rfl
    · intro index
      rw [rename_at (ancestorDraw (context := context) (ty := result) count)
        (ancestor_safe count) (Renaming.lift (Renaming.weaken .unit)) _ (index, payload, draws, input)
        (index, draws, input) (fun boundVar => by cases boundVar <;> rfl),
        rename_at (ancestorDraw (context := other) (ty := next) count)
        (ancestor_safe count) (Renaming.lift (Renaming.weaken .unit)) _ (index, payload, otherDraws, otherInput)
        (index, otherDraws, otherInput) (fun boundVar => by cases boundVar <;> rfl)]
      rw [ancestor_meaning, ancestor_meaning, equal]

omit [NeZero count] in
noncomputable def mapValues {next : Ty} (value : Hom (space result) (space next)) :
    Hom (space (populationTy count result)) (space (populationTy count next)) :=
  Space.exponentialMap (Hom.identity (space (.index [count])))
    (Space.productMap value (Hom.identity (space (.real .nonneg))))

omit [NeZero count] in
theorem weights_map {next : Ty} (value : Hom (space result) (space next))
    (draws : (space (populationTy count result)).Carrier) :
    weights count (mapValues count value draws) = weights count draws := by
  apply Hom.ext
  intro index
  rfl

theorem empirical_map {next : Ty} (value : Hom (space result) (space next))
    (draws : (space (populationTy count result)).Carrier) :
    Law.laneEmpirical count next (mapValues count value draws) =
      SFinite.map value (Law.laneEmpirical count result draws) :=
  SFinite.empirical_populationMap value (Nat.pos_of_neZero count) (Law.lanes count result draws)

noncomputable def gatherAt (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier) :
    Hom (space (.tensor [count] (.index [count]))) (space (populationTy count result)) :=
  Hom.comp (meaning (gatherValue count) (gather_safe count))
    (Space.pair (Hom.identity _) (Hom.constant _ _ (draws, input)))

theorem gatherAt_apply (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier)
    (parents : (space (.tensor [count] (.index [count]))).Carrier) (child : Shape.Index [count]) :
    gatherAt count input draws parents child =
      ((draws (parents child)).1,
        Probability.Inference.meanWeight (churchLanes count) (fun index => draws index)) :=
  gather_meaning count input draws parents child

theorem resample_meaning (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier) :
    Laws.embed .prob _ (meaning (resampleProgram count) (resample_safe count) (draws, input)) =
      SFinite.map (gatherAt count input draws)
        (SFinite.ofProbability (meaning (ancestorsProgram count) (ancestors_safe count) (draws, input))) := by
  unfold resampleProgram
  erw [bind_embed_everywhere _ _ (resample_safe count) (ancestors_safe count) (Safe.ret (gather_safe count))]
  apply SFinite.bind_congr rfl
  intro parents
  exact ret_law (gather_safe count) (Safe.ret (gather_safe count)) (parents, draws, input)

theorem gather_map {next : Ty} {other : Ctx}
    (value : Hom (space result) (space next))
    (input : (environment context).Carrier) (otherInput : (environment other).Carrier)
    (draws : (space (populationTy count result)).Carrier) :
    Hom.comp (mapValues count value) (gatherAt count input draws) =
      gatherAt count otherInput (mapValues count value draws) := by
  apply Hom.ext
  intro parents
  apply Hom.ext
  intro child
  change (value ((gatherAt count input draws parents child).1),
      (gatherAt count input draws parents child).2) =
    gatherAt count otherInput (mapValues count value draws) parents child
  simp only [gatherAt_apply]
  rfl

theorem resample_map {next : Ty} {other : Ctx}
    (value : Hom (space result) (space next))
    (input : (environment context).Carrier) (otherInput : (environment other).Carrier)
    (draws : (space (populationTy count result)).Carrier) :
    SFinite.map (mapValues count value)
        (Laws.embed .prob _ (meaning (resampleProgram count) (resample_safe count) (draws, input))) =
      Laws.embed .prob _ (meaning (resampleProgram count) (resample_safe count)
        (mapValues count value draws, otherInput)) := by
  rw [resample_meaning, resample_meaning]
  change Hom.comp (SFinite.map (mapValues count value)) (SFinite.map (gatherAt count input draws)) _ = _
  rw [← SFinite.map_comp, gather_map]
  rw [ancestors_congr count input otherInput draws (mapValues count value draws)
    (weights_map count value draws).symm]

noncomputable def indexed (draws : (space (populationTy count result)).Carrier) :
    (space (populationTy count (.index [count]))).Carrier :=
  Space.pair (Hom.identity (space (.index [count]))) (weights count draws)

noncomputable def values (draws : (space (populationTy count result)).Carrier) :
    Hom (space (.index [count])) (space result) :=
  Hom.comp (Space.first (space result) (space (.real .nonneg))) draws

omit [NeZero count] in
theorem indexed_map (draws : (space (populationTy count result)).Carrier) :
    mapValues count (values count draws) (indexed count draws) = draws := by
  apply Hom.ext
  intro index
  rfl

section

open Ch.Carrier.Space (FirstOrderContext)
open Safe.FirstOrder (FirstOrderInterpretation)

variable {environment : FirstOrderContext context} {firstOrder : Ch.Syntax.FirstOrder result}

theorem resample_firstOrder
    (input : Env Ch.Carrier.Base.base context)
    (draws : Shape.Index [count] → result.denote Ch.Carrier.Base.base × Real.NNReal) :
    SFinite.bind
      (Laws.embed .prob (space (populationTy count result))
        (meaning (resampleProgram count) (resampleFirstOrder count environment firstOrder).safe
          (FirstOrder.Values.ofAtomicEnvironmentHom
            (FirstOrderContext.cons (populationType count firstOrder) environment) (draws, input))))
      (Law.laneEmpirical count result) =
      Law.laneEmpirical count result (Space.Comparison.ofAtomic (populationType count firstOrder) draws) := by
  apply (Kernel.empirical_iff_kernel (o := firstOrder)
    (resampleFirstOrder count environment firstOrder) (draws, input) _).mpr
  rw [Kernel.laneEmpirical_read]
  have initial : Inference.EmpiricalInvariant (churchLanes count)
      (Inference.empirical (churchLanes count) firstOrder.space draws)
      (Measure.Measure.dirac (Inference.populationSpace (Shape.Index [count]) firstOrder.space) draws) :=
    ⟨Measure.Measure.IsProbability.dirac _ _, Measure.Measure.dirac_bind _ _⟩
  have stepped := resample_step_invariant count environment firstOrder input _ _ initial
  rw [Measure.Measure.dirac_bind] at stepped
  exact stepped

theorem resample_index
    (draws : (space (populationTy count (.index [count]))).Carrier) :
    SFinite.bind
      (SFinite.ofProbability
        (meaning (resampleProgram count)
          (resampleFirstOrder count FirstOrderContext.nil (.index [count])).safe (draws, ())))
      (Law.laneEmpirical count (.index [count])) =
      Law.laneEmpirical count (.index [count]) draws := by
  have proof := resample_firstOrder count
    (environment := FirstOrderContext.nil) (firstOrder := .index [count]) ()
    (Space.Comparison.toAtomic (populationType count (.index [count])) draws)
  have inverse := Space.Comparison.ofAtomic_toAtomic (populationType count (.index [count])) draws
  change SFinite.bind (SFinite.ofProbability (meaning (resampleProgram count)
    (resampleFirstOrder count FirstOrderContext.nil (.index [count])).safe
    (Space.Comparison.ofAtomic (populationType count (.index [count]))
      (Space.Comparison.toAtomic (populationType count (.index [count])) draws), ()))) _ = _ at proof
  rw [inverse] at proof
  exact proof

end

theorem unbiased_of_indices
    (indexUnbiased : ∀ draws : (space (populationTy count (.index [count]))).Carrier,
      SFinite.bind (Laws.embed .prob _ (meaning (resampleProgram (context := []) count)
          (resample_safe count) (draws, ()))) (Law.laneEmpirical count (.index [count])) =
        Law.laneEmpirical count (.index [count]) draws)
    (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier) :
    SFinite.bind (Laws.embed .prob _ (meaning (resampleProgram count)
        (resample_safe count) (draws, input))) (Law.laneEmpirical count result) =
      Law.laneEmpirical count result draws := by
  have same := resample_map (context := []) count (values count draws) () input (indexed count draws)
  rw [indexed_map] at same
  rw [← same, SFinite.bind_map]
  have empirical : Hom.comp (Law.laneEmpirical count result) (mapValues count (values count draws)) =
      Hom.comp (SFinite.map (values count draws)) (Law.laneEmpirical count (.index [count])) :=
    Hom.ext fun population => empirical_map count (values count draws) population
  rw [empirical, ← SFinite.map_bind, indexUnbiased]
  exact (empirical_map count (values count draws) (indexed count draws)).symm.trans
    (congrArg (Law.laneEmpirical count result) (indexed_map count draws))


private theorem cases_inl {context : Ctx} {left right result : Ty} {grade : Grade}
    {test : Val context (.sum left right)}
    {first : Code (left :: context) grade result} {second : Code (right :: context) grade result}
    (safe : Safe (.sumCases test first second) Measure.Set.univ)
    (testSafe : Safe test Measure.Set.univ)
    (firstSafe : Safe first Measure.Set.univ) (secondSafe : Safe second Measure.Set.univ)
    (input : (environment context).Carrier) (value : (space left).Carrier)
    (equal : meaning test testSafe input = Sum.inl value) :
    meaning (.sumCases test first second) safe input = meaning first firstSafe (value, input) := by
  rw [sumCases_everywhere _ _ _ safe testSafe firstSafe secondSafe]
  simp only [Space.Operations.sumCases_apply]
  rw [equal]

theorem ancestors_zero_meaning (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier)
    (zero : Inference.totalWeight (churchLanes count) (fun index => draws index) = Real.NNReal.zero) :
    meaning (ancestorsProgram count) (ancestors_safe count) (draws, input) =
      Probability.pure (space (.tensor [count] (.index [count]))) (Hom.identity (space (.index [count]))) := by
  have guard : meaning (positiveTotalValue count) (positive_safe count) (draws, input) = Sum.inl () := by
    rw [positive_meaning, zero, Real.NNReal.toReal_zero]
    have test : Measure.boolIndicator (fun value => Real.Construction.Dedekind.lt value
        Real.Construction.Dedekind.zero) (Ch.Carrier.Base.base.rat 0) = false := by
      change Measure.boolIndicator (fun value => Real.Construction.Dedekind.lt value
        Real.Construction.Dedekind.zero) (Real.Construction.Dedekind.selection.ofRat 0) = false
      simp only [Measure.boolIndicator, decide_eq_false_iff_not, Real.Construction.Dedekind.ofRat_zero]
      exact Real.Construction.Dedekind.lt_irrefl _
    rw [test]
    rfl
  unfold ancestorsProgram
  rw [cases_inl (ancestors_safe count) (positive_safe count)
    (Safe.ret (Safe.tabulate (Safe.var _))) (ancestorDraws_safe count) (draws, input) () guard]
  exact identity_meaning (context := .unit :: populationTy count result :: context) count ((), draws, input)

theorem resample_zero (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier)
    (zero : Inference.totalWeight (churchLanes count) (fun index => draws index) = Real.NNReal.zero) :
    Laws.embed .prob _ (meaning (resampleProgram count) (resample_safe count) (draws, input)) =
      SFinite.pure (space (populationTy count result)) draws := by
  rw [resample_meaning, ancestors_zero_meaning count input draws zero,
    SFinite.ofProbability_pure, SFinite.map_pure]
  apply congrArg (SFinite.pure _)
  apply Hom.ext
  intro index
  rw [gatherAt_apply]
  apply Prod.ext
  · rfl
  · change Inference.meanWeight (churchLanes count) (fun index => draws index) = (draws index).2
    rw [Inference.meanWeight_eq, zero, Real.NNReal.mul_zero]
    exact (Inference.weight_eq_zero zero index).symm

theorem resample_unbiased
    (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier) :
    SFinite.bind (Laws.embed .prob _ (meaning (resampleProgram count)
        (resample_safe count) (draws, input))) (Law.laneEmpirical count result) =
      Law.laneEmpirical count result draws :=
  unbiased_of_indices count (resample_index count) input draws

/-- Resampling is a population step for the kernel that returns its input. -/
@[macro_inline] def stepAt {X : Core.Law.QSpace} {encode : Hom X (environment context)} :
    Step.StepAnswer encode count count
      (Phrase.ret (.var .head) : Code (result :: context) .prob result) :=
  Step.ofSquare (Safe.ret (Safe.var _)) (resample_safe count) fun x draws => by
    unfold Ch.Meaning.Square.Commutes
    rw [Step.sectionLaw_stay]
    exact (SFinite.bind_unit _).trans (resample_unbiased count (encode x) draws).symm

omit [NeZero count] in
theorem squared_safe : Safe (squaredWeightValue (context := context) (ty := result) count)
    Measure.Set.univ :=
  Safe.reduce _ _ (Safe.tabulate (Safe.binary _
    (Safe.projectSecond (Safe.tensorIndex (Safe.var _) (Safe.var _)))
    (Safe.projectSecond (Safe.tensorIndex (Safe.var _) (Safe.var _)))))

omit [NeZero count] in
theorem lowEss_safe (threshold : Probability.Discrete.NNRat) :
    Safe (lowEssValue (context := context) (ty := result) count threshold) Measure.Set.univ :=
  Safe.iteOn
    (Safe.binary _
      (Safe.binary _ (Safe.unary _ (total_safe count)) (Safe.unary _ (total_safe count)))
      (Safe.binary _ (Safe.unary _ (Safe.literal _ _)) (Safe.unary _ (squared_safe count))))
    (Safe.inr Safe.unit) (Safe.inl Safe.unit)

/-- Half a population's lane count, the usual effective-sample-size threshold
for resampling. -/
def halfCount (count : Nat) : Probability.Discrete.NNRat :=
  ⟨Rat.divInt count 2, Rat.divInt_nonneg (Int.natCast_nonneg _) (by decide)⟩

/-- Resampling only when the effective sample size is below a threshold is a
step for the kernel that returns its input: a branch on the population between
leaving it and resampling it. -/
@[macro_inline] def whenStepAt {X : Core.Law.QSpace} {encode : Hom X (environment context)}
    (threshold : Probability.Discrete.NNRat) :
    Step.StepAnswer encode count count
      (Phrase.ret (.var .head) : Code (result :: context) .prob result) where
  exhibit := resampleWhenProgram count threshold
  holds := (Step.branch (lowEss_safe count threshold) Step.stay (stepAt count)).holds

abbrev Policy (count : Nat) [NeZero count] :=
  ∀ {context : Ctx} {result : Ty} {X : Core.Law.QSpace} {encode : Hom X (environment context)},
    Step.StepAnswer encode count count
      (Phrase.ret (.var .head) : Code (result :: context) .prob result)

@[macro_inline] def adaptive (count : Nat) [NeZero count] : Policy count :=
  whenStepAt count (halfCount count)

/-- A resampled population answers what the population did. -/
@[macro_inline] def resampleAt {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} {grade : Grade}
    {source : Code context grade result}
    (population : Core.Law.LawAnswer
      (Law.weightedPopulationAt encode result count) source) :
    Core.Law.LawAnswer
      (Law.weightedPopulationAt encode result count) source :=
  Step.preserve population (stepAt count)

end RePPL.Inference.SMC.Population.Resample

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
