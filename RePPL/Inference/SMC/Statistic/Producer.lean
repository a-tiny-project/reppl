module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Ch.Syntax.Binding.Call

public import RePPL.Inference.SMC.Particle.Gibbs
public import RePPL.Inference.SMC.Prefixes
public import RePPL.Inference.SMC.Statistic.Genealogy
public import RePPL.Ch.Carrier.Reduce
public import RePPL.Ch.Carrier.Kernel.Rows
import Probability.Inference.Selection
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

/-! # The stored run's law

The stored run of `Genealogy` and the template's carried population draw alike:
the same ancestors from the same weights, then a choice per gathered lane from
the statistic alone. This file reads the stored state into the carried
population and shows the read commutes with a row, so the stored run inherits
the population law the template's witness gives.
-/

namespace RePPL.Inference.SMC.Statistic.Producer

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Domain RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Safe.FirstOrder RePPL.Ch.Meaning RePPL.Ch.Meaning.Measurable.Evidence RePPL.Ch.Surface.Derived.Fold RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Kernel RePPL.Ch.Carrier.Reduce RePPL.Ch.Carrier.Scalar RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.Measurable.Substitution RePPL.Inference.SMC.Forms.Population RePPL.Inference.Exact.Weighting RePPL.Inference.Core
open Probability Probability.Measure Probability.Real
open RePPL.Ch.Carrier.Space.FirstOrderContext (cons)

/-! ### Products pushed lane by lane -/

section Products

variable {carrier other γ β : Type} {source : Space carrier} {origin : Space other}
  {between : Space γ} {target : Space β} {grade : Grade}

/-- A finite product whose factors are each another product's factor pushed by
its own function is that product pushed lane by lane. -/
theorem finProduct_lanes :
    (n : Nat) →
      (family : Fin n → GradedKernel origin between grade) →
      (pushed : Fin n → GradedKernel source target grade) →
      (function : Fin n → γ → β) →
      (measurable : ∀ lane, MeasurableMap between target (function lane)) →
      (input : carrier) →
      (otherInput : other) →
      (∀ lane,
        (pushed lane).kernel input =
          ((family lane).kernel otherInput).map (function lane) (measurable lane)) →
      (GradedKernel.finProduct n pushed).kernel input =
        ((GradedKernel.finProduct n family).kernel otherInput).map
          (fun table lane => function lane (table lane))
          (Space.pi_measurable fun lane =>
            MeasurableMap.comp (measurable lane)
              (Space.coordinate_measurable (fun _ : Fin n => between) lane))
  | 0, family, pushed, function, measurable, input, otherInput, _ => by
      show Measure.dirac _ _ = (Measure.dirac _ _).map _ _
      rw [Measure.map_dirac]
      exact congrArg _ (funext fun lane => lane.elim0)
  | n + 1, family, pushed, function, measurable, input, otherInput, equal => by
      change ((GradedKernel.pair (pushed 0) (GradedKernel.finProduct n fun lane => pushed lane.succ)).kernel input).map _ _ =
        (((GradedKernel.pair (family 0) (GradedKernel.finProduct n fun lane => family lane.succ)).kernel otherInput).map _ _).map _ _
      rw [GradedKernel.pair_apply, GradedKernel.pair_apply, Measure.map_comp]
      have split := Measure.prod_map ((family 0).kernel otherInput)
        ((GradedKernel.finProduct n fun lane => family lane.succ).kernel otherInput)
        ((GradedKernel.finProduct n fun lane => family lane.succ).sfinite.measure otherInput)
        (function 0) (fun table lane => function lane.succ (table lane)) (measurable 0)
        (Space.pi_measurable fun lane =>
          MeasurableMap.comp (measurable lane.succ)
            (Space.coordinate_measurable (fun _ : Fin n => between) lane))
      have rest := finProduct_lanes n (fun lane => family lane.succ) (fun lane => pushed lane.succ)
        (fun lane => function lane.succ) (fun lane => measurable lane.succ) input otherInput
        (fun lane => equal lane.succ)
      have joined := split.trans (Particle.Lanes.prod_congr_measures _
        ((GradedKernel.finProduct n fun lane => pushed lane.succ).sfinite.measure input)
        (equal 0).symm rest.symm)
      rw [← joined, Measure.map_comp]
      exact Measure.map_congr_function _ _ _
        (funext fun pair => funext fun lane => by cases lane using Fin.cases <;> rfl)

/-- A product over `[n]` whose factors are each another's pushed by its own
function is that product pushed lane by lane. -/
theorem product_lanes (n : Nat) (family : Shape.Index [n] → GradedKernel origin between grade)
    (pushed : Shape.Index [n] → GradedKernel source target grade)
    (function : Shape.Index [n] → γ → β)
    (measurable : ∀ lane, MeasurableMap between target (function lane)) (input : carrier)
    (otherInput : other)
    (equal : ∀ lane,
      (pushed lane).kernel input =
        ((family lane).kernel otherInput).map (function lane) (measurable lane)) :
    (GradedKernel.product [n] pushed).kernel input =
      ((GradedKernel.product [n] family).kernel otherInput).map
        (fun table lane => function lane (table lane))
        (Space.pi_measurable fun lane =>
          MeasurableMap.comp (measurable lane)
            (Space.coordinate_measurable (fun _ : Shape.Index [n] => between) lane)) := by
  rw [RePPL.Ch.Carrier.Kernel.GradedKernel.product_flat,
    RePPL.Ch.Carrier.Kernel.GradedKernel.product_flat,
    finProduct_lanes (Shape.size [n]) (fun place => family (Shape.unposition [n] place))
      (fun place => pushed (Shape.unposition [n] place))
      (fun place => function (Shape.unposition [n] place))
      (fun place => measurable (Shape.unposition [n] place)) input otherInput
      (fun place => equal (Shape.unposition [n] place)),
    Measure.map_comp, Measure.map_comp]
  exact Measure.map_congr_function _ _ _ rfl

/-- A table's entry at a measurable discrete index is measurable. -/
theorem index_measurable {shape : Shape} {element : Ty} (elementType : FirstOrder element)
    {table : carrier → Shape.Index shape → element.denote base}
    {index : carrier → Shape.Index shape}
    (tableM : MeasurableMap source (FirstOrder.tensor shape elementType).space table)
    (indexM : MeasurableMap source (FirstOrder.index shape).space index) :
    MeasurableMap source elementType.space fun input => table input (index input) := by
  have environment : FirstOrderContext [.index shape, .tensor shape element] :=
    ⟨.index shape, .tensor shape elementType, trivial⟩
  let value : Val [.index shape, .tensor shape element] element :=
    .tensorIndex (.var (.tail .head)) (.var .head)
  have pure : Core.Pure value := by
    simp only [value, Core.Pure, Phrase.admitted, Ty.total, elementType.total, Bool.and_self]
  have composed : MeasurableMap source elementType.space
      (fun input => value.eval base pure (index input, table input, ())) :=
    MeasurableMap.comp (valueMeasurable environment elementType value pure)
      (Space.pair_measurable indexM (Space.pair_measurable tableM (MeasurableMap.constant _ _ ())))
  have same : (fun input => value.eval base pure (index input, table input, ())) =
      fun input => table input (index input) :=
    funext fun input => by simp only [value, phrase_eval, Var.get]
  rw [← same]
  exact @composed

end Products
/-! ### Ancestors read only weights -/

section Ancestors

variable {context context' : Ctx} {ty ty' : Ty} {count : Nat} [NeZero count]

/-- Populations with equal weights have equal totals. -/
theorem totalWeight_read {α α' ι : Type} (lanes : Inference.Lanes ι) {draws : ι → α × NNReal}
    {draws' : ι → α' × NNReal} (same : ∀ lane, (draws lane).2 = (draws' lane).2) :
    Inference.totalWeight lanes draws = Inference.totalWeight lanes draws' := by
  simp only [Inference.totalWeight, same]

/-- Populations with equal weights have equal means. -/
theorem meanWeight_read {α α' ι : Type} (lanes : Inference.Lanes ι) {draws : ι → α × NNReal}
    {draws' : ι → α' × NNReal} (same : ∀ lane, (draws lane).2 = (draws' lane).2) :
    Inference.meanWeight lanes draws = Inference.meanWeight lanes draws' := by
  rw [Inference.meanWeight_eq, Inference.meanWeight_eq, totalWeight_read lanes same]

/-- Ancestors depend only on whether the total vanishes and on the categorical law
of the weights: populations of any values that agree there, in any environment,
have one ancestor law. -/
theorem ancestors_read (environment : FirstOrderContext context) (result : FirstOrder ty)
    (environment' : FirstOrderContext context') (result' : FirstOrder ty')
    (input : Env base context) (input' : Env base context')
    (draws : Shape.Index [count] → ty.denote base × NNReal)
    (draws' : Shape.Index [count] → ty'.denote base × NNReal)
    (zeros : Inference.totalWeight (churchLanes count) draws = NNReal.zero ↔
      Inference.totalWeight (churchLanes count) draws' = NNReal.zero)
    (law : Analysis.categorical (churchLanes count).list (fun lane => (draws lane).2) =
      Analysis.categorical (churchLanes count).list fun lane => (draws' lane).2) :
    ancestorKernel count environment result input draws =
      ancestorKernel count environment' result' input' draws' := by
  by_cases zero : Inference.totalWeight (churchLanes count) draws = NNReal.zero
  · rw [ancestors_zero count environment result input draws zero,
      ancestors_zero count environment' result' input' draws' (zeros.mp zero)]
  · have zero' : Inference.totalWeight (churchLanes count) draws' ≠ NNReal.zero := fun vanishes =>
      zero (zeros.mpr vanishes)
    refine (sectionAt_apply _ input draws).trans
      (Eq.trans ?_ (sectionAt_apply _ input' draws').symm)
    refine (FirstOrderInterpretation.kernel_sumCases_apply .unit .unit
        (ancestorsFirstOrder count environment result) (ancestorsIdentity count environment result)
        (ancestorsDraws count environment result)
        (positiveTotalEvidence count environment result).pure (draws, input)).trans
      (Eq.trans ?_
        (FirstOrderInterpretation.kernel_sumCases_apply .unit .unit
          (ancestorsFirstOrder count environment' result')
          (ancestorsIdentity count environment' result') (ancestorsDraws count environment' result')
          (positiveTotalEvidence count environment' result').pure (draws', input')).symm)
    rw [positiveTotal_eval_positive count _ draws input zero,
      positiveTotal_eval_positive count _ draws' input' zero']
    let lane := (ancestorDrawFirstOrder count environment result).rename
      (Renaming.lift (Renaming.weaken .unit))
      (FirstOrderContext.cons (.index [count])
        (FirstOrderContext.cons .unit
          (FirstOrderContext.cons (populationType count result) environment)))
    let lane' := (ancestorDrawFirstOrder count environment' result').rename
      (Renaming.lift (Renaming.weaken .unit))
      (FirstOrderContext.cons (.index [count])
        (FirstOrderContext.cons .unit
          (FirstOrderContext.cons (populationType count result') environment')))
    change (ancestorsDraws count environment result).kernel ((), draws, input) =
      (ancestorsDraws count environment' result').kernel ((), draws', input')
    rw [FirstOrderInterpretation.kernel_vmap_apply (.index [count]) _ lane (show Pure
          (.tabulate (.var .head) :
            (context, populationTy count ty, Ty.unit) ⊢ (Fin [count])^[count])
          from rfl), FirstOrderInterpretation.kernel_vmap_apply (.index [count]) _ lane' (show Pure
          (.tabulate (.var .head) :
            (context', populationTy count ty', Ty.unit) ⊢ (Fin [count])^[count])
          from rfl)]
    refine GradedKernel.product_congr_at [count] _ _ _ _ fun child => ?_
    simp only [phrase_eval, Var.get]
    change lane.kernel (child, (), draws, input) = lane'.kernel (child, (), draws', input')
    rw [FirstOrderInterpretation.kernel_rename_apply lane
        (ancestorDrawFirstOrder count environment result),
      FirstOrderInterpretation.kernel_rename_apply lane'
        (ancestorDrawFirstOrder count environment' result'),
      Renaming.eval_lift, Renaming.eval_weaken, Renaming.eval_lift, Renaming.eval_weaken,
      ancestorDraw_apply count environment result input draws child zero,
      ancestorDraw_apply count environment' result' input' draws' child zero']
    exact law

/-- The ancestors read a population's weights and nothing else: populations of any
values with equal weights, in any environment, have one ancestor law. -/
theorem ancestors_weights (environment : FirstOrderContext context) (result : FirstOrder ty)
    (environment' : FirstOrderContext context') (result' : FirstOrder ty')
    (input : Env base context) (input' : Env base context')
    (draws : Shape.Index [count] → ty.denote base × NNReal)
    (draws' : Shape.Index [count] → ty'.denote base × NNReal)
    (same : ∀ lane, (draws lane).2 = (draws' lane).2) :
    ancestorKernel count environment result input draws =
      ancestorKernel count environment' result' input' draws' :=
  ancestors_read environment result environment' result' input input' draws draws'
    (by rw [totalWeight_read (churchLanes count) same]) (by simp only [same])

/-- A population with every weight scaled by a common factor. -/
noncomputable def scaled {α ι : Type} (factor : NNReal) (draws : ι → α × NNReal) : ι → α × NNReal :=
  fun lane => ((draws lane).1, NNReal.mul factor (draws lane).2)

/-- A common factor scales the total. -/
theorem totalWeight_scaled {α ι : Type} (lanes : Inference.Lanes ι) (factor : NNReal)
    (draws : ι → α × NNReal) :
    Inference.totalWeight lanes (scaled factor draws) =
      NNReal.mul factor (Inference.totalWeight lanes draws) :=
  NNReal.semiring.listSum_map_mul_left _ _ _

/-- A common factor scales the mean. -/
theorem meanWeight_scaled {α ι : Type} (lanes : Inference.Lanes ι) (factor : NNReal)
    (draws : ι → α × NNReal) :
    Inference.meanWeight lanes (scaled factor draws) =
      NNReal.mul factor (Inference.meanWeight lanes draws) := by
  rw [Inference.meanWeight_eq, Inference.meanWeight_eq, totalWeight_scaled, ← NNReal.mul_assoc,
    NNReal.mul_comm lanes.share factor, NNReal.mul_assoc]

/-- A nonzero common factor keeps the ancestor law. -/
theorem ancestors_scale (environment : FirstOrderContext context) (result : FirstOrder ty)
    (input : Env base context) (draws : Shape.Index [count] → ty.denote base × NNReal)
    {factor : NNReal} (nonzero : factor ≠ NNReal.zero) :
    ancestorKernel count environment result input (scaled factor draws) =
      ancestorKernel count environment result input draws :=
  ancestors_read environment result environment result input input _ _ (by
      rw [totalWeight_scaled, NNReal.mul_eq_zero_iff]
      exact ⟨fun held => held.resolve_left nonzero, .inr⟩) (Analysis.categorical_scale _ nonzero _)

/-- Each child at its ancestor's value and the population's mean weight. -/
noncomputable def gathered (draws : Shape.Index [count] → ty.denote base × NNReal)
    (parents : Shape.Index [count] → Shape.Index [count]) :
    Shape.Index [count] → ty.denote base × NNReal :=
  fun child => ((draws (parents child)).1, Inference.meanWeight (churchLanes count) draws)

/-- The gather's term computes `gathered`. -/
theorem gather_eval (environment : FirstOrderContext context) (result : FirstOrder ty)
    (pure : Pure (gatherValue (ty := ty) (context := context) count))
    (parents : Shape.Index [count] → Shape.Index [count])
    (draws : Shape.Index [count] → ty.denote base × NNReal) (input : Env base context) :
    (gatherValue count).eval base pure (parents, draws, input) = gathered draws parents := by
  funext child
  have environmentValue : Renaming.eval base
        (Renaming.comp (Renaming.weaken (.tensor [count] (.index [count])))
          (Renaming.weaken (.index [count])))
        ((child, parents, draws, input) : Env base
          (.index [count] ::
            .tensor [count] (.index [count]) ::
            populationTy count ty ::
            context)) = (draws, input) := by
    apply Env.ext
    intro selected boundVar
    simp only [Renaming.eval, Var.get_tabulate]
    cases boundVar <;> rfl
  simp only [gatherValue, phrase_eval, Var.get]
  change ((draws (parents child)).1, ((meanWeightValue count).rename
      (Renaming.comp (Renaming.weaken (.tensor [count] (.index [count])))
        (Renaming.weaken (.index [count])))).eval base _ (child, parents, draws, input)) =
    ((draws (parents child)).1, Inference.meanWeight (churchLanes count) draws)
  rw [Phrase.eval_rename]
  simp only [JDen.comap]
  rw [environmentValue, meanWeight_eval count (meanWeightEvidence count environment result).pure]

end Ancestors

/-! ### A measure's support past a map -/

/-! ### The draw, factored -/

section Draw

variable {context : Ctx} {row stat choice report : Ty} {count : Nat} [NeZero count]

/-- A lane's proposal law at a fixed row and statistic. -/
noncomputable def proposal {propose : Code (row :: stat :: context) .prob choice}
    (environment : FirstOrderContext context) (rowType : FirstOrder row)
    (statType : FirstOrder stat) (choiceType : FirstOrder choice)
    (proposeI : FirstOrderInterpretation
      (FirstOrderContext.cons rowType (FirstOrderContext.cons statType environment)) choiceType
      propose)
    (r : row.denote base) (statistics : Shape.Index [count] → stat.denote base)
    (ρ : Env base context) (lane : Shape.Index [count]) :
    GradedKernel (Space.discrete Unit) choiceType.space .prob :=
  proposeI.graded.precomp (fun _ => (r, statistics lane, ρ)) (MeasurableMap.constant _ _ _)

/-- Every lane's choice, drawn apart at the given statistics. -/
noncomputable def choices {propose : Code (row :: stat :: context) .prob choice}
    (environment : FirstOrderContext context) (rowType : FirstOrder row)
    (statType : FirstOrder stat) (choiceType : FirstOrder choice)
    (proposeI : FirstOrderInterpretation
      (FirstOrderContext.cons rowType (FirstOrderContext.cons statType environment)) choiceType
      propose)
    (r : row.denote base) (statistics : Shape.Index [count] → stat.denote base)
    (ρ : Env base context) : Measure (Space.pi fun _ : Shape.Index [count] => choiceType.space) :=
  (GradedKernel.product [count]
      (proposal environment rowType statType choiceType proposeI r statistics ρ)).kernel
    ()

variable {lanes : Genealogy.Lanes count context row stat choice report}
  {environment : FirstOrderContext context} {rowType : FirstOrder row} {statType : FirstOrder stat}
  {choiceType : FirstOrder choice} {reportType : FirstOrder report}
  (reading : lanes.Reading environment rowType statType choiceType reportType)

/-- **The draw, factored.** The ancestors from the population's weights, then
every lane's choice apart at its gathered statistic. -/
theorem draw_factor (r : row.denote base) (pop : (populationTy count stat).denote base)
    (ρ : Env base context) :
    ∃ K : Kernel (FirstOrder.tensor [count] (.index [count])).space (Genealogy.Lanes.drawnType count statType choiceType).space,
      reading.draw_meaning.kernel (r, pop, ρ) =
          (ancestorKernel count environment statType ρ pop).bind K ∧
        ∀ parents,
          K parents =
            (choices environment rowType statType choiceType reading.proposeI r
                (fun lane => (gathered pop parents lane).1) ρ).map
              (fun table => (parents, gathered pop parents, table))
              (Space.pair_measurable (MeasurableMap.constant _ _ _)
                (Space.pair_measurable (MeasurableMap.constant _ _ _)
                  (MeasurableMap.identity _))) := by
  have statTotal := statType.total
  have choiceTotal := choiceType.total
  have recordE := FirstOrderContext.cons (populationType count statType) environment
  have parentsE := FirstOrderContext.cons (.tensor [count] (.index [count]))
    (FirstOrderContext.cons rowType recordE)
  have gatheredE := FirstOrderContext.cons (populationType count statType) parentsE
  have choicesE := FirstOrderContext.cons (.tensor [count] choiceType) gatheredE
  have gatherP : Core.Pure ((gatherValue count (ty := stat)).rename
    (Renaming.lift (Renaming.weaken row)) :
    Val (.tensor [count] (.index [count]) :: row :: populationTy count stat :: context) _) :=
    (Phrase.admitted_rename _ _).trans (gatherEvidence count environment statType).pure
  have returnedP : Core.Pure (Phrase.pair (.var (.tail (.tail .head)))
    (.pair (.var (.tail .head)) (.var .head)) :
    Val
      (.tensor [count] choice ::
        populationTy count stat ::
        .tensor [count] (.index [count]) ::
        row ::
        populationTy count stat ::
        context)
      (Genealogy.Drawn count stat choice)) := by
    simp only [Core.Pure, Phrase.admitted, Ty.total, statTotal, choiceTotal, Bool.and_self]
  have valuesP : Core.Pure (Phrase.var .head : Val
    (populationTy count stat ::
      .tensor [count] (.index [count]) ::
      row ::
      populationTy count stat ::
      context)
    (populationTy count stat)) := by
    simp only [Core.Pure, Phrase.admitted, Ty.total, statTotal, Bool.and_self]
  have inner : FirstOrderInterpretation
      (FirstOrderContext.cons (.product statType (.real .nonneg)) gatheredE) choiceType
      (lanes.propose.call Genealogy.Lanes.drawSite) :=
    reading.proposeI.call _ Genealogy.Lanes.drawSite
      (Genealogy.Lanes.safe_images reading.drawSite_pure)
  have proposed : FirstOrderInterpretation gatheredE (.tensor [count] choiceType)
      (.vmap (.var .head) (lanes.propose.call Genealogy.Lanes.drawSite)) :=
    FirstOrderInterpretation.vmap (.product statType (.real .nonneg)) valuesP inner
  have returned : FirstOrderInterpretation choicesE
      (Genealogy.Lanes.drawnType count statType choiceType) (.ret _) :=
    FirstOrderInterpretation.ret returnedP
  have chosen : FirstOrderInterpretation gatheredE
      (Genealogy.Lanes.drawnType count statType choiceType)
      (.bind (.vmap (.var .head) (lanes.propose.call Genealogy.Lanes.drawSite)) (.ret _)) :=
    FirstOrderInterpretation.bind (a := .tensor [count] choiceType) proposed returned
  have gatherI : FirstOrderInterpretation parentsE (populationType count statType) (.ret _) :=
    FirstOrderInterpretation.ret gatherP
  have body : FirstOrderInterpretation parentsE
      (Genealogy.Lanes.drawnType count statType choiceType)
      (.bind (.ret _)
        (.bind (.vmap (.var .head) (lanes.propose.call Genealogy.Lanes.drawSite)) (.ret _))) :=
    FirstOrderInterpretation.bind (a := populationType count statType) gatherI chosen
  refine ⟨body.kernel.precomp (fun a => (a, r, pop, ρ))
      (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _)),
    ?_, fun parents => ?_⟩
  · refine (FirstOrderInterpretation.kernel_bind_apply (.tensor [count] (.index [count]))
        reading.draw_meaning body (r, pop, ρ)).trans
      ?_
    have sourced : (reading.draw_meaning.source (a := .tensor [count] (.index [count]))).kernel
          (r, pop, ρ) = ancestorKernel count environment statType ρ pop := by
      rw [FirstOrderInterpretation.kernel_rename_apply
          (reading.draw_meaning.source (a := .tensor [count] (.index [count])))
          (ancestorsFirstOrder count environment statType),
        Renaming.eval_weaken]
      exact (sectionAt_apply _ ρ pop).symm
    rw [sourced]
  · rw [Kernel.precomp_apply,
      FirstOrderInterpretation.kernel_ret_bind (populationType count statType) gatherP body chosen
        (parents, r, pop, ρ)]
    have gatheredEval :
        ((gatherValue count (ty := stat)).rename (Renaming.lift (Renaming.weaken row))).eval base
              gatherP (parents, r, pop, ρ) = gathered pop parents := by
      rw [Phrase.eval_rename]
      simp only [JDen.comap]
      rw [Renaming.eval_lift, Renaming.eval_weaken]
      exact gather_eval environment statType (gatherEvidence count environment statType).pure
        parents pop ρ
    have returnedM : MeasurableMap (FirstOrder.tensor [count] choiceType).space
        (Genealogy.Lanes.drawnType count statType choiceType).space (fun point =>
          Phrase.eval base _ returnedP (point, gathered pop parents, parents, r, pop, ρ)) :=
      MeasurableMap.comp
        (valueMeasurable choicesE (Genealogy.Lanes.drawnType count statType choiceType) _ returnedP)
        (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _))
    rw [gatheredEval,
      FirstOrderInterpretation.kernel_bind_ret (.tensor [count] choiceType) returnedP chosen
        returned (gathered pop parents, parents, r, pop, ρ) returnedM]
    have vmapped : (chosen.source (a := .tensor [count] choiceType)).kernel
          (gathered pop parents, parents, r, pop, ρ) =
        choices environment rowType statType choiceType reading.proposeI r
          (fun lane => (gathered pop parents lane).1) ρ := by
      rw [FirstOrderInterpretation.kernel_vmap_apply (.product statType (.real .nonneg)) _ inner
          valuesP]
      refine GradedKernel.product_congr_at [count] _ _ _ _ fun lane => ?_
      simp only [phrase_eval, Var.get]
      change inner.kernel (gathered pop parents lane, gathered pop parents, parents, r, pop, ρ) =
        reading.proposeI.kernel (r, (gathered pop parents lane).1, ρ)
      rw [FirstOrderInterpretation.kernel_call_apply inner reading.proposeI reading.drawSite_pure
          (Genealogy.Lanes.safe_images reading.drawSite_pure)]
      refine congrArg (fun input => reading.proposeI.kernel input) ?_
      apply Env.ext
      intro ty boundVar
      simp only [RePPL.Ch.Syntax.Binding.Substitution.eval, Var.get_tabulate]
      match boundVar with
      | .head | .tail .head | .tail (.tail _) =>
        simp only [Genealogy.Lanes.drawSite, Assignment.substitution, Assignment.get_cons_head, Assignment.get_cons_tail,
    Assignment.get_base, Substitution.ofRenaming, Renaming.shift_cons, Renaming.shift_nil, phrase_eval, Var.get]
    rw [vmapped]
    exact Measure.map_congr_function _ _ _ (funext fun _ => by simp only [phrase_eval, Var.get])

end Draw

/-! ### The prefix step, factored -/

section Prefix

variable {context : Ctx} {row state : Ty} {count : Nat} [NeZero count]
  {environment : FirstOrderContext context} {rowType : FirstOrder row}
  {stateType : FirstOrder state}
  {sampler : Code (state :: row :: context) .prob (.product state (.real .nonneg))}
  (samplerI : FirstOrderInterpretation
    (FirstOrderContext.cons stateType (FirstOrderContext.cons rowType environment))
    (.product stateType (.real .nonneg)) sampler)

/-- The prefix step's lanes: the population's own lane program. -/
theorem propagatedI (count : Nat) (environment : FirstOrderContext context)
    (rowType : FirstOrder row) (stateType : FirstOrder state)
    {sampler : Code (state :: row :: context) .prob (.product state (.real .nonneg))}
    (samplerI : FirstOrderInterpretation
      (FirstOrderContext.cons stateType (FirstOrderContext.cons rowType environment))
      (.product stateType (.real .nonneg)) sampler) :
    FirstOrderInterpretation
      (FirstOrderContext.cons (populationType count stateType)
        (FirstOrderContext.cons rowType environment))
      (populationType count stateType)
      (laneProgram count (Weighted.Compose.reweightCode sampler)) :=
  laneProgramFirstOrder (FirstOrderContext.cons rowType environment) stateType stateType count
    (Weighted.Compose.reweightCodeFirstOrder (FirstOrderContext.cons rowType environment)
      stateType stateType samplerI)

/-- The prefix step: the ancestors from the carried population's weights, then its
lanes at the gathered population. -/
theorem prefix_factor (r : row.denote base) (pop : (populationTy count state).denote base)
    (ρ : Env base context) :
    ∃ Q : Kernel (FirstOrder.tensor [count] (.index [count])).space (populationType count stateType).space,
      (Prefixes.prefixPopulationStep_firstOrder (count := count) (environment := environment)
              (rowType := rowType) (stateType := stateType) samplerI).kernel
            (r, pop, ρ) =
          (ancestorKernel count (FirstOrderContext.cons rowType environment) stateType (r, ρ)
              pop).bind
            Q ∧
        ∀ parents,
          Q parents =
            (propagatedI count environment rowType stateType samplerI).kernel
              (gathered pop parents, r, ρ) := by
  have sampled := resampleFirstOrder count (FirstOrderContext.cons rowType environment) stateType
  have composed := thenFirstOrder (FirstOrderContext.cons rowType environment)
    (populationType count stateType) sampled
    (propagatedI count environment rowType stateType samplerI)
  have gatherM : MeasurableMap (FirstOrder.tensor [count] (.index [count])).space
      (populationType count stateType).space (gathered pop) := by
    rw [populationType_space]
    exact MeasurableMap.comp (Inference.resample_measurable (churchLanes count) stateType.space)
      (Kernel.pair_left_measurable
        (source := Inference.populationSpace (Shape.Index [count]) stateType.space) pop)
  refine ⟨(sectionAt (propagatedI count environment rowType stateType samplerI).kernel
        (r, ρ)).precomp
      (gathered pop) gatherM,
    ?_, fun parents => ?_⟩
  · refine (FirstOrderInterpretation.kernel_rename_apply
        (Prefixes.prefixPopulationStep_firstOrder (count := count) (environment := environment)
          (rowType := rowType) (stateType := stateType) samplerI)
        composed (r, pop, ρ)).trans
      ?_
    rw [Prefixes.rowSwap_eval]
    refine (sectionAt_apply composed.kernel (r, ρ) pop).symm.trans ?_
    rw [then_kernel (FirstOrderContext.cons rowType environment) (populationType count stateType)
        composed sampled (propagatedI count environment rowType stateType samplerI),
      Kernel.comp_apply, sectionAt_apply]
    erw [FirstOrderInterpretation.kernel_bind_ret (.tensor [count] (.index [count]))
        (gatherEvidence count (FirstOrderContext.cons rowType environment) stateType).pure sampled
        (FirstOrderInterpretation.ret (gatherEvidence count (FirstOrderContext.cons rowType environment) stateType).pure) (pop, r, ρ)
        (MeasurableMap.comp (gatherEvidence count (FirstOrderContext.cons rowType environment) stateType).measurable
          (section_pair_measurable
            (environment := FirstOrderContext.cons (populationType count stateType) (FirstOrderContext.cons rowType environment))
            (FirstOrder.tensor [count] (.index [count])).space (pop, r, ρ)))]
    refine (Measure.bind_map _ _ _ _).trans (congrArg _ (Kernel.ext fun parents => ?_))
    erw [Kernel.precomp_apply, Kernel.precomp_apply,
      gather_eval (FirstOrderContext.cons rowType environment) stateType _ parents pop (r, ρ)]
    exact (sectionAt_apply (propagatedI count environment rowType stateType samplerI).kernel (r, ρ)
      (gathered pop parents)).symm
  · exact sectionAt_apply (propagatedI count environment rowType stateType samplerI).kernel (r, ρ)
      (gathered pop parents)

omit [NeZero count] in
theorem scaledLane_measurable (stateType : FirstOrder state) (factor : NNReal) :
    MeasurableMap (FirstOrder.product stateType (.real .nonneg)).space
      (FirstOrder.product stateType (.real .nonneg)).space
      (fun draw => (draw.1, NNReal.mul factor draw.2)) := by
  change MeasurableMap (Space.product stateType.space (realSpace .nonneg))
    (Space.product stateType.space (realSpace .nonneg)) _

  exact Inference.scale_weight_measurable stateType.space factor

omit [NeZero count] in
/-- The prefix step's lanes, when each lane's sampler is a common factor pushed
by its own function, are that factor's product pushed lane by lane with the
incoming weight scaling. -/
theorem propagated_lanes {γ : Type} {between : Space γ}
    (family : Shape.Index [count] → GradedKernel (Space.discrete Unit) between .prob)
    (function : Shape.Index [count] → γ → state.denote base × NNReal)
    (measurable : ∀ lane,
      MeasurableMap between (FirstOrder.product stateType (.real .nonneg)).space (function lane))
    (pop : (populationTy count state).denote base) (r : row.denote base) (ρ : Env base context)
    (law : ∀ lane,
      samplerI.kernel ((pop lane).1, r, ρ) =
        ((family lane).kernel ()).map (function lane) (measurable lane)) :
    (propagatedI count environment rowType stateType samplerI).kernel (pop, r, ρ) =
      ((GradedKernel.product [count] family).kernel ()).map
        (fun table lane =>
          ((function lane (table lane)).1, NNReal.mul (pop lane).2 (function lane (table lane)).2))
        (Space.pi_measurable fun lane =>
          MeasurableMap.comp
            (MeasurableMap.comp (scaledLane_measurable stateType (pop lane).2) (measurable lane))
            (Space.coordinate_measurable (fun _ : Shape.Index [count] => between) lane)) := by
  have valuesP : Pure (Phrase.var .head : Val (populationTy count state :: row :: context)
    (populationTy count state)) := (populationType count stateType).total
  have reweighted := Weighted.Compose.reweightCodeFirstOrder
    (FirstOrderContext.cons rowType environment) stateType stateType samplerI
  have body := reweighted.rename (Renaming.lift (Renaming.weaken (populationTy count state)))
    (FirstOrderContext.cons (.product stateType (.real .nonneg))
      (FirstOrderContext.cons (populationType count stateType)
        (FirstOrderContext.cons rowType environment)))
  refine (FirstOrderInterpretation.kernel_vmap_apply (.product stateType (.real .nonneg))
      (propagatedI count environment rowType stateType samplerI) body valuesP (pop, r, ρ)).trans
    ?_
  refine product_lanes count family _
    (fun lane value => (((function lane value).1, NNReal.mul (pop lane).2 (function lane value).2)))
    (fun lane =>
      MeasurableMap.comp (scaledLane_measurable stateType (pop lane).2) (measurable lane))
    _ () fun lane => ?_
  simp only [phrase_eval, Var.get]
  change body.kernel (pop lane, pop, r, ρ) = _
  rw [FirstOrderInterpretation.kernel_rename_apply body reweighted, Renaming.eval_lift,
    Renaming.eval_weaken, ← sectionAt_apply reweighted.kernel (r, ρ) (pop lane), sectionAt_apply]
  erw [FirstOrderInterpretation.kernel_bind_ret (.product stateType (.real .nonneg))
    (Weighted.Compose.multiplyWeights_pure stateType stateType) reweighted
    (FirstOrderInterpretation.ret (Weighted.Compose.multiplyWeights_pure stateType stateType)) (pop lane, r, ρ)
    (MeasurableMap.comp (Weighted.Compose.multiplyWeights_measurable (FirstOrderContext.cons rowType environment) stateType stateType)
      (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _)))]
  erw [FirstOrderInterpretation.kernel_subst_apply _ samplerI
    (valueSubstitution_pure (FirstOrderContext.cons rowType environment) stateType) valueSubstitution_safe
    (pop lane, r, ρ), valueSubstitution_eval, law, Measure.map_comp]
  exact Measure.map_congr_function _ _ _
    (funext
      fun _ => by
        simp only [Weighted.Compose.multiplyWeights, phrase_eval, Var.get] <;> rfl)

end Prefix

/-! ### The template's sampler as a map -/

section Sampler

variable {context : Ctx} {row path stat choice label : Ty} {environment : FirstOrderContext context}
  {rowType : FirstOrder row} {pathType : FirstOrder path} {statType : FirstOrder stat}
  {choiceType : FirstOrder choice} {labelType : FirstOrder label}
  {source : Contract.Source context row path label}
  {terms : Contract.Terms context row path stat choice label} {rows : Val context (.list row)}
  {rowsP : Pure rows}
  (witness : Contract.Witness source terms rows rowsP environment rowType pathType statType
    choiceType labelType)

/-- A lane's next carried state and weight at a choice, read from the witness's terms. -/
noncomputable def proposedLane (current : (Contract.Terms.Carried stat path).denote base)
    (r : row.denote base) (ρ : Env base context) (c : choice.denote base) :
    (Contract.Terms.Carried stat path).denote base × NNReal :=
  ((terms.next source).eval base witness.next_pure (c, current, r, ρ),
    terms.laneWeight.eval base witness.laneWeight_pure (c, current, r, ρ))

/-- A lane's next state is measurable in its choice. -/
theorem proposedLane_measurable (current : (Contract.Terms.Carried stat path).denote base)
    (r : row.denote base) (ρ : Env base context) :
    MeasurableMap choiceType.space
      (FirstOrder.product (.product statType pathType) (.real .nonneg)).space
      (proposedLane witness current r ρ) :=
  have environment' := FirstOrderContext.cons choiceType
    (FirstOrderContext.cons (.product statType pathType)
      (FirstOrderContext.cons rowType environment))
  Space.pair_measurable
    (MeasurableMap.comp
      (valueMeasurable environment' (.product statType pathType) _ witness.next_pure)
      (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _)))
    (MeasurableMap.comp (valueMeasurable environment' (.real .nonneg) _ witness.laneWeight_pure)
      (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _)))

/-- The lane's sampler is its proposal pushed to the next state and weight. -/
theorem sampler_map
    (samplerI : FirstOrderInterpretation
      (FirstOrderContext.cons (.product statType pathType)
        (FirstOrderContext.cons rowType environment))
      (.product (.product statType pathType) (.real .nonneg)) (terms.laneSampler source))
    (r : row.denote base) (current : (Contract.Terms.Carried stat path).denote base)
    (ρ : Env base context) :
    samplerI.kernel (current, r, ρ) =
      (witness.proposeI.kernel (r, current.1, ρ)).map (proposedLane witness current r ρ)
        (proposedLane_measurable witness current r ρ) := by
  obtain ⟨K, bound, point⟩ := witness.sampler_factor samplerI r current ρ
  have deterministic : K =
      Kernel.deterministic (proposedLane witness current r ρ)
        (proposedLane_measurable witness current r ρ) := Kernel.ext fun c =>
    (point c).trans (Kernel.deterministic_apply (proposedLane witness current r ρ)
      (proposedLane_measurable witness current r ρ) c).symm
  rw [bound, deterministic]
  exact Measure.bind_deterministic _ _ _

end Sampler

/-! ### The finish, read pointwise -/

section Finish

variable {context : Ctx} {row stat choice report : Ty} {count : Nat} [NeZero count]
  {lanes : Genealogy.Lanes count context row stat choice report}
  {environment : FirstOrderContext context} {rowType : FirstOrder row} {statType : FirstOrder stat}
  {choiceType : FirstOrder choice} {reportType : FirstOrder report}
  (reading : lanes.Reading environment rowType statType choiceType reportType)

include reading

/-- Every lane's outcome is its contribution and fit at its site. -/
theorem outcomes_eval {state : Ty} (d : (Genealogy.Drawn count stat choice).denote base)
    (r : row.denote base) (s : state.denote base) (ρ : Env base context)
    (lane : Shape.Index [count]) :
    lanes.outcomes.eval base reading.outcomes_pure (d, r, s, ρ) lane =
      (lanes.contribution.eval base reading.contributionP (d.2.2 lane, r, (d.2.1 lane).1, ρ),
        lanes.fits.eval base reading.fitsP (d.2.2 lane, r, (d.2.1 lane).1, ρ)) := by
  simp only [Genealogy.Lanes.outcomes, phrase_eval]
  rw [eval_call_pure reading.contributionP _ reading.laneSite_pure,
    eval_call_pure reading.fitsP _ reading.laneSite_pure]
  simp only [Genealogy.Lanes.laneSite, Substitution.eval, Env.tabulate, Assignment.substitution,
    Assignment.get_cons_head, Assignment.get_cons_tail, Assignment.get_base,
    Substitution.ofRenaming, Renaming.shift_cons, Renaming.shift_nil, phrase_eval, Var.get,
    Env.tabulate_get]

/-- A lane's value at its site, read past one more binding. -/
theorem laneValue_eval {state ty fresh : Ty} {value : Val (choice :: row :: stat :: context) ty}
    (valueP : Pure value)
    (renamedP : Pure ((value.call Genealogy.Lanes.laneSite).rename
      (Renaming.lift (Renaming.weaken fresh)) :
      Val (.index [count] :: fresh :: Genealogy.Drawn count stat choice :: row :: state :: context)
        ty))
    (lane : Shape.Index [count]) (outs : fresh.denote base)
    (d : (Genealogy.Drawn count stat choice).denote base) (r : row.denote base)
    (s : state.denote base) (ρ : Env base context) :
    ((value.call Genealogy.Lanes.laneSite).rename (Renaming.lift (Renaming.weaken fresh))).eval base
        renamedP (lane, outs, d, r, s, ρ) =
      value.eval base valueP (d.2.2 lane, r, (d.2.1 lane).1, ρ) := by
  rw [Phrase.eval_rename]
  simp only [JDen.comap]
  rw [Renaming.eval_lift, Renaming.eval_weaken, eval_call_pure valueP _ reading.laneSite_pure]
  simp only [Genealogy.Lanes.laneSite, Substitution.eval, Env.tabulate, Assignment.substitution,
    Assignment.get_cons_head, Assignment.get_cons_tail, Assignment.get_base,
    Substitution.ofRenaming, Renaming.shift_cons, Renaming.shift_nil, phrase_eval, Var.get,
    Env.tabulate_get]

open Classical in
/-- One at a positive weight, and zero at no weight. -/
noncomputable def alive (weight : NNReal) : NNReal :=
  if weight = NNReal.zero then NNReal.zero else NNReal.one

omit reading in
/-- The core's test of a gathered weight says which of `alive`'s values it takes. -/
theorem alive_test (weight : NNReal) :
    (BinaryOp.eval base (BinaryOp.lt .all)
            (LiteralForm.denote base (place := .top) (.real .all) (⟨0, rfl⟩ : RatIn .all))
            (UnaryOp.eval base (UnaryOp.widen (d := .nonneg) (e := .all) rfl) weight) = false ∧
        alive weight = NNReal.zero) ∨
      (BinaryOp.eval base (BinaryOp.lt .all)
            (LiteralForm.denote base (place := .top) (.real .all) (⟨0, rfl⟩ : RatIn .all))
            (UnaryOp.eval base (UnaryOp.widen (d := .nonneg) (e := .all) rfl) weight) = true ∧
        alive weight = NNReal.one) := by
  unfold alive
  by_cases zero : weight = NNReal.zero
  · refine .inl ⟨?_, ite_eq_left zero⟩
    show boolIndicator (fun value => Real.Construction.Dedekind.lt value (NNReal.toReal weight))
        (Real.Construction.Dedekind.selection.ofRat 0) = false
    simp only [boolIndicator, decide_eq_false_iff_not]
    rw [zero, NNReal.toReal_zero, Real.Construction.Dedekind.ofRat_zero]
    exact Real.Construction.Dedekind.lt_irrefl _
  · refine .inr ⟨?_, ite_eq_right zero⟩
    show boolIndicator (fun value => Real.Construction.Dedekind.lt value (NNReal.toReal weight))
        (Real.Construction.Dedekind.selection.ofRat 0) = true
    simp only [boolIndicator, decide_eq_true_eq]
    rw [Real.Construction.Dedekind.ofRat_zero, ← NNReal.toReal_zero]
    exact (NNReal.zero_lt_iff_ne_zero _).mpr zero

/-- The next population, lane by lane: the update where the outcome fits and the
gathered statistic where it does not, at the choice's weight, killed where it does
not fit or where the gathered lane has no weight. -/
theorem nextPopulation_eval {state : Ty} (outs : (Genealogy.Outcomes count report).denote base)
    (d : (Genealogy.Drawn count stat choice).denote base) (r : row.denote base)
    (s : state.denote base) (ρ : Env base context) (lane : Shape.Index [count]) :
    lanes.nextPopulation.eval base reading.nextPopulation_pure (outs, d, r, s, ρ) lane =
      (cond (outs lane).2
          (lanes.update.eval base reading.updateP (d.2.2 lane, r, (d.2.1 lane).1, ρ))
          (d.2.1 lane).1,
        NNReal.mul (alive (d.2.1 lane).2)
          (NNReal.mul (lanes.weight.eval base reading.weightP (d.2.2 lane, r, (d.2.1 lane).1, ρ))
            (cond (outs lane).2 NNReal.one NNReal.zero))) := by
  simp only [Genealogy.Lanes.nextPopulation, phrase_eval, Var.get]
  rw [laneValue_eval reading reading.updateP, laneValue_eval reading reading.weightP]
  have one : LiteralForm.denote base (place := .top) (.real .nonneg) (⟨1, rfl⟩ : RatIn .nonneg) =
      NNReal.one := NNReal.ofRat_one
  have none : LiteralForm.denote base (place := .top) (.real .nonneg) (⟨0, rfl⟩ : RatIn .nonneg) =
      NNReal.zero := NNReal.ofRat_zero
  rcases alive_test (d.2.1 lane).2 with ⟨test, value⟩ | ⟨test, value⟩ <;>
    cases (outs lane).2 <;>
    simp only [test, value, one, none, cond] <;>
    rfl

/-- The scalars after a row, on the branch the finish takes. -/
noncomputable def settledScalars
    (settled : Env base (Genealogy.Settled count stat report context)) :
    (Genealogy.Scalars report).denote base :=
  match Genealogy.Lanes.freshMisfit.eval base reading.freshMisfit_pure settled with
  | .inl _ =>
      (lanes.nextScalars Genealogy.Lanes.priorFirst).eval base
        (reading.nextScalars_pure reading.priorFirst_pure) settled
  | .inr _ =>
      (lanes.nextScalars Genealogy.Lanes.firstHere).eval base
        (reading.nextScalars_pure reading.firstHere_pure) settled

/-- **The finish draws nothing.** Its kernel is the point mass at the next
population, the incoming mean moved into the log, and the scalars after the row. -/
theorem finish_eval (d : (Genealogy.Drawn count stat choice).denote base) (r : row.denote base)
    (c : (Genealogy.CoreState count stat report).denote base) (ρ : Env base context) :
    let outs := lanes.outcomes.eval base reading.outcomes_pure (d, r, c, ρ)
    let next := lanes.nextPopulation.eval base reading.nextPopulation_pure (outs, d, r, c, ρ)
    reading.finish_meaning.kernel (d, r, c, ρ) =
      Measure.dirac (Genealogy.Lanes.coreType count statType reportType).space
        ((next, Genealogy.Lanes.accumulated.eval base reading.accumulated_pure (c, ρ)),
          settledScalars reading (next, outs, c.2, ρ)) := by
  intro outs next
  have cases' := reading.finishCases_meaning
  have body : FirstOrderInterpretation
      (FirstOrderContext.cons (.tensor [count] (.product reportType .bool))
        (FirstOrderContext.cons (Genealogy.Lanes.drawnType count statType choiceType)
          (FirstOrderContext.cons rowType
            (FirstOrderContext.cons (Genealogy.Lanes.coreType count statType reportType)
              environment))))
      (Genealogy.Lanes.coreType count statType reportType) _ :=
    FirstOrderInterpretation.bind (a := populationType count statType)
      (.ret reading.nextPopulation_pure) cases'
  refine (FirstOrderInterpretation.kernel_ret_bind (.tensor [count] (.product reportType .bool))
      reading.outcomes_pure reading.finish_meaning body (d, r, c, ρ)).trans
    ?_
  refine (FirstOrderInterpretation.kernel_ret_bind (populationType count statType)
      reading.nextPopulation_pure body cases' (outs, d, r, c, ρ)).trans
    ?_
  have branch : ∀ {first : Val (Genealogy.Settled count stat report context) Genealogy.First}
      (firstP : Pure first)
      (i : FirstOrderInterpretation
        (FirstOrderContext.cons .unit
          (FirstOrderContext.cons (populationType count statType)
            (FirstOrderContext.cons (.tensor [count] (.product reportType .bool))
              (FirstOrderContext.cons (Genealogy.Lanes.drawnType count statType choiceType)
                (FirstOrderContext.cons rowType
                  (FirstOrderContext.cons (Genealogy.Lanes.coreType count statType reportType)
                    environment))))))
        (Genealogy.Lanes.coreType count statType reportType) (.ret (lanes.finishBranch first))),
      i.kernel ((), next, outs, d, r, c, ρ) =
        Measure.dirac (Genealogy.Lanes.coreType count statType reportType).space
          ((next, Genealogy.Lanes.accumulated.eval base reading.accumulated_pure (c, ρ)),
            (lanes.nextScalars first).eval base (reading.nextScalars_pure firstP)
              (next, outs, c.2, ρ)) := fun firstP i => by
    rw [FirstOrderInterpretation.kernel_ret_eval (reading.finishBranch_pure firstP) i]
    refine congrArg _ ?_
    simp only [Genealogy.Lanes.finishBranch, phrase_eval, Var.get, Phrase.weaken,
      Phrase.eval_rename, JDen.comap, Renaming.eval_weaken]
    rw [eval_call_pure (reading.nextScalars_pure firstP) _ reading.scalarsSite_pure]
    simp only [Genealogy.Lanes.scalarsSite, Substitution.eval, Env.tabulate,
      Assignment.substitution, Assignment.get_cons_head, Assignment.get_cons_tail,
      Assignment.get_base, Substitution.ofRenaming, Renaming.shift_cons, Renaming.shift_nil,
      phrase_eval, Var.get, Env.tabulate_get]
  have firstI := FirstOrderInterpretation.ret
    (o := Genealogy.Lanes.coreType count statType reportType)
    (e := FirstOrderContext.cons .unit
      (FirstOrderContext.cons (populationType count statType)
        (FirstOrderContext.cons (.tensor [count] (.product reportType .bool))
          (FirstOrderContext.cons (Genealogy.Lanes.drawnType count statType choiceType)
            (FirstOrderContext.cons rowType
              (FirstOrderContext.cons (Genealogy.Lanes.coreType count statType reportType)
                environment))))))
    (reading.finishBranch_pure reading.priorFirst_pure)
  have secondI := FirstOrderInterpretation.ret
    (o := Genealogy.Lanes.coreType count statType reportType)
    (e := FirstOrderContext.cons .unit
      (FirstOrderContext.cons (populationType count statType)
        (FirstOrderContext.cons (.tensor [count] (.product reportType .bool))
          (FirstOrderContext.cons (Genealogy.Lanes.drawnType count statType choiceType)
            (FirstOrderContext.cons rowType
              (FirstOrderContext.cons (Genealogy.Lanes.coreType count statType reportType)
                environment))))))
    (reading.finishBranch_pure reading.firstHere_pure)
  refine (FirstOrderInterpretation.kernel_sumCases_apply .unit .unit cases' firstI secondI
      (call_pure reading.freshMisfit_pure _ reading.scalarsSite_pure)
      (next, outs, d, r, c, ρ)).trans
    ?_
  rw [eval_call_pure reading.freshMisfit_pure _ reading.scalarsSite_pure]
  simp only [Genealogy.Lanes.scalarsSite, Substitution.eval, Env.tabulate, Assignment.substitution,
    Assignment.get_cons_head, Assignment.get_cons_tail, Assignment.get_base,
    Substitution.ofRenaming, Renaming.shift_cons, Renaming.shift_nil, phrase_eval, Var.get,
    Env.tabulate_get]
  unfold settledScalars
  cases Genealogy.Lanes.freshMisfit.eval base reading.freshMisfit_pure (next, outs, c.2, ρ) with
  | inl _ => exact branch reading.priorFirst_pure firstI
  | inr _ => exact branch reading.firstHere_pure secondI

/-! ### The mean behind the weights -/

/-- The factor a log stands for. -/
noncomputable def factorOf (log : ((Ty.real .all)).denote base) : NNReal :=
  NNReal.ofReal (Analysis.exp log.val)

omit reading in
/-- A log's factor is never zero. -/
theorem factorOf_ne_zero (log : ((Ty.real .all)).denote base) : factorOf log ≠ NNReal.zero := by
  intro zero
  have positive := Analysis.exp_positive log.val
  have read : NNReal.toReal (factorOf log) = Analysis.exp log.val := NNReal.toReal_ofReal positive.1
  rw [zero, NNReal.toReal_zero] at read
  rw [← read] at positive
  exact Real.Construction.Dedekind.lt_irrefl _ positive

omit reading in
/-- A log of zero stands for one. -/
theorem factorOf_zero :
    factorOf (LiteralForm.denote base (place := .top) (.real .all) (⟨0, rfl⟩ : RatIn .all)) =
      NNReal.one := by
  refine NNReal.ext ?_
  show NNReal.toReal (NNReal.ofReal (Analysis.exp (Real.Construction.Dedekind.selection.ofRat 0))) =
    _
  rw [Real.Construction.Dedekind.ofRat_zero, Analysis.exp_zero,
    NNReal.toReal_ofReal Real.Construction.Dedekind.one_nonnegative, NNReal.toReal_one]

omit reading in
/-- A nonzero weight reads positive. -/
theorem positive_read {mean : NNReal} (positive : mean ≠ NNReal.zero) :
    Real.Construction.Dedekind.lt Real.Construction.Dedekind.zero (NNReal.toReal mean) := by
  have above := (NNReal.zero_lt_iff_ne_zero mean).mpr positive
  rw [← NNReal.toReal_zero]
  exact above

omit reading in
/-- Adding the log of a positive number multiplies the factor by that number. -/
theorem factorOf_add_log (log next : ((Ty.real .all)).denote base) {mean : NNReal}
    (positive : mean ≠ NNReal.zero)
    (sum : next.val =
      Real.Construction.Dedekind.add log.val
        (Analysis.Logarithm.logIntegral (NNReal.toReal mean))) :
    factorOf next = NNReal.mul (factorOf log) mean := by
  refine NNReal.ext ?_
  rw [factorOf, sum, NNReal.toReal_ofReal (Analysis.exp_positive _).1, Analysis.exp_add,
    Analysis.exp_log _ (positive_read positive), NNReal.toReal_mul, factorOf,
    NNReal.toReal_ofReal (Analysis.exp_positive _).1]

omit reading in
/-- A state's mean, as the log and the means read it. -/
theorem stateMean_eval (environment : FirstOrderContext context) (statType : FirstOrder stat)
    (_reportType : FirstOrder report) (c : (Genealogy.CoreState count stat report).denote base)
    (ρ : Env base context)
    (pure : Pure ((meanWeightValue count (ty := stat)).call
      (Genealogy.Lanes.populationOf (report := report)) :
      Val (Genealogy.CoreState count stat report :: context) (.real .nonneg))) :
    ((meanWeightValue count (ty := stat)).call Genealogy.Lanes.populationOf).eval base pure (c, ρ) =
      Inference.meanWeight (churchLanes count) c.1.1 := by
  rw [Phrase.eval_eq_evalV, evalV_call]
  simp only [JDen.comap, Genealogy.Lanes.populationOf, evalV_cons, evalV_base, evalV_ofRenaming,
    Renaming.eval, Renaming.shift_cons, Renaming.shift_nil, phrase_eval, Var.get, Env.tabulate_get,
    ← congrFun (Phrase.eval_eq_evalV base _ (meanWeightEvidence count environment statType).pure)]
  rw [meanWeight_eval count (meanWeightEvidence count environment statType).pure]

/-- The log after a row, at a population with weight, read as a sum. -/
theorem accumulated_sum (c : (Genealogy.CoreState count stat report).denote base)
    (ρ : Env base context)
    (positive : Inference.meanWeight (churchLanes count) c.1.1 ≠ NNReal.zero) :
    (Genealogy.Lanes.accumulated.eval base reading.accumulated_pure (c, ρ)).val =
      Real.Construction.Dedekind.add c.1.2.val
        (Analysis.Logarithm.logIntegral
          (NNReal.toReal (Inference.meanWeight (churchLanes count) c.1.1))) := by
  simp only [Genealogy.Lanes.accumulated, phrase_eval, UnaryOp.eval, Var.get]
  rw [stateMean_eval environment statType reportType]
  have test : base.classify .positive (Inference.meanWeight (churchLanes count) c.1.1).val =
      .inr ⟨_, positive_read positive⟩ := classify_of_holds (positive_read positive)
  rw [test]
  rfl

/-- The log after a row, at a population with weight: the population's mean is in it. -/
theorem accumulated_positive (c : (Genealogy.CoreState count stat report).denote base)
    (ρ : Env base context)
    (positive : Inference.meanWeight (churchLanes count) c.1.1 ≠ NNReal.zero) :
    factorOf (Genealogy.Lanes.accumulated.eval base reading.accumulated_pure (c, ρ)) =
      NNReal.mul (factorOf c.1.2) (Inference.meanWeight (churchLanes count) c.1.1) := by
  exact factorOf_add_log _ _ positive (accumulated_sum reading c ρ positive)

/-- The log after a row, at a population without weight: it stands still. -/
theorem accumulated_zero (c : (Genealogy.CoreState count stat report).denote base)
    (ρ : Env base context) (zero : Inference.meanWeight (churchLanes count) c.1.1 = NNReal.zero) :
    Genealogy.Lanes.accumulated.eval base reading.accumulated_pure (c, ρ) = c.1.2 := by
  simp only [Genealogy.Lanes.accumulated, phrase_eval, UnaryOp.eval, Var.get]
  rw [stateMean_eval environment statType reportType]
  have test : base.classify .positive (Inference.meanWeight (churchLanes count) c.1.1).val =
      .inl () := classify_of_not_holds (by
    show ¬Real.Construction.Dedekind.lt _ (NNReal.toReal _)
    rw [zero, NNReal.toReal_zero]
    exact Real.Construction.Dedekind.lt_irrefl _)
  rw [test]

/-- **The log-mean invariant's step.** Each lane's next weight at its new log's
factor is the carried population's mean times the lane's own weight and fit, with
no condition on the statistic. -/
theorem next_scale (c : (Genealogy.CoreState count stat report).denote base)
    (d : (Genealogy.Drawn count stat choice).denote base) (r : row.denote base)
    (ρ : Env base context)
    (gatheredWeight : ∀ lane, (d.2.1 lane).2 = Inference.meanWeight (churchLanes count) c.1.1)
    (outs : (Genealogy.Outcomes count report).denote base) (lane : Shape.Index [count]) :
    NNReal.mul (factorOf (Genealogy.Lanes.accumulated.eval base reading.accumulated_pure (c, ρ)))
        (lanes.nextPopulation.eval base reading.nextPopulation_pure (outs, d, r, c, ρ) lane).2 =
      NNReal.mul (Inference.meanWeight (churchLanes count) (scaled (factorOf c.1.2) c.1.1))
        (NNReal.mul (lanes.weight.eval base reading.weightP (d.2.2 lane, r, (d.2.1 lane).1, ρ))
          (cond (outs lane).2 NNReal.one NNReal.zero)) := by
  rw [nextPopulation_eval reading, gatheredWeight, meanWeight_scaled]
  by_cases zero : Inference.meanWeight (churchLanes count) c.1.1 = NNReal.zero
  · simp only [alive, zero, ite_true, NNReal.zero_mul, NNReal.mul_zero]
  · rw [accumulated_positive reading c ρ zero]
    simp only [alive, zero, ite_false, NNReal.one_mul]

/-! ### The scalars, read -/

open Classical in
/-- Where a live row leaves the run's extinction: this row, if no weight remains. -/
noncomputable def extinctAfter (next : (populationTy count stat).denote base) (rows : Nat) :
    (Ty.sum .unit .nat).denote base :=
  if Inference.totalWeight (churchLanes count) next = NNReal.zero then .inr rows else .inl ()

/-- **The scalars after a row.** A live prefix counts the row, combines its report,
takes the given misfit and notes extinction. An extinct prefix only counts the row. -/
theorem nextScalars_eval {first : Val (Genealogy.Settled count stat report context) Genealogy.First}
    (firstP : Pure first) (next : (populationTy count stat).denote base)
    (outs : (Genealogy.Outcomes count report).denote base)
    (scalars : (Genealogy.Scalars report).denote base) (ρ : Env base context) :
    (lanes.nextScalars first).eval base (reading.nextScalars_pure firstP) (next, outs, scalars, ρ) =
      match scalars.2.2.2 with
      | .inl _ =>
          (Nat.succ scalars.1,
            lanes.combine.eval base reading.combineP
              (lanes.across.eval base reading.acrossP ((fun lane => (outs lane).1), ρ), scalars.2.1,
                ρ),
            first.eval base firstP (next, outs, scalars, ρ), extinctAfter next scalars.1)
      | .inr _ => (Nat.succ scalars.1, scalars.2) := by
  obtain ⟨rows, sofar, firstSoFar, extinct⟩ := scalars
  cases extinct with
  | inr _ =>
      simp only [Genealogy.Lanes.nextScalars, Genealogy.Lanes.priorExtinct, phrase_eval, Var.get,
        LiteralForm.denote]
  | inl _ =>
      simp only [Genealogy.Lanes.nextScalars, Genealogy.Lanes.liveScalars,
        Genealogy.Lanes.priorExtinct, phrase_eval, Var.get, Phrase.weaken, Phrase.eval_rename,
        JDen.comap, Renaming.eval_weaken, LiteralForm.denote]
      rw [eval_call_pure reading.combineP _ reading.combineSite_pure, assignment_eval_eq_evalV]
      simp only [Genealogy.Lanes.combineSite, evalV_call, JDen.comap, Genealogy.Lanes.acrossSite,
        Genealogy.Lanes.outcomeAt, evalV_cons, evalV_base, evalV_ofRenaming, Renaming.eval,
        Renaming.shift_cons, Renaming.shift_nil, phrase_eval, Var.get, Env.tabulate_get,
        ← congrFun (Phrase.eval_eq_evalV base _ reading.acrossP)]
      have positive :=
        (positiveTotalEvidence count
          (FirstOrderContext.cons (.tensor [count] (.product reportType .bool))
            (FirstOrderContext.cons (Genealogy.Lanes.scalarsType reportType) environment))
          statType).pure
      unfold extinctAfter
      by_cases zero : Inference.totalWeight (churchLanes count) next = NNReal.zero
      · rw [positiveTotal_eval_zero count positive next _ zero,
          ite_eq_left_of_eq_true _ _ (eq_true zero)]
      · rw [positiveTotal_eval_positive count positive next _ zero,
          ite_eq_right_of_eq_false _ _ (eq_false zero)]

/-- The scalars after a row count it, on either branch. -/
theorem settledScalars_rows (next : (populationTy count stat).denote base)
    (outs : (Genealogy.Outcomes count report).denote base)
    (scalars : (Genealogy.Scalars report).denote base) (ρ : Env base context) :
    (settledScalars reading (next, outs, scalars, ρ)).1 = Nat.succ scalars.1 := by
  unfold settledScalars
  obtain ⟨rows, sofar, firstSoFar, extinct⟩ := scalars
  cases Genealogy.Lanes.freshMisfit.eval base reading.freshMisfit_pure (next, outs, (rows, sofar, firstSoFar, extinct), ρ) with
  | inl _ =>
      simp only
      rw [nextScalars_eval reading reading.priorFirst_pure]
      cases extinct <;> rfl
  | inr _ =>
      simp only
      rw [nextScalars_eval reading reading.firstHere_pure]
      cases extinct <;> rfl

/-- **Extinction after a row.** A live prefix goes extinct at this row exactly when no
weight remains, and an extinct prefix keeps its row. -/
theorem settledScalars_extinct (next : (populationTy count stat).denote base)
    (outs : (Genealogy.Outcomes count report).denote base)
    (scalars : (Genealogy.Scalars report).denote base) (ρ : Env base context) :
    (settledScalars reading (next, outs, scalars, ρ)).2.2.2 =
      match scalars.2.2.2 with
      | .inl _ => extinctAfter next scalars.1
      | .inr t => .inr t := by
  unfold settledScalars
  obtain ⟨rows, sofar, firstSoFar, extinct⟩ := scalars
  cases Genealogy.Lanes.freshMisfit.eval base reading.freshMisfit_pure (next, outs, (rows, sofar, firstSoFar, extinct), ρ) with
  | inl _ =>
      simp only
      rw [nextScalars_eval reading reading.priorFirst_pure]
      cases extinct <;> rfl
  | inr _ =>
      simp only
      rw [nextScalars_eval reading reading.firstHere_pure]
      cases extinct <;> rfl

end Finish

/-! ### One run at two row types -/

section Reindex

variable {context context' : Ctx} {row row' stat choice report : Ty} {count : Nat} [NeZero count]
  {lanes : Genealogy.Lanes count context row stat choice report}
  {lanes' : Genealogy.Lanes count context' row' stat choice report}
  {environment : FirstOrderContext context} {environment' : FirstOrderContext context'}
  {rowType : FirstOrder row} {rowType' : FirstOrder row'} {statType : FirstOrder stat}
  {choiceType : FirstOrder choice} {reportType : FirstOrder report}
  (reading : lanes.Reading environment rowType statType choiceType reportType)
  (reading' : lanes'.Reading environment' rowType' statType choiceType reportType)

/-- Two lanes that read the same row through `read`: everything each does at a row
of the second is what the first does at that row's reading. -/
structure Reindexed (ρ : Env base context) (ρ' : Env base context') (read : row'.denote base → row.denote base) : Prop where
  start : lanes'.start.eval base reading'.startP ρ' = lanes.start.eval base reading.startP ρ
  propose : ∀ r s, reading'.proposeI.kernel (r, s, ρ') = reading.proposeI.kernel (read r, s, ρ)
  weight : ∀ c r s, lanes'.weight.eval base reading'.weightP (c, r, s, ρ') = lanes.weight.eval base reading.weightP (c, read r, s, ρ)
  update : ∀ c r s, lanes'.update.eval base reading'.updateP (c, r, s, ρ') = lanes.update.eval base reading.updateP (c, read r, s, ρ)
  fits : ∀ c r s, lanes'.fits.eval base reading'.fitsP (c, r, s, ρ') = lanes.fits.eval base reading.fitsP (c, read r, s, ρ)
  contribution : ∀ c r s, lanes'.contribution.eval base reading'.contributionP (c, r, s, ρ') =
    lanes.contribution.eval base reading.contributionP (c, read r, s, ρ)
  unit : lanes'.unit.eval base reading'.unitP ρ' = lanes.unit.eval base reading.unitP ρ
  combine : ∀ a b, lanes'.combine.eval base reading'.combineP (a, b, ρ') = lanes.combine.eval base reading.combineP (a, b, ρ)
  across : ∀ table, lanes'.across.eval base reading'.acrossP (table, ρ') = lanes.across.eval base reading.acrossP (table, ρ)

variable {reading reading'} {ρ : Env base context} {ρ' : Env base context'}
  {read : row'.denote base → row.denote base} (same : Reindexed reading reading' ρ ρ' read)

include same

/-- The draw at a row is the draw at its reading. -/
theorem draw_reindex (r : row'.denote base) (pop : (populationTy count stat).denote base) :
    reading'.draw_meaning.kernel (r, pop, ρ') = reading.draw_meaning.kernel (read r, pop, ρ) := by
  obtain ⟨K', bound', point'⟩ := draw_factor reading' r pop ρ'
  obtain ⟨K, bound, point⟩ := draw_factor reading (read r) pop ρ
  rw [bound', bound,
    ancestors_weights environment' statType environment statType ρ' ρ pop pop (fun _ => rfl)]
  refine congrArg _ (Kernel.ext fun parents => ?_)
  rw [point', point]
  have chosen : choices environment' rowType' statType choiceType reading'.proposeI r
        (fun lane => (gathered pop parents lane).1) ρ' =
      choices environment rowType statType choiceType reading.proposeI (read r)
        (fun lane => (gathered pop parents lane).1) ρ :=
    GradedKernel.product_congr_at [count] _ _ _ _ fun lane => same.propose r _
  rw [chosen]

/-- A lane's outcomes at a row are its outcomes at the reading. -/
theorem outcomes_reindex {state : Ty} (d : (Genealogy.Drawn count stat choice).denote base)
    (r : row'.denote base) (s : state.denote base) :
    lanes'.outcomes.eval base reading'.outcomes_pure (d, r, s, ρ') =
      lanes.outcomes.eval base reading.outcomes_pure (d, read r, s, ρ) := by
  funext lane
  rw [outcomes_eval reading', outcomes_eval reading, same.contribution, same.fits]

/-- The next population at a row is the next population at the reading. -/
theorem nextPopulation_reindex {state : Ty} (outs : (Genealogy.Outcomes count report).denote base)
    (d : (Genealogy.Drawn count stat choice).denote base) (r : row'.denote base)
    (s : state.denote base) :
    lanes'.nextPopulation.eval base reading'.nextPopulation_pure (outs, d, r, s, ρ') =
      lanes.nextPopulation.eval base reading.nextPopulation_pure (outs, d, read r, s, ρ) := by
  funext lane
  rw [nextPopulation_eval reading', nextPopulation_eval reading, same.update, same.weight]

omit same in
/-- The log reads the state alone. -/
theorem accumulated_reindex (c : (Genealogy.CoreState count stat report).denote base) :
    Genealogy.Lanes.accumulated.eval base reading'.accumulated_pure (c, ρ') =
      Genealogy.Lanes.accumulated.eval base reading.accumulated_pure (c, ρ) := by
  by_cases zero : Inference.meanWeight (churchLanes count) c.1.1 = NNReal.zero
  · rw [accumulated_zero reading' c ρ' zero, accumulated_zero reading c ρ zero]
  · exact Subtype.ext
      ((accumulated_sum reading' c ρ' zero).trans (accumulated_sum reading c ρ zero).symm)

/-- The scalars read the outcomes and the next population, not the row. -/
theorem settledScalars_reindex (next : (populationTy count stat).denote base)
    (outs : (Genealogy.Outcomes count report).denote base)
    (scalars : (Genealogy.Scalars report).denote base) :
    settledScalars reading' (next, outs, scalars, ρ') =
      settledScalars reading (next, outs, scalars, ρ) := by
  have fresh : Genealogy.Lanes.freshMisfit.eval base reading'.freshMisfit_pure
        (next, outs, scalars, ρ') =
      Genealogy.Lanes.freshMisfit.eval base reading.freshMisfit_pure (next, outs, scalars, ρ) := by
    simp only [Genealogy.Lanes.freshMisfit, Genealogy.Lanes.priorFirst,
      Genealogy.Lanes.priorExtinct, Genealogy.Lanes.anyUnfit, Genealogy.Lanes.outcomeAt,
      phrase_eval, Var.get]
  have combined := same.combine
    (lanes'.across.eval base reading'.acrossP ((fun lane => (outs lane).1), ρ')) scalars.2.1
  unfold settledScalars
  rw [fresh]
  cases Genealogy.Lanes.freshMisfit.eval base reading.freshMisfit_pure (next, outs, scalars, ρ) with
  | inl _ =>
      simp only
      rw [nextScalars_eval reading' reading'.priorFirst_pure,
        nextScalars_eval reading reading.priorFirst_pure, combined, same.across]
      simp only [Genealogy.Lanes.priorFirst, phrase_eval, Var.get]
  | inr _ =>
      simp only
      rw [nextScalars_eval reading' reading'.firstHere_pure,
        nextScalars_eval reading reading.firstHere_pure, combined, same.across]
      simp only [Genealogy.Lanes.firstHere, Genealogy.Lanes.lowestUnfit, Genealogy.Lanes.laneNumber,
        Genealogy.Lanes.outcomeAt, phrase_eval, Var.get]

/-- The finish at a row is the finish at the reading. -/
theorem finish_reindex (d : (Genealogy.Drawn count stat choice).denote base) (r : row'.denote base)
    (c : (Genealogy.CoreState count stat report).denote base) :
    reading'.finish_meaning.kernel (d, r, c, ρ') =
      reading.finish_meaning.kernel (d, read r, c, ρ) := by
  refine (finish_eval reading' d r c ρ').trans
    (Eq.trans ?_ (finish_eval reading d (read r) c ρ).symm)
  rw [outcomes_reindex same d r c, nextPopulation_reindex same _ d r c,
    accumulated_reindex (reading := reading) (reading' := reading') c, settledScalars_reindex same]

/-- A core row at a row is a core row at the reading. -/
theorem coreStep_reindex (r : row'.denote base)
    (c : (Genealogy.CoreState count stat report).denote base) :
    reading'.coreStep_meaning.kernel (r, c, ρ') =
      reading.coreStep_meaning.kernel (read r, c, ρ) := by
  refine (FirstOrderInterpretation.kernel_bind_apply
      (Genealogy.Lanes.drawnType count statType choiceType) reading'.coreStep_meaning
      reading'.finish_meaning (r, c, ρ')).trans
    (Eq.trans ?_
      (FirstOrderInterpretation.kernel_bind_apply
        (Genealogy.Lanes.drawnType count statType choiceType) reading.coreStep_meaning
        reading.finish_meaning (read r, c, ρ)).symm)
  rw [FirstOrderInterpretation.kernel_call_apply _ reading'.draw_meaning
      reading'.populationSite_pure (Genealogy.Lanes.safe_images reading'.populationSite_pure),
    FirstOrderInterpretation.kernel_call_apply _ reading.draw_meaning reading.populationSite_pure
      (Genealogy.Lanes.safe_images reading.populationSite_pure)]
  simp only [Genealogy.Lanes.populationSite, Substitution.eval, Env.tabulate,
    Assignment.substitution, Assignment.get_cons_head, Assignment.get_cons_tail,
    Assignment.get_base, Substitution.ofRenaming, Renaming.shift_cons, Renaming.shift_nil,
    phrase_eval, Var.get, Env.tabulate_get]
  rw [draw_reindex same]
  refine congrArg (Measure.bind _) (Kernel.ext fun d => ?_)
  rw [Kernel.precomp_apply, Kernel.precomp_apply]
  exact finish_reindex same d r c

omit same in
/-- A fold over a mapped list folds the mapped step. -/
theorem foldList_elements {β γ α : Type} {space : Space α} (step : β → Kernel space space)
    (f : γ → β) :
    ∀ values, Kernel.foldList step (values.map f) = Kernel.foldList (fun y => step (f y)) values
  | [] => rfl
  | y :: rest => by
      rw [List.map_cons, Kernel.foldList_cons, Kernel.foldList_cons, foldList_elements step f rest]

/-- **The run over a list is the run over that list read.** A core over rows of one
type is a core over the rows it reads, whatever its environment. -/
theorem core_reindex {items : Val context (.list row)} {items' : Val context' (.list row')}
    (itemsP : Pure items) (itemsP' : Pure items')
    (coreI : FirstOrderInterpretation environment
      (Genealogy.Lanes.coreType count statType reportType) (lanes.core items))
    (coreI' : FirstOrderInterpretation environment'
      (Genealogy.Lanes.coreType count statType reportType) (lanes'.core items'))
    (values : Surface.Derived.ListLaw.denoteDecode base _ (items.eval base itemsP ρ) =
      (Surface.Derived.ListLaw.denoteDecode base _ (items'.eval base itemsP' ρ')).map read) :
    coreI'.kernel ρ' = coreI.kernel ρ := by
  have startP := reading.startP
  have unitP := reading.unitP
  have startP' := reading'.startP
  have unitP' := reading'.unitP
  have initialP : Pure (lanes.initial (count := count)) := by
    unfold Core.Pure at startP unitP ⊢
    simp only [Genealogy.Lanes.initial, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename,
      startP, unitP, Ty.total, Bool.and_self]
  have initialP' : Pure (lanes'.initial (count := count)) := by
    unfold Core.Pure at startP' unitP' ⊢
    simp only [Genealogy.Lanes.initial, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename,
      startP', unitP', Ty.total, Bool.and_self]
  have start : FirstOrderInterpretation environment
      (Genealogy.Lanes.coreType count statType reportType) (.ret lanes.initial) :=
    FirstOrderInterpretation.ret initialP
  have start' : FirstOrderInterpretation environment'
      (Genealogy.Lanes.coreType count statType reportType) (.ret lanes'.initial) :=
    FirstOrderInterpretation.ret initialP'
  have step := reading.coreStep_meaning (count := count)
  have step' := reading'.coreStep_meaning (count := count)
  refine (FirstOrderInterpretation.kernel_foldM coreI' start' step' itemsP' (Safe.of_pure itemsP' _)
      ρ').trans
    (Eq.trans ?_
      (FirstOrderInterpretation.kernel_foldM coreI start step itemsP (Safe.of_pure itemsP _)
        ρ).symm)
  have started : start'.kernel ρ' = start.kernel ρ := by
    rw [FirstOrderInterpretation.kernel_ret_eval initialP',
      FirstOrderInterpretation.kernel_ret_eval initialP]
    refine congrArg _ ?_
    simp only [Genealogy.Lanes.initial, phrase_eval, Phrase.weaken, Phrase.eval_rename, JDen.comap,
      Renaming.eval_weaken]
    rw [same.start, same.unit]
  have stepped : step'.stepKernelAt ρ' = fun y => step.stepKernelAt ρ (read y) :=
    funext fun y => Kernel.ext fun c => by
      simp only [FirstOrderInterpretation.stepKernelAt, Kernel.precomp_apply]
      exact coreStep_reindex same y c
  rw [started, stepped, values, foldList_elements]

end Reindex

/-! ### Measurability of the read -/

section Measurable

/-- The factor of a log is measurable in the log. -/
theorem factorOf_measurable :
    MeasurableMap ((FirstOrder.real .all)).space ((FirstOrder.real .nonneg)).space factorOf :=
  MeasurableMap.comp (unary_eval_measurable .clamp (.real .all) (.real .nonneg))
    (MeasurableMap.comp
      (unary_eval_measurable (.widen (d := .positive) (e := .all) rfl) (.real .positive)
        (.real .all))
      (unary_eval_measurable .exp (.real .all) (.real .positive)))

/-- A product of measurable weights is measurable. -/
theorem weightMul_measurable {carrier : Type} {source : Space carrier}
    {left right : carrier → NNReal}
    (leftM : MeasurableMap source ((FirstOrder.real .nonneg)).space left)
    (rightM : MeasurableMap source ((FirstOrder.real .nonneg)).space right) :
    MeasurableMap source ((FirstOrder.real .nonneg)).space fun input =>
      NNReal.mul (left input) (right input) := by
  have environment : FirstOrderContext [(.real .nonneg), (.real .nonneg)] :=
    ⟨(.real .nonneg), (.real .nonneg), trivial⟩
  let value : Val [(.real .nonneg), (.real .nonneg)] (.real .nonneg) :=
    .mul (d := .nonneg) (e := .nonneg) rfl (.var .head) (.var (.tail .head))
  have pure : Core.Pure value := rfl
  have composed : MeasurableMap source ((FirstOrder.real .nonneg)).space
      (fun input => value.eval base pure (left input, right input, ())) :=
    MeasurableMap.comp (valueMeasurable environment (.real .nonneg) value pure)
      (Space.pair_measurable leftM (Space.pair_measurable rightM (MeasurableMap.constant _ _ ())))
  have same : (fun input => value.eval base pure (left input, right input, ())) =
      fun input => NNReal.mul (left input) (right input) :=
    funext fun input => by simp only [value, phrase_eval, Var.get] <;> rfl
  rw [← same]
  exact @composed

variable {row path label : Ty}

/-- The carried paths are measurable in the history. -/
theorem carried_measurable {count capacity : Nat} (labelType : FirstOrder label)
    (pathType : FirstOrder path)
    (write : label.denote base → row.denote base → path.denote base → path.denote base)
    (initial : path.denote base) (values : List (row.denote base))
    (writeM : ∀ r,
      MeasurableMap (Space.product labelType.space pathType.space) pathType.space fun point =>
        write point.1 r point.2) :
    ∀ t,
      MeasurableMap
        (Space.product (FirstOrder.tensor [capacity] (.tensor [count] (.index [count]))).space
          (FirstOrder.tensor [capacity] (.tensor [count] labelType)).space)
        (FirstOrder.tensor [count] pathType).space
        (fun s lane => History.carried write initial values s.1 s.2 t lane)
  | 0 => by
      have same : (fun (s : (History.Ancestors count capacity).denote base ×
            (History.Labels count capacity label).denote base) (lane : Shape.Index [count]) =>
              History.carried write initial values s.1 s.2 0 lane) = fun _ _ => initial := rfl
      rw [same]
      exact MeasurableMap.constant _ _ _
  | t + 1 =>
      Space.pi_measurable fun lane => by
        by_cases bound : t < capacity
        · cases position : values[t]? with
          | none =>
              have same :
                  (fun s : (History.Ancestors count capacity).denote base × (History.Labels count capacity label).denote base =>
                        History.carried write initial values s.1 s.2 (t + 1) lane) =
                      fun _ => initial :=
                funext fun s => by simp only [History.carried, dite_eq_left bound, position]
              rw [same]
              exact MeasurableMap.constant _ _ _
          | some r =>
              have same :
                  (fun s : (History.Ancestors count capacity).denote base × (History.Labels count capacity label).denote base =>
                        History.carried write initial values s.1 s.2 (t + 1) lane) =
                      fun s =>
                        write (s.2 (History.slotAt t bound) lane) r
                          (History.carried write initial values s.1 s.2 t
                            (s.1 (History.slotAt t bound) lane)) :=
                funext fun s => by simp only [History.carried, dite_eq_left bound, position]
              rw [same]
              exact MeasurableMap.comp (writeM r)
                (Space.pair_measurable
                  (MeasurableMap.comp
                    (Space.coordinate_measurable (fun _ : Shape.Index [count] => labelType.space)
                      lane)
                    (MeasurableMap.comp
                      (Space.coordinate_measurable
                        (fun _ : Shape.Index [capacity] =>
                          (FirstOrder.tensor [count] labelType).space)
                        (History.slotAt t bound))
                      (Space.second_measurable _ _)))
                  (index_measurable pathType
                    (carried_measurable labelType pathType write initial values writeM t)
                    (MeasurableMap.comp
                      (Space.coordinate_measurable
                        (fun _ : Shape.Index [count] => (FirstOrder.index [count]).space) lane)
                      (MeasurableMap.comp
                        (Space.coordinate_measurable
                          (fun _ : Shape.Index [capacity] =>
                            (FirstOrder.tensor [count] (.index [count])).space)
                          (History.slotAt t bound))
                        (Space.first_measurable _ _)))))
        · have same :
              (fun s : (History.Ancestors count capacity).denote base × (History.Labels count capacity label).denote base =>
                    History.carried write initial values s.1 s.2 (t + 1) lane) = fun _ => initial :=
            funext fun s => by simp only [History.carried, dite_eq_right bound]
          rw [same]
          exact MeasurableMap.constant _ _ _

end Measurable

/-! ### The carried population's law (T2) -/

section Invariant

variable {context : Ctx} {row path stat choice label : Ty} {count : Nat} [NeZero count]
  {environment : FirstOrderContext context} {rowType : FirstOrder row} {pathType : FirstOrder path}
  {statType : FirstOrder stat} {choiceType : FirstOrder choice} {labelType : FirstOrder label}
  {source : Contract.Source context row path label}
  {terms : Contract.Terms context row path stat choice label} {rows : Val context (.list row)}
  {rowsP : Pure rows}
  (witness : Contract.Witness source terms rows rowsP environment rowType pathType statType
    choiceType labelType)

/-- The carried population before any row: every lane at the start and the initial
path, at weight one. -/
def carriedStart (source : Contract.Source context row path label)
    (terms : Contract.Terms context row path stat choice label) (count : Nat) :
    Val context (populationTy count (Contract.Terms.Carried stat path)) :=
  ch% tabulate fun _lane => ((terms.start, source.initial), (1 : .real .nonneg))

include witness in
omit [NeZero count] in
/-- The carried population before any row is pure. -/
theorem carriedStart_pure : Pure (carriedStart source terms count) := by
  have startP := witness.startP
  have initialP := witness.initialP
  unfold Core.Pure at startP initialP ⊢
  simp only [carriedStart, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename, startP, initialP,
    Bool.and_self]

include witness in
/-- **T2: the carried population is invariant for the lifted source.** Its expected
empirical measure, after every row of the list, is the lifted killed source's law. -/
@[trust_claim] theorem carried_law
    (samplerI : FirstOrderInterpretation
      (FirstOrderContext.cons (.product statType pathType)
        (FirstOrderContext.cons rowType environment))
      (.product (.product statType pathType) (.real .nonneg)) (terms.laneSampler source))
    (laneI : FirstOrderInterpretation
      (FirstOrderContext.cons rowType
        (FirstOrderContext.cons (.product statType pathType) environment))
      (.product statType pathType) (terms.lane source))
    (liftedI : FirstOrderInterpretation environment (.product statType pathType)
      (terms.lifted source rows))
    (deliveredI : FirstOrderInterpretation environment
      (populationType count (.product statType pathType))
      (Code.foldM (.ret (carriedStart source terms count))
        (Prefixes.prefixPopulationStep (terms.laneSampler source)) rows))
    (ρ : Env base context) :
    Inference.EmpiricalInvariant (churchLanes count) (liftedI.kernel ρ) (deliveredI.kernel ρ) := by
  have startP := witness.startPair_pure
  have populationP := carriedStart_pure (count := count) witness
  have startRet : FirstOrderInterpretation environment (.product statType pathType)
      (.ret (.pair terms.start source.initial)) := FirstOrderInterpretation.ret startP
  have startI : FirstOrderInterpretation environment (.product statType pathType)
      (.lift (.ret (.pair terms.start source.initial))) := startRet.lift
  have populationI : FirstOrderInterpretation environment
      (populationType count (.product statType pathType))
      (.ret (carriedStart source terms count)) := FirstOrderInterpretation.ret populationP
  have moveI := Prefixes.prefixPopulationStep_firstOrder (count := count)
    (environment := environment) (rowType := rowType) (stateType := .product statType pathType)
    samplerI
  refine Prefixes.prefixPopulation_law (rowType := rowType) startI laneI populationI moveI rowsP
    liftedI deliveredI ρ ?_ ?_
  · rw [FirstOrderInterpretation.kernel_lift_apply startI,
      FirstOrderInterpretation.kernel_ret_eval startP]
    rw [FirstOrderInterpretation.kernel_ret_eval populationP]
    have constant : (carriedStart source terms count).eval base populationP ρ =
        fun _ =>
          (Phrase.eval base (Phrase.pair terms.start source.initial) startP ρ, NNReal.one) := by
      funext lane
      simp only [carriedStart, phrase_eval, Phrase.weaken, Phrase.eval_rename, JDen.comap,
        Renaming.eval_weaken]
      exact congrArg _ NNReal.ofRat_one
    rw [constant]
    refine Inference.empirical_replicate
      (weighted := Measure.dirac _
        (Phrase.eval base (Phrase.pair terms.start source.initial) startP ρ, NNReal.one))
      (Measure.IsProbability.dirac _ _) (fun lane => ?_) ?_
    · exact Measure.map_dirac _ _ _
    · refine ⟨Measure.IsProbability.dirac _ _, ?_⟩
      rw [Contract.barycenter_dirac]
      exact Measure.one_smul _
  · intro visited value remaining _
    have swapped := laneI.rename Laws.swap
      (FirstOrderContext.cons (.product statType pathType)
        (FirstOrderContext.cons rowType environment))
    have weighted : ∀ current,
        Inference.ProperlyWeighted (swapped.kernel (current, value, ρ))
          (samplerI.kernel (current, value, ρ)) := fun current => by
      rw [FirstOrderInterpretation.kernel_rename_apply swapped laneI, Prefixes.rowSwap_eval]
      exact witness.lane_properlyWeighted laneI samplerI ρ value current
    have step := Prefixes.prefixPopulationStep_law (count := count) (environment := environment)
      (rowType := rowType) swapped samplerI ρ value
      ((startI.kernel ρ).bind (Kernel.foldList (laneI.stepKernelAt ρ) visited)) weighted
    have same : sectionAt swapped.kernel (value, ρ) = laneI.stepKernelAt ρ value :=
      Kernel.ext
        fun current => by
          rw [sectionAt_apply, FirstOrderInterpretation.stepKernelAt, Kernel.precomp_apply,
            FirstOrderInterpretation.kernel_rename_apply swapped laneI, Prefixes.rowSwap_eval]
    rw [same] at step
    exact step

end Invariant

/-! ### The stored run reads as the carried population -/

section Simulation

variable {context : Ctx} {row path carriedStat stat choice label report mark : Ty}
  {count capacity : Nat} [NeZero count] {environment : FirstOrderContext context}
  {rowType : FirstOrder row} {pathType : FirstOrder path} {carriedStatType : FirstOrder carriedStat}
  {statType : FirstOrder stat} {choiceType : FirstOrder choice} {labelType : FirstOrder label}
  {reportType : FirstOrder report} {markType : FirstOrder mark}
  {source : Contract.Source context row path label}
  {terms : Contract.Terms context row path carriedStat choice label}
  {rows : Val context (.list row)} {rowsP : Pure rows}
  {lanes : Genealogy.Lanes count context row stat choice report}
  {recording : Genealogy.Recording capacity context row stat choice mark}

/-- What ties a run's lanes to the template's terms: the lanes hold a statistic the
terms can read, draw and weigh as the terms do, and mark what the terms label. -/
structure Simulation
    (witness : Contract.Witness source terms rows rowsP environment rowType pathType carriedStatType choiceType labelType)
    (reading : lanes.Reading environment rowType statType choiceType reportType)
    (recording : Genealogy.Recording capacity context row stat choice mark) (markType : FirstOrder mark) where
  probeP : Pure recording.probe
  /-- The template's statistic in the run's. -/
  view : stat.denote base → carriedStat.denote base
  viewM : MeasurableMap statType.space carriedStatType.space view
  /-- What the run's statistic keeps true. -/
  holds : stat.denote base → Prop
  /-- The template's label in a run's mark. -/
  markLabel : mark.denote base → label.denote base
  markLabelM : MeasurableMap markType.space labelType.space markLabel
  start_holds : ∀ ρ, holds (lanes.start.eval base reading.startP ρ)
  start_view : ∀ ρ, view (lanes.start.eval base reading.startP ρ) = terms.start.eval base witness.startP ρ
  update_holds : ∀ c r s ρ, holds s → lanes.fits.eval base reading.fitsP (c, r, s, ρ) = true →
    holds (lanes.update.eval base reading.updateP (c, r, s, ρ))
  propose_view : ∀ r s ρ, holds s → reading.proposeI.kernel (r, s, ρ) = witness.proposeI.kernel (r, view s, ρ)
  weight_view : ∀ c r s ρ, holds s →
    lanes.weight.eval base reading.weightP (c, r, s, ρ) = terms.weight.eval base witness.weightTP (c, r, view s, ρ)
  fits_view : ∀ c r s ρ, holds s → lanes.fits.eval base reading.fitsP (c, r, s, ρ) =
    terms.fits.eval base witness.fitsP (terms.embed.eval base witness.embedP (c, r, view s, ρ), r, view s, ρ)
  update_view : ∀ c r s ρ, holds s → lanes.fits.eval base reading.fitsP (c, r, s, ρ) = true →
    view (lanes.update.eval base reading.updateP (c, r, s, ρ)) = terms.update.eval base witness.updateP (c, r, view s, ρ)
  probe_view : ∀ c r s ρ, holds s → markLabel (recording.probe.eval base probeP (c, r, s, ρ)) =
    terms.embed.eval base witness.embedP (c, r, view s, ρ)

variable
  {witness : Contract.Witness source terms rows rowsP environment rowType pathType carriedStatType
    choiceType labelType}
  {reading : lanes.Reading environment rowType statType choiceType reportType}
  (sim : Simulation witness reading recording markType)
  (laws : History.Laws recording.access source rows rowsP)

/-- Every mark of a history read as its label. -/
def Simulation.project (marks : (History.Labels count capacity mark).denote base) :
    (History.Labels count capacity label).denote base :=
  fun slot lane => sim.markLabel (marks slot lane)

/-- **The stored state, read as the carried population after `k` rows.** A lane's
statistic is viewed, its path is read back from the history, and its weight is the
one it carries at the log's factor. -/
noncomputable def Simulation.carriedOf (k : Nat) (ρ : Env base context)
    (s : (Genealogy.StoredState count capacity stat report mark).denote base) :
    (populationTy count (Contract.Terms.Carried carriedStat path)).denote base :=
  fun lane =>
    ((sim.view (s.1.1.1 lane).1, laws.read ρ (k, s.2.1.1, sim.project s.2.1.2) lane),
      NNReal.mul (factorOf s.1.1.2) (s.1.1.1 lane).2)

/-- What `carriedOf` needs of a stored state: every lane holds. -/
def Simulation.Good (s : (Genealogy.StoredState count capacity stat report mark).denote base) :
    Prop :=
  ∀ lane, sim.holds (s.1.1.1 lane).1

/-- The carried population's weights are the core's at the log's factor. -/
theorem Simulation.carriedOf_mean (k : Nat) (ρ : Env base context)
    (s : (Genealogy.StoredState count capacity stat report mark).denote base) :
    Inference.meanWeight (churchLanes count) (sim.carriedOf laws k ρ s) =
      NNReal.mul (factorOf s.1.1.2) (Inference.meanWeight (churchLanes count) s.1.1.1) :=
  (meanWeight_read (draws' := scaled (factorOf s.1.1.2) s.1.1.1) (churchLanes count)
      (fun _ => rfl)).trans
    (meanWeight_scaled _ _ _)

include laws in
omit [NeZero count] in
/-- Recording marks and recording their labels write one history. -/
theorem Simulation.record_project (ρ : Env base context) (r : row.denote base)
    (parents : Shape.Index [count] → Shape.Index [count])
    (marks : Shape.Index [count] → mark.denote base)
    (ancestors : (History.Ancestors count capacity).denote base)
    (labelsSoFar : (History.Labels count capacity mark).denote base)
    (markP : Pure (recording.access.record (count := count) (label := mark)))
    (labelP : Pure (recording.access.record (count := count) (label := label))) :
    let atMark :=
      recording.access.record.eval base markP (parents, marks, r, ancestors, labelsSoFar, ρ)
    let atLabel := recording.access.record.eval base labelP
      (parents, (fun lane => sim.markLabel (marks lane)), r, ancestors, sim.project labelsSoFar, ρ)
    atMark.1 = atLabel.1 ∧ sim.project atMark.2 = atLabel.2 := by
  intro atMark atLabel
  have writtenMark : atMark = _ := laws.record_eval markP parents marks r ancestors labelsSoFar ρ
  have writtenLabel : atLabel = _ :=
    laws.record_eval labelP parents _ r ancestors (sim.project labelsSoFar) ρ
  rw [writtenMark, writtenLabel]
  refine ⟨rfl, ?_⟩
  funext slot lane
  simp only [Simulation.project]
  cases Shape.indexEqual [capacity] slot (laws.slotOf ρ r) <;> rfl

variable (recordingReading : recording.Reading)

include reading markType recordingReading

/-- The record's site reads the draw's ancestors, a mark per lane and the history. -/
theorem recordSite_eval (next : (Genealogy.CoreState count stat report).denote base)
    (d : (Genealogy.Drawn count stat choice).denote base) (r : row.denote base)
    (c : (Genealogy.CoreState count stat report).denote base)
    (h : Ty.denote
      (Ty.product
        (Ty.product (History.Ancestors count capacity) (History.Labels count capacity mark))
        (Evidence.Means capacity))
      base)
    (ρ : Env base context) :
    RePPL.Ch.Syntax.Binding.Substitution.eval base
        (Genealogy.Lanes.recordSite recording).substitution
        (reading.recordSite_pure markType recordingReading) (next, d, r, (c, h), ρ) =
      (d.1,
        (fun lane =>
          recording.probe.eval base recordingReading.probeP (d.2.2 lane, r, (d.2.1 lane).1, ρ)),
        r, h.1.1, h.1.2, ρ) := by
  apply Env.ext
  intro ty boundVar
  simp only [RePPL.Ch.Syntax.Binding.Substitution.eval, Var.get_tabulate]
  match boundVar with
  | .tail .head =>
    simp only [Genealogy.Lanes.recordSite, Assignment.substitution, Assignment.get_cons_head, Assignment.get_cons_tail,
    phrase_eval, Var.get]
    funext lane
    exact laneValue_eval (state := Genealogy.StoredState count capacity stat report mark) reading recordingReading.probeP _ lane next d r (c, h) ρ
  | .head | .tail (.tail .head) | .tail (.tail (.tail .head)) | .tail (.tail (.tail (.tail .head)))
    | .tail (.tail (.tail (.tail (.tail _)))) =>
    simp only [Genealogy.Lanes.recordSite, Assignment.substitution, Assignment.get_cons_head, Assignment.get_cons_tail,
    Assignment.get_base, Substitution.ofRenaming, Renaming.shift_cons, Renaming.shift_nil, phrase_eval, Var.get]

omit recordingReading in
/-- The means' site reads the next state's mean, the row and the means. -/
theorem meanSite_eval (next : (Genealogy.CoreState count stat report).denote base)
    (d : (Genealogy.Drawn count stat choice).denote base) (r : row.denote base)
    (c : (Genealogy.CoreState count stat report).denote base)
    (h : Ty.denote
      (Ty.product
        (Ty.product (History.Ancestors count capacity) (History.Labels count capacity mark))
        (Evidence.Means capacity))
      base)
    (ρ : Env base context) :
    RePPL.Ch.Syntax.Binding.Substitution.eval base Genealogy.Lanes.meanSite.substitution
        (reading.meanSite_pure markType) (next, d, r, (c, h), ρ) =
      (Inference.meanWeight (churchLanes count) next.1.1, r, h.2, ρ) := by
  apply Env.ext
  intro ty boundVar
  simp only [RePPL.Ch.Syntax.Binding.Substitution.eval, Var.get_tabulate]
  match boundVar with
  | .head =>
    have current := FirstOrderContext.cons (Genealogy.Lanes.drawnType count statType choiceType) (FirstOrderContext.cons rowType
      (FirstOrderContext.cons (Genealogy.Lanes.storedType count capacity statType reportType markType) environment))
    exact stateMean_eval current statType reportType next (d, r, (c, h), ρ) _
  | .tail .head | .tail (.tail .head) | .tail (.tail (.tail _)) =>
    simp only [Genealogy.Lanes.meanSite, Assignment.substitution, Assignment.get_cons_head, Assignment.get_cons_tail,
    Assignment.get_base, Substitution.ofRenaming, Renaming.shift_cons, Renaming.shift_nil, phrase_eval, Var.get]

omit reading [NeZero count] in
/-- A recording of marks is pure. -/
theorem markRecord_pure : Pure (recording.access.record (count := count) (label := mark)) := by
  have slotP := recordingReading.slotP
  unfold Core.Pure at slotP ⊢
  simp only [History.Access.record, Phrase.admitted, Phrase.admitted_rename, slotP, markType.total,
    Ty.total, Bool.and_self]

omit reading markType in
/-- A recording of a row's mean is pure. -/
theorem meanRecord_pure : Pure (recording.access.recordMean) := by
  have slotP := recordingReading.slotP
  unfold Core.Pure at slotP ⊢
  simp only [History.Access.recordMean, Phrase.admitted, Phrase.admitted_rename, slotP, Ty.total,
    Bool.and_self]

/-- The stored state after a draw: the core's next state, and the history and means
with this row written. -/
noncomputable def storedPoint (d : (Genealogy.Drawn count stat choice).denote base)
    (r : row.denote base) (c : (Genealogy.CoreState count stat report).denote base)
    (h : Ty.denote
      (Ty.product
        (Ty.product (History.Ancestors count capacity) (History.Labels count capacity mark))
        (Evidence.Means capacity))
      base)
    (ρ : Env base context) : (Genealogy.StoredState count capacity stat report mark).denote base :=
  let outs := lanes.outcomes.eval base reading.outcomes_pure (d, r, c, ρ)
  let next := lanes.nextPopulation.eval base reading.nextPopulation_pure (outs, d, r, c, ρ)
  (((next, Genealogy.Lanes.accumulated.eval base reading.accumulated_pure (c, ρ)),
      settledScalars reading (next, outs, c.2, ρ)),
    (recording.access.record.eval base (markRecord_pure (markType := markType) recordingReading)
        (d.1,
          (fun lane =>
            recording.probe.eval base recordingReading.probeP (d.2.2 lane, r, (d.2.1 lane).1, ρ)),
          r, h.1.1, h.1.2, ρ),
      recording.access.recordMean.eval base (meanRecord_pure recordingReading)
        (Inference.meanWeight (churchLanes count) next, r, h.2, ρ)))

/-- A stored row past its draw is the point mass at `storedPoint`. -/
theorem storedBody_point (d : (Genealogy.Drawn count stat choice).denote base) (r : row.denote base)
    (c : (Genealogy.CoreState count stat report).denote base)
    (h : Ty.denote
      (Ty.product
        (Ty.product (History.Ancestors count capacity) (History.Labels count capacity mark))
        (Evidence.Means capacity))
      base)
    (ρ : Env base context) :
    (reading.storedBody_meaning markType recordingReading).kernel (d, r, (c, h), ρ) =
      Measure.dirac (Genealogy.Lanes.storedType count capacity statType reportType markType).space
        (storedPoint (reading := reading) (markType := markType) recordingReading d r c h ρ) := by
  have written := reading.recorded_pure (count := count) markType recordingReading
  have returned : FirstOrderInterpretation
      (FirstOrderContext.cons (Genealogy.Lanes.coreType count statType reportType)
        (FirstOrderContext.cons (Genealogy.Lanes.drawnType count statType choiceType)
          (FirstOrderContext.cons rowType
            (FirstOrderContext.cons
              (Genealogy.Lanes.storedType count capacity statType reportType markType)
              environment))))
      (Genealogy.Lanes.storedType count capacity statType reportType markType)
      (.ret (Genealogy.Lanes.recorded recording)) := FirstOrderInterpretation.ret written
  rw [FirstOrderInterpretation.kernel_bind_apply
      (Genealogy.Lanes.coreType count statType reportType) _ returned,
    FirstOrderInterpretation.kernel_call_apply _ reading.finish_meaning
      (reading.storedFinishSite_pure markType)
      (Genealogy.Lanes.safe_images (reading.storedFinishSite_pure markType))]
  simp only [Genealogy.Lanes.storedFinishSite, Substitution.eval, Env.tabulate,
    Assignment.substitution, Assignment.get_cons_head, Assignment.get_cons_tail,
    Assignment.get_base, Substitution.ofRenaming, Renaming.shift_cons, Renaming.shift_nil,
    phrase_eval, Var.get, Env.tabulate_get]
  rw [finish_eval reading d r c ρ, Measure.dirac_bind, Kernel.precomp_apply,
    FirstOrderInterpretation.kernel_ret_eval written]
  refine congrArg _ ?_
  simp only [Genealogy.Lanes.recorded, phrase_eval, Var.get, storedPoint]
  rw [eval_call_pure (markRecord_pure (markType := markType) recordingReading) _
      (reading.recordSite_pure markType recordingReading),
    eval_call_pure (meanRecord_pure recordingReading) _ (reading.meanSite_pure markType),
    recordSite_eval (reading := reading) (markType := markType) recordingReading,
    meanSite_eval (reading := reading) (markType := markType)]

omit reading recordingReading markType in
/-- The source's write is measurable in the label and the path at a fixed row. -/
theorem writeAt_measurable (environment : FirstOrderContext context) (rowType : FirstOrder row)
    (pathType : FirstOrder path) (labelType : FirstOrder label) (ρ : Env base context)
    (r : row.denote base) :
    MeasurableMap (Space.product labelType.space pathType.space) pathType.space fun point =>
      laws.writeAt ρ point.1 r point.2 :=
  MeasurableMap.comp
    (valueMeasurable
      (FirstOrderContext.cons labelType
        (FirstOrderContext.cons rowType (FirstOrderContext.cons pathType environment)))
      pathType source.write laws.writeP)
    (Space.pair_measurable (Space.first_measurable _ _)
      (Space.pair_measurable (MeasurableMap.constant _ _ r)
        (Space.pair_measurable (Space.second_measurable _ _) (MeasurableMap.constant _ _ ρ))))

omit recordingReading [NeZero count] in
/-- The read of a stored state is measurable in that state. -/
theorem Simulation.carriedOf_measurable (k : Nat) (ρ : Env base context) :
    MeasurableMap (Genealogy.Lanes.storedType count capacity statType reportType markType).space
      (populationType count (.product carriedStatType pathType)).space
      (sim.carriedOf laws k ρ) := by
  have historyM : MeasurableMap
      (Genealogy.Lanes.storedType count capacity statType reportType markType).space
      (Space.product (FirstOrder.tensor [capacity] (.tensor [count] (.index [count]))).space
        (FirstOrder.tensor [capacity] (.tensor [count] labelType)).space)
      (fun s => (s.2.1.1, sim.project s.2.1.2)) :=
    Space.pair_measurable
      (MeasurableMap.comp (Space.first_measurable _ _)
        (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _)))
      (Space.pi_measurable fun slot =>
        Space.pi_measurable fun lane =>
          MeasurableMap.comp sim.markLabelM
            (MeasurableMap.comp
              (Space.coordinate_measurable (fun _ : Shape.Index [count] => markType.space) lane)
              (MeasurableMap.comp
                (Space.coordinate_measurable
                  (fun _ : Shape.Index [capacity] => (FirstOrder.tensor [count] markType).space)
                  slot)
                (MeasurableMap.comp (Space.second_measurable _ _)
                  (MeasurableMap.comp (Space.first_measurable _ _)
                    (Space.second_measurable _ _))))))
  have pathsM : MeasurableMap
      (Genealogy.Lanes.storedType count capacity statType reportType markType).space
      (FirstOrder.tensor [count] pathType).space (fun s lane =>
        History.carried (laws.writeAt ρ) (source.initial.eval base laws.initialP ρ)
          (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)) s.2.1.1
          (sim.project s.2.1.2) k lane) :=
    MeasurableMap.comp
      (carried_measurable (count := count) (capacity := capacity) labelType pathType
        (laws.writeAt ρ) (source.initial.eval base laws.initialP ρ)
        (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ))
        (writeAt_measurable laws environment rowType pathType labelType ρ) k)
      historyM
  have laneM : ∀ lane,
      MeasurableMap (Genealogy.Lanes.storedType count capacity statType reportType markType).space
        (FirstOrder.product statType (.real .nonneg)).space fun s => s.1.1.1 lane := fun lane =>
          MeasurableMap.comp
            (Space.coordinate_measurable
              (fun _ : Shape.Index [count] => (FirstOrder.product statType (.real .nonneg)).space)
              lane)
            (MeasurableMap.comp (Space.first_measurable _ _)
              (MeasurableMap.comp (Space.first_measurable _ _) (Space.first_measurable _ _)))
  have byLane : ∀ lane,
      MeasurableMap (Genealogy.Lanes.storedType count capacity statType reportType markType).space
        (FirstOrder.product (.product carriedStatType pathType) (.real .nonneg)).space
        (fun s => sim.carriedOf laws k ρ s lane) := by
    intro lane
    have viewed : MeasurableMap
        (Genealogy.Lanes.storedType count capacity statType reportType markType).space
        carriedStatType.space (fun s => sim.view (s.1.1.1 lane).1) :=
      MeasurableMap.comp sim.viewM (MeasurableMap.comp (Space.first_measurable _ _) (laneM lane))
    have path' : MeasurableMap
        (Genealogy.Lanes.storedType count capacity statType reportType markType).space
        pathType.space (fun s => laws.read ρ (k, s.2.1.1, sim.project s.2.1.2) lane) :=
      MeasurableMap.comp
        (Space.coordinate_measurable (fun _ : Shape.Index [count] => pathType.space) lane) pathsM
    have weighted : MeasurableMap
        (Genealogy.Lanes.storedType count capacity statType reportType markType).space
        ((FirstOrder.real .nonneg)).space
        (fun s => NNReal.mul (factorOf s.1.1.2) (s.1.1.1 lane).2) :=
      weightMul_measurable
        (MeasurableMap.comp factorOf_measurable
          (MeasurableMap.comp (Space.second_measurable _ _)
            (MeasurableMap.comp (Space.first_measurable _ _) (Space.first_measurable _ _))))
        (MeasurableMap.comp (Space.second_measurable _ _) (laneM lane))
    have paired : MeasurableMap
        (Genealogy.Lanes.storedType count capacity statType reportType markType).space
        (Space.product (Space.product carriedStatType.space pathType.space)
          ((FirstOrder.real .nonneg)).space)
        (fun s =>
          ((sim.view (s.1.1.1 lane).1, laws.read ρ (k, s.2.1.1, sim.project s.2.1.2) lane),
            NNReal.mul (factorOf s.1.1.2) (s.1.1.1 lane).2)) :=
      Space.pair_measurable (Space.pair_measurable viewed path') weighted
    exact @paired
  have composed : MeasurableMap
      (Genealogy.Lanes.storedType count capacity statType reportType markType).space
      (Space.pi fun _ : Shape.Index [count] =>
        (FirstOrder.product (.product carriedStatType pathType) (.real .nonneg)).space)
      (fun s lane => sim.carriedOf laws k ρ s lane) := Space.pi_measurable byLane
  exact @composed

/-- **A row commutes with the read.** The stored state past a draw reads as each
lane's proposed next state at its gathered carried lane, weighted by the carried
mean. -/
theorem Simulation.point_commutes (ρ : Env base context) (visited : List (row.denote base))
    (r : row.denote base) (rest : List (row.denote base))
    (position : Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ) =
      visited ++ r :: rest)
    (c : (Genealogy.CoreState count stat report).denote base)
    (h : Ty.denote
      (Ty.product
        (Ty.product (History.Ancestors count capacity) (History.Labels count capacity mark))
        (Evidence.Means capacity))
      base)
    (good : sim.Good (c, h)) (parents : Shape.Index [count] → Shape.Index [count])
    (table : Shape.Index [count] → choice.denote base) :
    sim.carriedOf laws (visited.length + 1) ρ
        (storedPoint (reading := reading) (markType := markType) recordingReading
          (parents, gathered c.1.1 parents, table) r c h ρ) =
      fun lane =>
        ((proposedLane witness
            (gathered (sim.carriedOf laws visited.length ρ (c, h)) parents lane).1 r ρ
            (table lane)).1,
          NNReal.mul (gathered (sim.carriedOf laws visited.length ρ (c, h)) parents lane).2
            (proposedLane witness
              (gathered (sim.carriedOf laws visited.length ρ (c, h)) parents lane).1 r ρ
              (table lane)).2) := by
  funext lane
  let d : (Genealogy.Drawn count stat choice).denote base :=
    (parents, gathered c.1.1 parents, table)
  let gs : stat.denote base := (c.1.1 (parents lane)).1
  have hold : sim.holds gs := good (parents lane)
  let outs := lanes.outcomes.eval base reading.outcomes_pure (d, r, c, ρ)
  let next := lanes.nextPopulation.eval base reading.nextPopulation_pure (outs, d, r, c, ρ)
  let cur : (Contract.Terms.Carried carriedStat path).denote base :=
    (gathered (sim.carriedOf laws visited.length ρ (c, h)) parents lane).1
  have fitRead : (outs lane).2 = lanes.fits.eval base reading.fitsP (table lane, r, gs, ρ) :=
    congrArg Prod.snd (outcomes_eval reading d r c ρ lane)
  have nextLane : next lane =
      (cond (outs lane).2 (lanes.update.eval base reading.updateP (table lane, r, gs, ρ)) gs,
        NNReal.mul (alive (Inference.meanWeight (churchLanes count) c.1.1))
          (NNReal.mul (lanes.weight.eval base reading.weightP (table lane, r, gs, ρ))
            (cond (outs lane).2 NNReal.one NNReal.zero))) :=
    nextPopulation_eval reading outs d r c ρ lane
  have scaleLane : NNReal.mul
        (factorOf (Genealogy.Lanes.accumulated.eval base reading.accumulated_pure (c, ρ)))
        (next lane).2 =
      NNReal.mul (Inference.meanWeight (churchLanes count) (scaled (factorOf c.1.2) c.1.1))
        (NNReal.mul (lanes.weight.eval base reading.weightP (table lane, r, gs, ρ))
          (cond (outs lane).2 NNReal.one NNReal.zero)) :=
    next_scale reading c d r ρ (fun _ => rfl) outs lane
  have proposedFirst : (proposedLane witness cur r ρ (table lane)).1 =
      (cond
          (terms.fits.eval base witness.fitsP
            (terms.embed.eval base witness.embedP (table lane, r, sim.view gs, ρ), r, sim.view gs,
              ρ))
          (terms.update.eval base witness.updateP (table lane, r, sim.view gs, ρ)) (sim.view gs),
        source.write.eval base witness.writeP
          (terms.embed.eval base witness.embedP (table lane, r, sim.view gs, ρ), r, cur.2, ρ)) :=
    witness.next_eval _ _ _ _
  have proposedSecond : (proposedLane witness cur r ρ (table lane)).2 =
      NNReal.mul (terms.weight.eval base witness.weightTP (table lane, r, sim.view gs, ρ))
        (cond
          (terms.fits.eval base witness.fitsP
            (terms.embed.eval base witness.embedP (table lane, r, sim.view gs, ρ), r, sim.view gs,
              ρ))
          NNReal.one NNReal.zero) := witness.laneWeight_eval _ _ _ _
  have fitView := sim.fits_view (table lane) r gs ρ hold
  have weightView := sim.weight_view (table lane) r gs ρ hold
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · show sim.view (next lane).1 = (proposedLane witness cur r ρ (table lane)).1.1
    rw [proposedFirst, nextLane, fitRead]
    rw [fitView]
    cases fits : terms.fits.eval base witness.fitsP (terms.embed.eval base witness.embedP (table lane, r, sim.view gs, ρ), r, sim.view gs, ρ) with
    | false => rfl
    | true => exact sim.update_view (table lane) r gs ρ hold (fitView.trans fits)
  · let marks := fun lane' =>
      recording.probe.eval base recordingReading.probeP
        (table lane', r, (gathered c.1.1 parents lane').1, ρ)
    have written := sim.record_project laws ρ r parents marks h.1.1 h.1.2
      (markRecord_pure (markType := markType) recordingReading)
      (laws.record_pure (labelType := labelType))
    have commute := laws.carried_record (labelType := labelType) ρ visited r rest position h.1.1
      (sim.project h.1.2) parents (fun lane' => sim.markLabel (marks lane')) lane
    have sameAncestors := written.1
    have sameLabels := written.2
    show laws.read ρ
        (visited.length + 1,
          (recording.access.record.eval base
            (markRecord_pure (markType := markType) recordingReading)
            (parents, marks, r, h.1.1, h.1.2, ρ)).1,
          sim.project (recording.access.record.eval base
            (markRecord_pure (markType := markType) recordingReading)
            (parents, marks, r, h.1.1, h.1.2, ρ)).2)
        lane = (proposedLane witness cur r ρ (table lane)).1.2
    rw [sameAncestors, sameLabels, proposedFirst]
    refine commute.trans ?_
    show source.write.eval base laws.writeP (sim.markLabel (marks lane), r, cur.2, ρ) = _
    have labelRead : sim.markLabel (marks lane) =
        terms.embed.eval base witness.embedP (table lane, r, sim.view gs, ρ) :=
      sim.probe_view (table lane) r gs ρ hold
    rw [labelRead]
  · show NNReal.mul
        (factorOf (Genealogy.Lanes.accumulated.eval base reading.accumulated_pure (c, ρ)))
        (next lane).2 =
      NNReal.mul
        (Inference.meanWeight (churchLanes count) (sim.carriedOf laws visited.length ρ (c, h)))
        (proposedLane witness cur r ρ (table lane)).2
    rw [scaleLane, proposedSecond, meanWeight_scaled, sim.carriedOf_mean, fitRead, fitView,
      weightView]

omit sim laws recordingReading in
/-- The stored row, as its draw and then its body. -/
theorem storedStep_body (recordingReading : recording.Reading) (r : row.denote base)
    (c : (Genealogy.CoreState count stat report).denote base)
    (h : Ty.denote
      (Ty.product
        (Ty.product (History.Ancestors count capacity) (History.Labels count capacity mark))
        (Evidence.Means capacity))
      base)
    (ρ : Env base context) :
    (reading.storedStep_meaning markType recordingReading).kernel (r, (c, h), ρ) =
      (reading.draw_meaning.kernel (r, c.1.1, ρ)).bind
        ((reading.storedBody_meaning markType recordingReading).kernel.precomp
          (fun d => (d, r, (c, h), ρ))
          (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _))) := by
  refine (FirstOrderInterpretation.kernel_bind_apply
      (Genealogy.Lanes.drawnType count statType choiceType)
      (reading.storedStep_meaning markType recordingReading)
      (reading.storedBody_meaning markType recordingReading) (r, (c, h), ρ)).trans
    ?_
  rw [FirstOrderInterpretation.kernel_call_apply _ reading.draw_meaning
      (reading.storedDrawSite_pure markType)
      (Genealogy.Lanes.safe_images (reading.storedDrawSite_pure markType))]
  simp only [Genealogy.Lanes.storedDrawSite, Substitution.eval, Env.tabulate,
    Assignment.substitution, Assignment.get_cons_head, Assignment.get_cons_tail,
    Assignment.get_base, Substitution.ofRenaming, Renaming.shift_cons, Renaming.shift_nil,
    phrase_eval, Var.get, Env.tabulate_get]

/-- **One stored row reads as one step of the carried population.** -/
theorem Simulation.stored_step
    (samplerI : FirstOrderInterpretation
      (FirstOrderContext.cons (.product carriedStatType pathType)
        (FirstOrderContext.cons rowType environment))
      (.product (.product carriedStatType pathType) (.real .nonneg)) (terms.laneSampler source))
    (ρ : Env base context) (visited : List (row.denote base)) (r : row.denote base)
    (rest : List (row.denote base))
    (position : Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ) =
      visited ++ r :: rest)
    (c : (Genealogy.CoreState count stat report).denote base)
    (h : Ty.denote
      (Ty.product
        (Ty.product (History.Ancestors count capacity) (History.Labels count capacity mark))
        (Evidence.Means capacity))
      base)
    (good : sim.Good (c, h)) :
    ((reading.storedStep_meaning markType recordingReading).kernel (r, (c, h), ρ)).map
        (sim.carriedOf laws (visited.length + 1) ρ) (sim.carriedOf_measurable laws _ ρ) =
      (Prefixes.prefixPopulationStep_firstOrder (count := count) (environment := environment)
          (rowType := rowType) (stateType := .product carriedStatType pathType) samplerI).kernel
        (r, sim.carriedOf laws visited.length ρ (c, h), ρ) := by
  obtain ⟨K, bound, point⟩ := draw_factor reading r c.1.1 ρ
  obtain ⟨Q, boundQ, pointQ⟩ := prefix_factor (environment := environment) (rowType := rowType) (stateType := .product carriedStatType pathType) samplerI r (sim.carriedOf laws visited.length ρ (c, h)) ρ
  have sameAncestors : ancestorKernel count environment statType ρ c.1.1 =
      ancestorKernel count (FirstOrderContext.cons rowType environment)
        (.product carriedStatType pathType) (r, ρ) (sim.carriedOf laws visited.length ρ (c, h)) :=
    (ancestors_scale environment statType ρ c.1.1 (factorOf_ne_zero c.1.2)).symm.trans
      (ancestors_weights environment statType (FirstOrderContext.cons rowType environment)
        (.product carriedStatType pathType) ρ (r, ρ) _ _ (fun _ => rfl))
  rw [storedStep_body (reading := reading) (markType := markType) recordingReading r c h ρ, boundQ,
    bound, Measure.map_bind, Measure.bind_assoc, sameAncestors]
  refine congrArg (Measure.bind _) (Kernel.ext fun parents => ?_)
  let popC := gathered (sim.carriedOf laws visited.length ρ (c, h)) parents
  let family : Shape.Index [count] → GradedKernel (Space.discrete Unit) choiceType.space .prob :=
    proposal environment rowType carriedStatType choiceType witness.proposeI r
      (fun lane => (popC lane).1.1) ρ
  let function := fun lane => proposedLane witness (popC lane).1 r ρ
  have functionM : ∀ lane,
      MeasurableMap choiceType.space
        (FirstOrder.product (.product carriedStatType pathType) (.real .nonneg)).space
        (function lane) := fun lane => proposedLane_measurable witness (popC lane).1 r ρ
  have law : ∀ lane,
      samplerI.kernel ((popC lane).1, r, ρ) =
        ((family lane).kernel ()).map (function lane) (functionM lane) := fun lane =>
          sampler_map witness samplerI r (popC lane).1 ρ
  have chosen : choices environment rowType statType choiceType reading.proposeI r
        (fun lane => (gathered c.1.1 parents lane).1) ρ =
      (GradedKernel.product [count] family).kernel () :=
    GradedKernel.product_congr_at [count] _ _ _ _ fun lane =>
      sim.propose_view r _ ρ (good (parents lane))
  rw [Kernel.comp_apply, point parents, pointQ parents,
    propagated_lanes (environment := environment) (rowType := rowType)
      (stateType := .product carriedStatType pathType) samplerI family function functionM popC r ρ
      law,
    chosen]
  refine (Measure.bind_map _ _ _ _).trans ?_
  refine Eq.trans
    (congrArg (Measure.bind _)
      (Kernel.ext fun table => ?_ : _ = Kernel.deterministic _
          (Space.pi_measurable fun lane =>
            MeasurableMap.comp
              (MeasurableMap.comp
                (scaledLane_measurable (.product carriedStatType pathType) (popC lane).2)
                (functionM lane))
              (Space.coordinate_measurable (fun _ : Shape.Index [count] => choiceType.space)
                lane))))
    (Measure.bind_deterministic _ _ _)
  rw [Kernel.precomp_apply, Kernel.map_apply, Kernel.precomp_apply,
    storedBody_point (reading := reading) (markType := markType) recordingReading,
    Measure.map_dirac, Kernel.deterministic_apply,
    sim.point_commutes laws recordingReading ρ visited r rest position c h good parents table]
  rfl

/-- A lane's statistic after a stored row still holds. -/
theorem Simulation.storedPoint_good (c : (Genealogy.CoreState count stat report).denote base)
    (h : Ty.denote
      (Ty.product
        (Ty.product (History.Ancestors count capacity) (History.Labels count capacity mark))
        (Evidence.Means capacity))
      base)
    (good : sim.Good (c, h)) (ρ : Env base context) (r : row.denote base)
    (parents : Shape.Index [count] → Shape.Index [count])
    (table : Shape.Index [count] → choice.denote base) :
    sim.Good (storedPoint (reading := reading) (markType := markType) recordingReading
      (parents, gathered c.1.1 parents, table) r c h ρ) := by
  intro lane
  let d : (Genealogy.Drawn count stat choice).denote base :=
    (parents, gathered c.1.1 parents, table)
  let outs := lanes.outcomes.eval base reading.outcomes_pure (d, r, c, ρ)
  have fitRead : (outs lane).2 =
      lanes.fits.eval base reading.fitsP (table lane, r, (c.1.1 (parents lane)).1, ρ) :=
    congrArg Prod.snd (outcomes_eval reading d r c ρ lane)
  have nextLane := nextPopulation_eval reading outs d r c ρ lane
  show sim.holds
    (lanes.nextPopulation.eval base reading.nextPopulation_pure (outs, d, r, c, ρ) lane).1
  rw [nextLane]
  show sim.holds (cond (outs lane).2
    (lanes.update.eval base reading.updateP (table lane, r, (c.1.1 (parents lane)).1, ρ))
    (c.1.1 (parents lane)).1)
  rw [fitRead]
  cases fits : lanes.fits.eval base reading.fitsP (table lane, r, (c.1.1 (parents lane)).1, ρ) with
  | false => exact good (parents lane)
  | true => exact sim.update_holds _ _ _ _ (good (parents lane)) fits

omit sim in
/-- A stored row settles on any property of the points past its draws. -/
theorem stored_settles_points (r : row.denote base)
    (c : (Genealogy.CoreState count stat report).denote base)
    (h : Ty.denote
      (Ty.product
        (Ty.product (History.Ancestors count capacity) (History.Labels count capacity mark))
        (Evidence.Means capacity))
      base)
    (ρ : Env base context)
    (holds : (Genealogy.StoredState count capacity stat report mark).denote base → Prop)
    (each : ∀ parents table,
      holds (storedPoint (reading := reading) (markType := markType) recordingReading
        (parents, gathered c.1.1 parents, table) r c h ρ)) :
    Settles ((reading.storedStep_meaning markType recordingReading).kernel (r, (c, h), ρ))
      holds := by
  obtain ⟨K, bound, point⟩ := draw_factor reading r c.1.1 ρ
  rw [storedStep_body (reading := reading) (markType := markType) recordingReading r c h ρ, bound,
    Measure.bind_assoc]
  have always : ∀ {α : Type} {space : Space α} (measure : Measure space),
      Settles measure (fun _ : α => True) := by
    intro α space measure β target first second agree
    exact congrArg (Measure.bind measure) (Kernel.ext fun value => agree value trivial)
  refine @settles_bind _ _ _ _ _ _ (fun _ => True) _ (always _) fun parents _ => ?_
  rw [Kernel.comp_apply, point parents]
  refine (congrArg (fun law => Settles law holds) (Measure.bind_map _ _ _ _)).mpr ?_
  refine @settles_bind _ _ _ _ _ _ (fun _ => True) _ (always _) fun table _ => ?_
  refine (congrArg (fun law => Settles law holds)
      (storedBody_point (reading := reading) (markType := markType) recordingReading
        (parents, gathered c.1.1 parents, table) r c h ρ)).mpr
    ?_
  exact @settles_dirac _ _ _ _ (each parents table)

/-- After a stored row every lane still holds. -/
theorem Simulation.stored_settles (r : row.denote base)
    (c : (Genealogy.CoreState count stat report).denote base)
    (h : Ty.denote
      (Ty.product
        (Ty.product (History.Ancestors count capacity) (History.Labels count capacity mark))
        (Evidence.Means capacity))
      base)
    (good : sim.Good (c, h)) (ρ : Env base context) :
    Settles ((reading.storedStep_meaning markType recordingReading).kernel (r, (c, h), ρ))
      sim.Good :=
  stored_settles_points (reading := reading) (markType := markType) recordingReading r c h ρ
    sim.Good (sim.storedPoint_good recordingReading c h good ρ r)

omit [NeZero count] markType in
/-- A stored run's start is pure. -/
theorem storedInitial_pure : Pure (lanes.storedInitial (count := count) recording) := by
  have startP := reading.startP
  have unitP := reading.unitP
  have blankP := recordingReading.blankP
  have initialP : Pure (lanes.initial (count := count)) := by
    unfold Core.Pure at startP unitP ⊢
    simp only [Genealogy.Lanes.initial, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename,
      startP, unitP, Ty.total, Bool.and_self]
  unfold Core.Pure at initialP blankP ⊢
  simp only [Genealogy.Lanes.storedInitial, Phrase.admitted, Phrase.admitted_rename, initialP,
    blankP, Ty.total, Bool.and_self]

omit [NeZero count] in
/-- The stored run's start reads as the carried population's. -/
theorem Simulation.start_carried (ρ : Env base context) :
    sim.carriedOf laws 0 ρ
        ((lanes.storedInitial recording).eval base
          (storedInitial_pure (reading := reading) recordingReading) ρ) =
      (carriedStart source terms count).eval base (carriedStart_pure witness) ρ := by
  funext lane
  have startView := sim.start_view ρ
  simp only [Genealogy.Lanes.storedInitial, Genealogy.Lanes.initial, carriedStart,
    Simulation.carriedOf, phrase_eval, Phrase.weaken, Phrase.eval_rename, JDen.comap,
    Renaming.eval_weaken]
  refine Prod.ext (Prod.ext startView rfl) ?_
  show NNReal.mul
      (factorOf (LiteralForm.denote base (place := .top) (.real .all) (⟨0, rfl⟩ : RatIn .all)))
      (LiteralForm.denote base (place := .top) (.real .nonneg) (⟨1, rfl⟩ : RatIn .nonneg)) =
    LiteralForm.denote base (place := .top) (.real .nonneg) (⟨1, rfl⟩ : RatIn .nonneg)
  rw [factorOf_zero, NNReal.one_mul]

/-- **The stored run reads as the carried population.** After every row of the list
the stored law, read through `carriedOf`, is the population the template's lane
folds. -/
theorem Simulation.stored_carried
    (samplerI : FirstOrderInterpretation
      (FirstOrderContext.cons (.product carriedStatType pathType)
        (FirstOrderContext.cons rowType environment))
      (.product (.product carriedStatType pathType) (.real .nonneg)) (terms.laneSampler source))
    (storedI : FirstOrderInterpretation environment
      (Genealogy.Lanes.storedType count capacity statType reportType markType)
      (lanes.stored recording rows))
    (deliveredI : FirstOrderInterpretation environment
      (populationType count (.product carriedStatType pathType))
      (Code.foldM (.ret (carriedStart source terms count))
        (Prefixes.prefixPopulationStep (terms.laneSampler source)) rows))
    (ρ : Env base context) :
    (storedI.kernel ρ).map
        (sim.carriedOf laws
          (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length ρ)
        (sim.carriedOf_measurable laws _ ρ) = deliveredI.kernel ρ := by
  have storedStartP := storedInitial_pure (reading := reading) recordingReading
  have deliveredStartP := carriedStart_pure (count := count) witness
  have storedStart : FirstOrderInterpretation environment
      (Genealogy.Lanes.storedType count capacity statType reportType markType)
      (.ret (lanes.storedInitial recording)) := FirstOrderInterpretation.ret storedStartP
  have deliveredStart : FirstOrderInterpretation environment
      (populationType count (.product carriedStatType pathType))
      (.ret (carriedStart source terms count)) := FirstOrderInterpretation.ret deliveredStartP
  have storedStep := reading.storedStep_meaning markType recordingReading
  have deliveredStep := Prefixes.prefixPopulationStep_firstOrder (count := count)
    (environment := environment) (rowType := rowType)
    (stateType := .product carriedStatType pathType) samplerI
  let values := Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)
  have final :=
    (map_foldList_guarded (read := fun visited => sim.carriedOf laws visited.length ρ)
      (measurable := fun _ => sim.carriedOf_measurable laws _ ρ) (step := storedStep.stepKernelAt ρ)
      (move := deliveredStep.stepKernelAt ρ) (Good := fun _ _ => sim.Good) values
      (initial := storedStart.kernel ρ) (abstractStart := deliveredStart.kernel ρ) (by
        rw [FirstOrderInterpretation.kernel_ret_eval storedStartP,
          FirstOrderInterpretation.kernel_ret_eval deliveredStartP]
        refine Eq.trans ?_ (Measure.map_dirac _ _ _).symm
        exact congrArg _ (sim.start_carried laws recordingReading ρ).symm) (by
          rw [FirstOrderInterpretation.kernel_ret_eval storedStartP]
          refine settles_dirac fun lane => ?_
          simp only [Genealogy.Lanes.storedInitial, Genealogy.Lanes.initial, phrase_eval,
            Phrase.weaken, Phrase.eval_rename, JDen.comap, Renaming.eval_weaken]
          exact sim.start_holds ρ) (fun visited y remaining s path' good => by
            have longer : (visited ++ [y]).length = visited.length + 1 := by
              simp only [List.length_append, List.length_cons, List.length_nil]
            simp only [longer]
            exact sim.stored_step laws recordingReading samplerI ρ visited y remaining path' s.1 s.2
              good) (fun _ y _ s _ good => sim.stored_settles recordingReading y s.1 s.2 good ρ)).1
  have storedFold := FirstOrderInterpretation.kernel_foldM storedI storedStart storedStep rowsP
    (Safe.of_pure rowsP _) ρ
  have deliveredFold := FirstOrderInterpretation.kernel_foldM deliveredI deliveredStart
    deliveredStep rowsP (Safe.of_pure rowsP _) ρ
  exact (congrArg
      (fun law =>
        Measure.map law (sim.carriedOf laws values.length ρ) (sim.carriedOf_measurable laws _ ρ))
      storedFold).trans
    (final.trans deliveredFold.symm)

/-! ### What a run's scalars and means say -/

omit reading markType recordingReading in
/-- A population without weight has no mean. -/
theorem meanWeight_of_zero {α ι : Type} (lanes' : Inference.Lanes ι) {draws : ι → α × NNReal}
    (zero : ∀ lane, (draws lane).2 = NNReal.zero) :
    Inference.meanWeight lanes' draws = NNReal.zero := by
  have total : Inference.totalWeight lanes' draws = NNReal.zero :=
    NNReal.additiveLaws.listSum_map_eq_zero _ _ (fun lane _ => zero lane)
  rw [Inference.meanWeight_eq, total, NNReal.mul_zero]

omit reading markType recordingReading in
/-- A population's mean is zero exactly when its total is. -/
theorem meanWeight_zero_iff {α ι : Type} (lanes' : Inference.Lanes ι) (draws : ι → α × NNReal) :
    Inference.meanWeight lanes' draws = NNReal.zero ↔
      Inference.totalWeight lanes' draws = NNReal.zero := by
  rw [Inference.meanWeight_eq, NNReal.mul_eq_zero_iff]
  exact ⟨fun held => held.resolve_left (Probability.Inference.share_ne_zero lanes'), .inr⟩

omit reading markType recordingReading in
/-- Recording a row's mean writes it at the row's history row. -/
theorem recordMean_eval (laws : History.Laws recording.access source rows rowsP)
    (pure : Pure (recording.access.recordMean)) (mean : NNReal) (r : row.denote base)
    (own : (Evidence.Means capacity).denote base) (ρ : Env base context) :
    recording.access.recordMean.eval base pure (mean, r, own, ρ) =
      fun index => cond (Shape.indexEqual [capacity] index (laws.slotOf ρ r)) mean (own index) := by
  funext index
  simp only [History.Access.recordMean, phrase_eval, Phrase.eval_rename, JDen.comap, Var.get]
  have beneath : Renaming.eval base
        (History.Access.beneathMean (row := row) (capacity := capacity) (context := context))
        (index, mean, r, own, ρ) = (r, ρ) := by
    apply Env.ext
    intro ty boundVar
    simp only [Renaming.eval, Var.get_tabulate]
    cases boundVar with
    | head => rfl
    | tail boundVar => rfl
  rw [beneath]
  unfold History.Laws.slotOf
  cases Shape.indexEqual [capacity] index (recording.access.slot.eval base laws.slotP (r, ρ)) <;>
    rfl

/-- What every state of a stored run after `k` rows says, whatever the statistic: it
has seen `k` rows, it is extinct exactly when no weight remains, the running product
of its means is the carried mean, and its extinction is the first zero of its means. -/
structure RunLaw (k : Nat) (s : (Genealogy.StoredState count capacity stat report mark).denote base) : Prop where
  rows_seen : (s.1.2.1 : Nat) = k
  extinct_iff : (s.1.2.2.2.2).isRight = true ↔ Inference.meanWeight (churchLanes count) s.1.1.1 = NNReal.zero
  running : Evidence.runningMean s.2.2 k =
    NNReal.mul (factorOf s.1.1.2) (Inference.meanWeight (churchLanes count) s.1.1.1)
  first : Evidence.FirstExtinct (Evidence.cumulative s.2.2) k (Evidence.extinctOf s.1.2.2.2.2)

omit reading markType recordingReading in
/-- Writing at row `k` leaves the running product of the rows before. -/
theorem runningMean_congr {own own' : (Evidence.Means capacity).denote base} :
    ∀ k,
      (∀ j < k, Evidence.after own j = Evidence.after own' j) →
        Evidence.runningMean own k = Evidence.runningMean own' k
  | 0, _ => rfl
  | k + 1, same => by
      rw [Evidence.runningMean, Evidence.runningMean, same k (Nat.lt_succ_self k),
        runningMean_congr k fun j below => same j (by omega)]

/-- **A stored row keeps the run's law.** -/
theorem runLaw_step (laws : History.Laws recording.access source rows rowsP) (ρ : Env base context)
    (visited : List (row.denote base)) (r : row.denote base) (rest : List (row.denote base))
    (position : Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ) =
      visited ++ r :: rest)
    (c : (Genealogy.CoreState count stat report).denote base)
    (h : Ty.denote
      (Ty.product
        (Ty.product (History.Ancestors count capacity) (History.Labels count capacity mark))
        (Evidence.Means capacity))
      base)
    (law : RunLaw visited.length (c, h)) (parents : Shape.Index [count] → Shape.Index [count])
    (table : Shape.Index [count] → choice.denote base) :
    RunLaw (visited.length + 1)
      (storedPoint (reading := reading) (markType := markType) recordingReading
        (parents, gathered c.1.1 parents, table) r c h ρ) := by
  let d : (Genealogy.Drawn count stat choice).denote base :=
    (parents, gathered c.1.1 parents, table)
  let outs := lanes.outcomes.eval base reading.outcomes_pure (d, r, c, ρ)
  let next := lanes.nextPopulation.eval base reading.nextPopulation_pure (outs, d, r, c, ρ)
  let a := Inference.meanWeight (churchLanes count) c.1.1
  let a' := Inference.meanWeight (churchLanes count) next
  let own' :=
    recording.access.recordMean.eval base (meanRecord_pure recordingReading) (a', r, h.2, ρ)
  have nextZero : a = NNReal.zero → a' = NNReal.zero := fun zero =>
    meanWeight_of_zero _ fun lane => by
      have read : next lane = _ := nextPopulation_eval reading outs d r c ρ lane
      have gatheredMean : (d.2.1 lane).2 = NNReal.zero := zero
      rw [read]
      show NNReal.mul (alive (d.2.1 lane).2) _ = _
      rw [gatheredMean, alive, ite_eq_left_of_eq_true _ _ (eq_true rfl), NNReal.zero_mul]
  obtain ⟨bound, slot⟩ := laws.slotOf_position ρ visited r rest position
  have written : ∀ j (inside : j < capacity),
      Evidence.after own' j =
        cond
          (Shape.indexEqual [capacity] (History.slotAt j inside)
            (History.slotAt visited.length bound))
          a' (Evidence.after h.2 j) := fun j inside => by
    have recorded := congrFun (recordMean_eval laws (meanRecord_pure recordingReading) a' r h.2 ρ)
      (History.slotAt j inside)
    rw [slot] at recorded
    rw [Evidence.after, Evidence.after, dite_eq_left_of_eq_true (eq_true inside),
      dite_eq_left_of_eq_true (eq_true inside)]
    exact recorded
  have earlier : ∀ j,
      j < visited.length → Evidence.after own' j = Evidence.after h.2 j := fun j below => by
    rw [written j (by omega)]
    cases equal : Shape.indexEqual [capacity] (History.slotAt j (by omega)) (History.slotAt visited.length bound) with
    | false => rfl
    | true =>
        have same :=
          congrArg (fun value : Shape.Index [capacity] => value.1.1) (Shape.indexEqual_iff.mp equal)
        have same : j = visited.length := same
        omega
  have here : Evidence.after own' visited.length = a' := by
    rw [written visited.length bound, Shape.indexEqual_iff.mpr rfl]
    rfl
  have running' : Evidence.runningMean own' (visited.length + 1) =
      NNReal.mul (Evidence.runningMean h.2 visited.length) a' := by
    rw [Evidence.runningMean, here, runningMean_congr visited.length earlier]
  have cumulativeEarlier : ∀ j,
      j < visited.length →
        Evidence.after (Evidence.cumulative own') j =
          Evidence.after (Evidence.cumulative h.2) j := fun j below => by
    rw [Evidence.after_cumulative _ (by omega), Evidence.after_cumulative _ (by omega)]
    exact runningMean_congr _ fun i inner => earlier i (by omega)
  have atHere : Evidence.after (Evidence.cumulative own') visited.length =
      NNReal.mul (NNReal.mul (factorOf c.1.2) a) a' := by
    rw [Evidence.after_cumulative _ bound, running']
    exact congrArg (fun value => NNReal.mul value a') law.running
  have rowsRead := settledScalars_rows reading next outs c.2 ρ
  have extinctRead := settledScalars_extinct reading next outs c.2 ρ
  have rowsAt : (c.2.1 : Nat) = visited.length := law.rows_seen
  have zeroIff : a = NNReal.zero ↔ (c.2.2.2.2).isRight = true := law.extinct_iff.symm
  have totalIff := meanWeight_zero_iff (churchLanes count) next
  have priorFirst : Evidence.FirstExtinct (Evidence.cumulative h.2) visited.length
      (Evidence.extinctOf c.2.2.2.2) := law.first
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ((settledScalars reading (next, outs, c.2, ρ)).1 : Nat) = visited.length + 1
    rw [rowsRead]
    exact congrArg Nat.succ rowsAt
  · show ((settledScalars reading (next, outs, c.2, ρ)).2.2.2).isRight = true ↔ a' = NNReal.zero
    rw [extinctRead]
    cases prior : c.2.2.2.2 with
    | inl _ =>
        simp only [extinctAfter]
        by_cases zero : Inference.totalWeight (churchLanes count) next = NNReal.zero
        · simp only [zero, ite_true, Sum.isRight_inr, true_iff]
          exact totalIff.mpr zero
        · simp only [zero, ite_false, Sum.isRight_inl]
          exact ⟨fun no => absurd no Bool.false_ne_true, fun held => absurd (totalIff.mp held) zero⟩
    | inr _ =>
        simp only [Sum.isRight_inr, true_iff]
        exact nextZero (zeroIff.mpr (by rw [prior]; rfl))
  · show Evidence.runningMean own' (visited.length + 1) =
      NNReal.mul (factorOf (Genealogy.Lanes.accumulated.eval base reading.accumulated_pure (c, ρ)))
        a'
    have before' : Evidence.runningMean h.2 visited.length = NNReal.mul (factorOf c.1.2) a :=
      law.running
    rw [running', before']
    by_cases zero : a = NNReal.zero
    · rw [nextZero zero, NNReal.mul_zero, NNReal.mul_zero]
    · rw [accumulated_positive reading c ρ zero]
  · show Evidence.FirstExtinct (Evidence.cumulative own') (visited.length + 1)
      (Evidence.extinctOf (settledScalars reading (next, outs, c.2, ρ)).2.2.2)
    rw [extinctRead]
    cases prior : c.2.2.2.2 with
    | inl _ =>
        rw [prior] at priorFirst
        have nonzero : a ≠ NNReal.zero := fun zero => by
          have held := zeroIff.mp zero
          rw [prior] at held
          exact Bool.false_ne_true held
        simp only [extinctAfter]
        by_cases zero : Inference.totalWeight (churchLanes count) next = NNReal.zero
        · rw [ite_eq_left_of_eq_true _ _ (eq_true zero)]
          refine ⟨?_, ?_, ?_⟩
          · rw [rowsAt]
            exact Nat.lt_succ_self _
          · rw [rowsAt, atHere]
            have vanishes : a' = NNReal.zero := totalIff.mpr zero
            rw [vanishes, NNReal.mul_zero]
          · intro j below
            rw [rowsAt] at below
            rw [cumulativeEarlier j below]
            exact priorFirst j below
        · rw [ite_eq_right_of_eq_false _ _ (eq_false zero)]
          intro j below
          by_cases at' : j = visited.length
          · subst at'
            rw [atHere]
            intro vanishes
            rcases NNReal.mul_eq_zero_iff.mp vanishes with left | right
            · rcases NNReal.mul_eq_zero_iff.mp left with first | second
              · exact factorOf_ne_zero _ first
              · exact nonzero second
            · exact zero (totalIff.mp right)
          · have inner : j < visited.length := by omega
            rw [cumulativeEarlier j inner]
            exact priorFirst j inner
    | inr t =>
        rw [prior] at priorFirst
        obtain ⟨inside, vanishes, earlierPositive⟩ := priorFirst
        refine ⟨by omega, ?_, ?_⟩
        · rw [cumulativeEarlier t inside]
          exact vanishes
        · intro j below
          rw [cumulativeEarlier j (by omega)]
          exact earlierPositive j below

omit reading markType recordingReading in
/-- A population at weight one has mean one. -/
theorem meanWeight_ones {α ι : Type} (lanes' : Inference.Lanes ι) {draws : ι → α × NNReal}
    (one : ∀ lane, (draws lane).2 = NNReal.one) :
    Inference.meanWeight lanes' draws = NNReal.one := by
  have weights : (lanes'.list.map fun lane => (draws lane).2) = lanes'.list.map fun _ =>
    NNReal.one := List.map_congr_left fun lane _ => one lane
  refine ENNReal.finite_injective ?_
  have sum :=
    NNReal.additiveLaws.listSum_map_hom ENNReal.additiveLaws ENNReal.finite rfl (fun _ _ => rfl)
      lanes'.list fun _ => NNReal.one
  show ENNReal.finite (NNReal.mul lanes'.share
      (NNReal.additiveLaws.listSum (lanes'.list.map fun lane => (draws lane).2))) = _
  rw [weights]
  refine (ENNReal.finite_mul_finite _ _).symm.trans ?_
  rw [sum]
  exact lanes'.average_const _

omit markType in
/-- **A stored run's start keeps the run's law.** -/
theorem runLaw_start (ρ : Env base context) :
    RunLaw 0
      ((lanes.storedInitial recording).eval base
        (storedInitial_pure (reading := reading) recordingReading) ρ) := by
  have ones : Inference.meanWeight (churchLanes count) (fun _ : Shape.Index [count] =>
        (lanes.start.eval base reading.startP ρ,
          LiteralForm.denote base (place := .top) (.real .nonneg) (⟨1, rfl⟩ : RatIn .nonneg))) =
      NNReal.one := meanWeight_ones _ fun _ => NNReal.ofRat_one
  have nonzero : NNReal.one ≠ NNReal.zero := factorOf_zero ▸ factorOf_ne_zero _
  simp only [Genealogy.Lanes.storedInitial, Genealogy.Lanes.initial, phrase_eval, Phrase.weaken,
    Phrase.eval_rename, JDen.comap, Renaming.eval_weaken]
  refine ⟨rfl,
    ⟨fun no => absurd no Bool.false_ne_true, fun zero => absurd (ones.symm.trans zero) nonzero⟩, ?_,
    ?_⟩
  · show NNReal.one =
      NNReal.mul
        (factorOf (LiteralForm.denote base (place := .top) (.real .all) (⟨0, rfl⟩ : RatIn .all)))
        (Inference.meanWeight (churchLanes count) _)
    rw [ones, factorOf_zero, NNReal.mul_one]
  · exact fun _ below => absurd below (Nat.not_lt_zero _)

theorem stored_invariant
    (Inv : Nat → (Genealogy.StoredState count capacity stat report mark).denote base → Prop)
    (started : ∀ ρ,
      Inv 0
        ((lanes.storedInitial recording).eval base
          (storedInitial_pure (reading := reading) recordingReading) ρ))
    (kept : ∀ ρ visited r remaining,
      Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ) =
          visited ++ r :: remaining →
        ∀ (c : (Genealogy.CoreState count stat report).denote base)
          (h : Ty.denote
            (Ty.product
              (Ty.product (History.Ancestors count capacity) (History.Labels count capacity mark))
              (Evidence.Means capacity))
            base),
          Inv visited.length (c, h) →
            ∀ (parents : Shape.Index [count] → Shape.Index [count])
              (table : Shape.Index [count] → choice.denote base),
              Inv (visited.length + 1)
                (storedPoint (reading := reading) (markType := markType) recordingReading
                  (parents, gathered c.1.1 parents, table) r c h ρ))
    (storedI : FirstOrderInterpretation environment
      (Genealogy.Lanes.storedType count capacity statType reportType markType)
      (lanes.stored recording rows))
    (ρ : Env base context) :
    Settles (storedI.kernel ρ)
      (Inv (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length) := by
  have startP := storedInitial_pure (reading := reading) recordingReading
  have start : FirstOrderInterpretation environment
      (Genealogy.Lanes.storedType count capacity statType reportType markType)
      (.ret (lanes.storedInitial recording)) := FirstOrderInterpretation.ret startP
  have step := reading.storedStep_meaning markType recordingReading
  intro β target first second agree
  have folded :=
    FirstOrderInterpretation.kernel_foldM storedI start step rowsP (Safe.of_pure rowsP _) ρ
  refine (congrArg (fun law => Measure.bind law first) folded).trans
    (Eq.trans ?_ (congrArg (fun law => Measure.bind law second) folded).symm)
  refine (map_foldList_guarded (read := fun _ s => s)
      (measurable := fun _ => MeasurableMap.identity _) (step := step.stepKernelAt ρ)
      (move := step.stepKernelAt ρ) (Good := fun visited _ s => Inv visited.length s) _
      (Measure.map_id _).symm ?_ (fun _ _ _ _ _ _ => Measure.map_id _) ?_).2
    first second agree
  · rw [FirstOrderInterpretation.kernel_ret_eval startP]
    exact settles_dirac (started ρ)
  · intro visited y remaining s path law
    show Settles _ (Inv (visited ++ [y]).length)
    rw [List.length_append, List.length_singleton, FirstOrderInterpretation.stepKernelAt,
      Kernel.precomp_apply]
    exact stored_settles_points (reading := reading) (markType := markType) recordingReading y s.1
      s.2 ρ _ fun parents table => kept ρ visited y remaining path s.1 s.2 law parents table

/-- **Every state of a stored run keeps the run's law.** -/
theorem stored_runLaw (laws : History.Laws recording.access source rows rowsP)
    (storedI : FirstOrderInterpretation environment
      (Genealogy.Lanes.storedType count capacity statType reportType markType)
      (lanes.stored recording rows))
    (ρ : Env base context) :
    Settles (storedI.kernel ρ)
      (RunLaw (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length) :=
  stored_invariant (reading := reading) (markType := markType) recordingReading RunLaw
    (runLaw_start (reading := reading) recordingReading)
    (fun ρ visited r remaining position c h law parents table =>
      runLaw_step (reading := reading) (markType := markType) recordingReading laws ρ visited r
        remaining position c h law parents table)
    storedI ρ

omit reading markType recordingReading in
/-- Measures settled on a predicate integrate functions agreeing there alike. -/
theorem lintegral_settles {α : Type} {space : Space α} {measure : Measure space} {holds : α → Prop}
    (settled : Settles measure holds) {first second : α → NNReal}
    (firstM : MeasurableMap space nonnegativeBorel first)
    (secondM : MeasurableMap space nonnegativeBorel second)
    (agree : ∀ value, holds value → first value = second value) :
    lintegral measure (fun value => ENNReal.finite (first value)) =
      lintegral measure (fun value => ENNReal.finite (second value)) := by
  have bound :=
    settled (Kernel.deterministic first firstM) (Kernel.deterministic second secondM)
      fun value here => by
        rw [Kernel.deterministic_apply, Kernel.deterministic_apply, agree value here]
  rw [Measure.bind_deterministic, Measure.bind_deterministic] at bound
  have identity : ENNRealMeasurable nonnegativeBorel ENNReal.finite :=
    Inference.finite_weight_measurable (MeasurableMap.identity _)
  have firstIntegral := lintegral_map measure first firstM identity
  have secondIntegral := lintegral_map measure second secondM identity
  exact firstIntegral.symm.trans
    ((congrArg (fun law => lintegral law ENNReal.finite) bound).trans secondIntegral)

omit reading markType recordingReading in
/-- Each entry of a means table is measurable in the table. -/
theorem after_measurable (j : Nat) :
    MeasurableMap (FirstOrder.tensor [capacity] (.real .nonneg)).space
      (FirstOrder.real .nonneg).space
      (fun own : (Evidence.Means capacity).denote base => Evidence.after own j) := by
  by_cases inside : j < capacity
  · have same : (fun own : (Evidence.Means capacity).denote base => Evidence.after own j) =
        fun own => own (⟨j, inside⟩, ()) := funext fun _ => dite_eq_left_of_eq_true (eq_true inside)
    rw [same]
    exact Space.coordinate_measurable
      (fun _ : Shape.Index [capacity] => ((FirstOrder.real .nonneg)).space) (⟨j, inside⟩, ())
  · have same : (fun own : (Evidence.Means capacity).denote base => Evidence.after own j) =
        fun _ => NNReal.zero := funext fun _ => dite_eq_right_of_eq_false (eq_false inside)
    rw [same]
    exact MeasurableMap.constant _ _ _

omit reading markType recordingReading in
/-- The running product is measurable in the table. -/
theorem runningMean_measurable :
    ∀ k,
      MeasurableMap (FirstOrder.tensor [capacity] (.real .nonneg)).space
        (FirstOrder.real .nonneg).space
        (fun own : (Evidence.Means capacity).denote base => Evidence.runningMean own k)
  | 0 => MeasurableMap.constant _ _ _
  | k + 1 => weightMul_measurable (runningMean_measurable k) (after_measurable k)

include sim laws in
/-- **T3(a), at the stored run's own means.** The running product of a run's own means
after its rows has the mass of the lifted source as its expectation. -/
@[trust_claim] theorem Simulation.stored_final
    (samplerI : FirstOrderInterpretation
      (FirstOrderContext.cons (.product carriedStatType pathType)
        (FirstOrderContext.cons rowType environment))
      (.product (.product carriedStatType pathType) (.real .nonneg)) (terms.laneSampler source))
    (laneI : FirstOrderInterpretation
      (FirstOrderContext.cons rowType
        (FirstOrderContext.cons (.product carriedStatType pathType) environment))
      (.product carriedStatType pathType) (terms.lane source))
    (liftedI : FirstOrderInterpretation environment (.product carriedStatType pathType)
      (terms.lifted source rows))
    (storedI : FirstOrderInterpretation environment
      (Genealogy.Lanes.storedType count capacity statType reportType markType)
      (lanes.stored recording rows))
    (deliveredI : FirstOrderInterpretation environment
      (populationType count (.product carriedStatType pathType))
      (Code.foldM (.ret (carriedStart source terms count))
        (Prefixes.prefixPopulationStep (terms.laneSampler source)) rows))
    (ρ : Env base context) :
    lintegral (storedI.kernel ρ) (fun s =>
        ENNReal.finite (Evidence.before (Evidence.cumulative s.2.2)
          (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length)) =
      liftedI.kernel ρ Set.univ := by
  have within := laws.capacity_law ρ
  have reads : (fun s : (Genealogy.StoredState count capacity stat report mark).denote base =>
        ENNReal.finite (Evidence.before (Evidence.cumulative s.2.2)
          (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length)) =
      fun s =>
        ENNReal.finite (Evidence.runningMean s.2.2
          (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length) :=
    funext fun s => congrArg _ (Evidence.before_cumulative s.2.2 within)
  have ownM : MeasurableMap
      (Genealogy.Lanes.storedType count capacity statType reportType markType).space
      nonnegativeBorel (fun s =>
        Evidence.runningMean s.2.2
          (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length) :=
    (MeasurableMap.comp (runningMean_measurable _)
      (MeasurableMap.comp (Space.second_measurable _ _) (Space.second_measurable _ _)))
  have carriedM : MeasurableMap
      (Genealogy.Lanes.storedType count capacity statType reportType markType).space
      (populationType count (.product carriedStatType pathType)).space
      (sim.carriedOf laws
        (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length ρ) :=
    sim.carriedOf_measurable laws _ ρ
  have carriedProbability : MeasurableMap
      (Genealogy.Lanes.storedType count capacity statType reportType markType).space
      (Inference.populationSpace (Shape.Index [count])
        (FirstOrder.product carriedStatType pathType).space)
      (sim.carriedOf laws
        (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length ρ) := by
    rw [← populationType_space]
    exact carriedM
  have meanM : MeasurableMap
      (Genealogy.Lanes.storedType count capacity statType reportType markType).space
      nonnegativeBorel (fun s =>
        Inference.meanWeight (churchLanes count)
          (sim.carriedOf laws
            (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length ρ s)) :=
    MeasurableMap.comp
      (Inference.meanWeight_measurable (churchLanes count)
        (FirstOrder.product carriedStatType pathType).space)
      carriedProbability
  have settled : Settles (storedI.kernel ρ)
      (RunLaw (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length) :=
    stored_runLaw (reading := reading) (markType := markType) recordingReading laws storedI ρ
  have swapped := lintegral_settles settled ownM meanM fun s law =>
    law.running.trans (sim.carriedOf_mean laws _ ρ s).symm
  rw [reads, swapped]
  have mapped := lintegral_map (storedI.kernel ρ)
    (sim.carriedOf laws
      (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length ρ)
    carriedProbability
    (integrand := fun draws => ENNReal.finite (Inference.meanWeight (churchLanes count) draws))
    (Inference.finite_weight_measurable (Inference.meanWeight_measurable (churchLanes count)
      (FirstOrder.product carriedStatType pathType).space))
  refine mapped.symm.trans ?_
  have carried : (storedI.kernel ρ).map
        (sim.carriedOf laws
          (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length ρ)
        carriedProbability = deliveredI.kernel ρ := by
    exact sim.stored_carried laws recordingReading samplerI storedI deliveredI ρ
  rw [carried]
  exact Inference.empirical_mass_unbiased (carried_law witness samplerI laneI liftedI deliveredI ρ)

omit reading markType recordingReading in
/-- The estimate an answer reads as: `exp logZ`, or zero once extinct. -/
def answerValue :
    Val (.product (.real .all) (Genealogy.Scalars report) :: context) (.real .nonneg) :=
  ch% answer ⊢ match answer.2.2.2.2 with
    | inl _live => toNNReal (exp answer.1 : .real .positive)
    | inr _extinct => 0

omit reading markType recordingReading in
include reportType in
/-- An answer's estimate is pure. -/
theorem answerValue_pure : Pure (answerValue (report := report) (context := context)) := by
  simp only [answerValue, Core.Pure, Phrase.admitted, Ty.total, reportType.total, Bool.and_self]

omit reading markType recordingReading in
/-- A live answer reads as the factor of its log. -/
theorem answerValue_live (log : ((Ty.real .all)).denote base) (rows' : (Ty.nat).denote base)
    (sofar : report.denote base) (firstSoFar : Genealogy.First.denote base) (ρ : Env base context)
    (pure : Pure (answerValue (report := report) (context := context))) :
    answerValue.eval base pure ((log, rows', sofar, firstSoFar, .inl ()), ρ) = factorOf log := by
  refine NNReal.ext ?_
  rw [factorOf, NNReal.toReal_ofReal (Analysis.exp_positive _).1]
  simp only [answerValue, phrase_eval, Var.get]
  rfl

omit reading markType recordingReading in
/-- An extinct answer reads as zero. -/
theorem answerValue_extinct (log : ((Ty.real .all)).denote base) (rows' : (Ty.nat).denote base)
    (sofar : report.denote base) (firstSoFar : Genealogy.First.denote base)
    (t : (Ty.nat).denote base) (ρ : Env base context)
    (pure : Pure (answerValue (report := report) (context := context))) :
    answerValue.eval base pure ((log, rows', sofar, firstSoFar, .inr t), ρ) = NNReal.zero := by
  simp only [answerValue, phrase_eval, Var.get]
  exact NNReal.ofRat_zero

omit markType recordingReading in
/-- The summary is pure. -/
theorem summary_pure :
    Pure (Genealogy.Lanes.summary (count := count) (stat := stat) (report := report)
      (context := context)) := by
  have log := reading.accumulated_pure
  unfold Core.Pure at log ⊢
  simp only [Genealogy.Lanes.summary, Phrase.admitted, log, Ty.total, statType.total,
    reportType.total, Bool.and_self]

omit markType recordingReading in
/-- The summary pairs the log with the scalars. -/
theorem summary_eval (c : (Genealogy.CoreState count stat report).denote base)
    (ρ : Env base context) :
    Genealogy.Lanes.summary.eval base (summary_pure (reading := reading)) (c, ρ) =
      (Genealogy.Lanes.accumulated.eval base reading.accumulated_pure (c, ρ), c.2) := by
  simp only [Genealogy.Lanes.summary, phrase_eval, Var.get]

omit markType recordingReading in
/-- At a state of a run, an answer's estimate is the carried mean. -/
theorem answer_carried (k : Nat) (c : (Genealogy.CoreState count stat report).denote base)
    (h : Ty.denote
      (Ty.product
        (Ty.product (History.Ancestors count capacity) (History.Labels count capacity mark))
        (Evidence.Means capacity))
      base)
    (law : RunLaw k (c, h)) (ρ : Env base context)
    (pure : Pure (answerValue (report := report) (context := context))) :
    answerValue.eval base pure
        (Genealogy.Lanes.summary.eval base (summary_pure (reading := reading)) (c, ρ), ρ) =
      NNReal.mul (factorOf c.1.2) (Inference.meanWeight (churchLanes count) c.1.1) := by
  have iff' : (c.2.2.2.2).isRight = true ↔
      Inference.meanWeight (churchLanes count) c.1.1 = NNReal.zero := law.extinct_iff
  rw [summary_eval (reading := reading)]
  obtain ⟨scaled', rows', sofar, firstSoFar, extinct⟩ := c
  cases extinct with
  | inl point =>
      cases point
      rw [answerValue_live]
      refine accumulated_positive reading _ ρ fun zero => ?_
      exact Bool.false_ne_true (iff'.mpr zero)
  | inr t => rw [answerValue_extinct, iff'.mp rfl, NNReal.mul_zero]

include sim laws in
/-- **T3(a): the answer's estimate is unbiased.** A core run's answer, read as `exp logZ`
or zero once extinct, has the lifted source's mass as its expectation. -/
@[trust_claim] theorem Simulation.answer_unbiased
    (samplerI : FirstOrderInterpretation
      (FirstOrderContext.cons (.product carriedStatType pathType)
        (FirstOrderContext.cons rowType environment))
      (.product (.product carriedStatType pathType) (.real .nonneg)) (terms.laneSampler source))
    (laneI : FirstOrderInterpretation
      (FirstOrderContext.cons rowType
        (FirstOrderContext.cons (.product carriedStatType pathType) environment))
      (.product carriedStatType pathType) (terms.lane source))
    (liftedI : FirstOrderInterpretation environment (.product carriedStatType pathType)
      (terms.lifted source rows))
    (storedI : FirstOrderInterpretation environment
      (Genealogy.Lanes.storedType count capacity statType reportType markType)
      (lanes.stored recording rows))
    (coreI : FirstOrderInterpretation environment
      (Genealogy.Lanes.coreType count statType reportType) (lanes.core rows))
    (deliveredI : FirstOrderInterpretation environment
      (populationType count (.product carriedStatType pathType))
      (Code.foldM (.ret (carriedStart source terms count))
        (Prefixes.prefixPopulationStep (terms.laneSampler source)) rows))
    (ρ : Env base context) (pure : Pure (answerValue (report := report) (context := context))) :
    lintegral (coreI.kernel ρ) (fun c =>
        ENNReal.finite (answerValue.eval base pure
          (Genealogy.Lanes.summary.eval base (summary_pure (reading := reading)) (c, ρ), ρ))) =
      liftedI.kernel ρ Set.univ := by
  have answerType : FirstOrder (Ty.product (.real .all) (Genealogy.Scalars report)) :=
    .product (.real .all) (Genealogy.Lanes.scalarsType reportType)
  have answerM : MeasurableMap (Genealogy.Lanes.coreType count statType reportType).space
      nonnegativeBorel (fun c =>
        answerValue.eval base pure
          (Genealogy.Lanes.summary.eval base (summary_pure (reading := reading)) (c, ρ), ρ)) :=
    (MeasurableMap.comp
      (valueMeasurable (FirstOrderContext.cons answerType environment) (.real .nonneg) answerValue
        pure)
      (Space.pair_measurable
        (MeasurableMap.comp
          (valueMeasurable
            (FirstOrderContext.cons (Genealogy.Lanes.coreType count statType reportType)
              environment)
            answerType Genealogy.Lanes.summary (summary_pure (reading := reading)))
          (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ ρ)))
        (MeasurableMap.constant _ _ ρ)))
  have forgets := reading.stored_forgets markType recordingReading rowsP storedI coreI ρ
  have mapped := lintegral_map (storedI.kernel ρ) Prod.fst (Space.first_measurable _ _)
    (Inference.finite_weight_measurable answerM)
  have ownM : MeasurableMap
      (Genealogy.Lanes.storedType count capacity statType reportType markType).space
      nonnegativeBorel (fun s =>
        Evidence.runningMean s.2.2
          (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length) :=
    (MeasurableMap.comp (runningMean_measurable _)
      (MeasurableMap.comp (Space.second_measurable _ _) (Space.second_measurable _ _)))
  have settled : Settles (storedI.kernel ρ)
      (RunLaw (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length) :=
    stored_runLaw (reading := reading) (markType := markType) recordingReading laws storedI ρ
  have swapped :=
    lintegral_settles settled (MeasurableMap.comp answerM (Space.first_measurable _ _)) ownM
      fun s law => (answer_carried (reading := reading) _ s.1 s.2 law ρ pure).trans law.running.symm
  have within := laws.capacity_law ρ
  have reads : (fun s : (Genealogy.StoredState count capacity stat report mark).denote base =>
        ENNReal.finite (Evidence.before (Evidence.cumulative s.2.2)
          (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length)) =
      fun s =>
        ENNReal.finite (Evidence.runningMean s.2.2
          (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length) :=
    funext fun s => congrArg _ (Evidence.before_cumulative s.2.2 within)
  have final := sim.stored_final laws recordingReading samplerI laneI liftedI storedI deliveredI ρ
  rw [reads] at final
  rw [← forgets]
  exact mapped.trans (swapped.trans final)

include sim laws in
@[trust_claim] theorem Simulation.answer_restricted
    (samplerI : FirstOrderInterpretation
      (FirstOrderContext.cons (.product carriedStatType pathType)
        (FirstOrderContext.cons rowType environment))
      (.product (.product carriedStatType pathType) (.real .nonneg)) (terms.laneSampler source))
    (laneI : FirstOrderInterpretation
      (FirstOrderContext.cons rowType
        (FirstOrderContext.cons (.product carriedStatType pathType) environment))
      (.product carriedStatType pathType) (terms.lane source))
    (liftedI : FirstOrderInterpretation environment (.product carriedStatType pathType)
      (terms.lifted source rows))
    (storedI : FirstOrderInterpretation environment
      (Genealogy.Lanes.storedType count capacity statType reportType markType)
      (lanes.stored recording rows))
    (coreI : FirstOrderInterpretation environment
      (Genealogy.Lanes.coreType count statType reportType) (lanes.core rows))
    (deliveredI : FirstOrderInterpretation environment
      (populationType count (.product carriedStatType pathType))
      (Code.foldM (.ret (carriedStart source terms count))
        (Prefixes.prefixPopulationStep (terms.laneSampler source)) rows))
    (guardedI : FirstOrderInterpretation
      (FirstOrderContext.cons rowType (FirstOrderContext.cons pathType environment)) pathType
      (terms.guarded source))
    (imageI : FirstOrderInterpretation
      (FirstOrderContext.cons rowType (FirstOrderContext.cons pathType environment))
      (.product carriedStatType pathType) (terms.guardedImage source))
    (restrictedI : FirstOrderInterpretation environment pathType (terms.restricted source rows))
    (ρ : Env base context) (pure : Pure (answerValue (report := report) (context := context))) :
    lintegral (coreI.kernel ρ) (fun c =>
        ENNReal.finite (answerValue.eval base pure
          (Genealogy.Lanes.summary.eval base (summary_pure (reading := reading)) (c, ρ), ρ))) =
      restrictedI.kernel ρ Set.univ := by
  rw [sim.answer_unbiased laws recordingReading samplerI laneI liftedI storedI coreI deliveredI ρ
      pure,
    witness.fold_law guardedI laneI imageI restrictedI liftedI ρ]
  exact (Measure.map_apply _ _ _ (Space.univ _)).trans (congrArg _ (Set.preimage_univ _))

end Simulation

section ReadAnswer

variable {context context' : Ctx} {row row' stat choice report : Ty} {count : Nat} [NeZero count]
  {lanes : Genealogy.Lanes count context row stat choice report}
  {lanes' : Genealogy.Lanes count context' row' stat choice report}
  {environment : FirstOrderContext context} {environment' : FirstOrderContext context'}
  {rowType : FirstOrder row} {rowType' : FirstOrder row'} {statType : FirstOrder stat}
  {choiceType : FirstOrder choice} {reportType : FirstOrder report}
  {reading : lanes.Reading environment rowType statType choiceType reportType}
  {reading' : lanes'.Reading environment' rowType' statType choiceType reportType}
  {ρ : Env base context} {ρ' : Env base context'} {read : row'.denote base → row.denote base}
  (same : Reindexed reading reading' ρ ρ' read)

omit same in
theorem answer_reindex (c : (Genealogy.CoreState count stat report).denote base)
    (pure : Pure (answerValue (report := report) (context := context)))
    (pure' : Pure (answerValue (report := report) (context := context'))) :
    answerValue.eval base pure'
        (Genealogy.Lanes.summary.eval base (summary_pure (reading := reading')) (c, ρ'), ρ') =
      answerValue.eval base pure
        (Genealogy.Lanes.summary.eval base (summary_pure (reading := reading)) (c, ρ), ρ) := by
  rw [summary_eval (reading := reading'), summary_eval (reading := reading),
    accumulated_reindex (reading := reading) (reading' := reading') (ρ := ρ) (ρ' := ρ') c]
  simp only [answerValue, phrase_eval, Var.get]

include same in
theorem answer_read {items : Val context (.list row)} {items' : Val context' (.list row')}
    (itemsP : Pure items) (itemsP' : Pure items')
    (coreI : FirstOrderInterpretation environment
      (Genealogy.Lanes.coreType count statType reportType) (lanes.core items))
    (coreI' : FirstOrderInterpretation environment'
      (Genealogy.Lanes.coreType count statType reportType) (lanes'.core items'))
    (values : Surface.Derived.ListLaw.denoteDecode base _ (items.eval base itemsP ρ) =
      (Surface.Derived.ListLaw.denoteDecode base _ (items'.eval base itemsP' ρ')).map read)
    (pure : Pure (answerValue (report := report) (context := context)))
    (pure' : Pure (answerValue (report := report) (context := context'))) :
    lintegral (coreI.kernel ρ) (fun c =>
        ENNReal.finite (answerValue.eval base pure
          (Genealogy.Lanes.summary.eval base (summary_pure (reading := reading)) (c, ρ), ρ))) =
      lintegral (coreI'.kernel ρ') (fun c =>
        ENNReal.finite (answerValue.eval base pure'
          (Genealogy.Lanes.summary.eval base (summary_pure (reading := reading')) (c, ρ'),
            ρ'))) := by
  rw [core_reindex same itemsP itemsP' coreI coreI' values]
  exact lintegral_congr _ fun c =>
    congrArg ENNReal.finite
      (answer_reindex (reading := reading) (reading' := reading') (ρ := ρ) (ρ' := ρ') c pure
        pure').symm

end ReadAnswer

end RePPL.Inference.SMC.Statistic.Producer

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
