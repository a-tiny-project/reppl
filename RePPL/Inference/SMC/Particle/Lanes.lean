module

public import RePPL.Ch.Carrier.Kernel.Rows
public import RePPL.Inference.SMC.Forms.Population
public import RePPL.Inference.SMC.Population.Marked
public import RePPL.Inference.Exact.Weighting
public import Probability.Inference.Population.Conditional
public import Probability.Measure.Kernel.Product.Transport
public import Probability.Inference.ParticleMCMC.Gibbs

@[expose] public section

/-! # Church populations on `Fin` lanes

A Church population is a tensor over `Shape.Index [n]`, and Probability's
population theory reads lanes on `Fin n`. The two tables carry the same draws,
so a population, a step between populations, a marked population and a
conditional program read on `Fin` lanes by relabeling (`tableFin`,
`finPopulation`, `finStep`, `markedFin`, `finConditional`).

A conditional law of laws (`Probability.QuasiBorel.SFinite.ConditionalLaw`)
along the Church marking reads, at a first-order value type, as Probability's
conditional law of measures on `Fin` lanes (`conditionalLaw_read`): the
marking of a population reads as `markedLane` (`mark_read`), and a law held at
a value reads as a measure held at the value's reading. -/

set_option autoImplicit false

namespace RePPL.Inference.SMC.Particle.Lanes

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference Probability.Analysis
open Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open RePPL.Inference.Exact.Requests RePPL.Inference.SMC.Forms.Population RePPL.Inference.Exact.Weighting
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Lanes Ch.Carrier.Base Ch.Syntax Ch.Carrier.Kernel Ch.Meaning.Space Ch.Carrier.Space

/-! ### Church lanes as `Fin` lanes -/

section Transport

variable {β : Type} {target : Space β}

/-- A tensor over `[n]` read as a function of `Fin n`: `reindex` along the
lane bijection. -/
abbrev tableFin {n : Nat} : (Shape.Index [n] → β) → Fin n → β := reindex (laneIndex n).inverse

theorem tableFin_measurable (n : Nat) :
    MeasurableMap (Space.pi fun _ : Shape.Index [n] => target) (Space.pi fun _ : Fin n => target)
      (tableFin (β := β) (n := n)) :=
  reindex_pi_measurable target (laneIndex n).inverse

variable {carrier : Type} {source : Space carrier} {grade : Grade}

/-- Products of equal measures are equal, whatever their certificates. -/
theorem prod_congr_measures {γ : Type} {between : Space γ} {left left' : Measure target}
    {right right' : Measure between} (finite : Measure.SFinite right)
    (finite' : Measure.SFinite right') (leftEqual : left = left') (rightEqual : right = right') :
    Measure.prod left right finite = Measure.prod left' right' finite' := by
  subst leftEqual
  subst rightEqual
  exact Measure.prod_certificate_irrelevant _ _ _ _

/-- A finite product of graded kernels, pushed forward coordinatewise, is
Probability's finite product of the pushed factors. -/
theorem finProduct_map_apply {γ : Type} {between : Space γ} :
    (n : Nat) →
      (family : Fin n → GradedKernel source between grade) →
      (factors : Fin n → Kernel source target) →
      (finite : ∀ lane, Kernel.IsSFinite (factors lane)) →
      (function : γ → β) →
      (measurable : MeasurableMap between target function) →
      (input : carrier) →
      (∀ lane, ((family lane).kernel input).map function measurable = factors lane input) →
      ((GradedKernel.finProduct n family).kernel input).map
          (fun table lane => function (table lane))
          (Space.pi_measurable fun lane =>
            MeasurableMap.comp measurable
              (Space.coordinate_measurable (fun _ : Fin n => between) lane)) =
        Kernel.finProduct n factors finite input
  | 0, family, factors, finite, function, measurable, input, _ => by
      show (Measure.dirac _ _).map _ _ = Measure.dirac _ _
      rw [Measure.map_dirac]
      exact congrArg _ (funext fun lane => lane.elim0)
  | n + 1, family, factors, finite, function, measurable, input, equal => by
      rw [Kernel.finProduct_succ_apply]
      change (((GradedKernel.pair (family 0) (GradedKernel.finProduct n fun lane =>
          family lane.succ)).kernel input).map _ _).map _ _ = _
      rw [GradedKernel.pair_apply, Measure.map_comp]
      have split := Measure.prod_map ((family 0).kernel input)
        ((GradedKernel.finProduct n fun lane => family lane.succ).kernel input)
        ((GradedKernel.finProduct n fun lane => family lane.succ).sfinite.measure input) function
        (fun table lane => function (table lane)) measurable
        (Space.pi_measurable fun lane =>
          MeasurableMap.comp measurable
            (Space.coordinate_measurable (fun _ : Fin n => between) lane))
      have rest := finProduct_map_apply n (fun lane => family lane.succ)
        (fun lane => factors lane.succ) (fun lane => finite lane.succ) function measurable input
        (fun lane => equal lane.succ)
      have joined := split.trans (prod_congr_measures _
        ((Kernel.IsSFinite.finProduct n _ fun lane => finite lane.succ).measure input) (equal 0)
        rest)
      rw [← joined, Measure.map_comp]
      exact Measure.map_congr_function _ _ _
        (funext fun pair => funext fun lane => by cases lane using Fin.cases <;> rfl)

end Transport

/-! ### Church populations read on `Fin` lanes

A forward population program runs on Church lanes, and a conditional law reads
lanes on `Fin (extent + 1)`. The two tables carry the same draws, so a
population, and a step between populations, reads on `Fin` lanes by relabeling.
-/

section Populations

variable {β γ δ : Type} {target : Space β} {result : Space γ} {last : Space δ}

/-- A function of `Fin n` read as a tensor over `[n]`: `reindex` back along
the lane bijection. -/
abbrev churchTable {n : Nat} : (Fin n → β) → Shape.Index [n] → β := reindex (laneIndex n).forward

theorem churchTable_measurable (n : Nat) :
    MeasurableMap (Space.pi fun _ : Fin n => target) (Space.pi fun _ : Shape.Index [n] => target)
      (churchTable (β := β) (n := n)) :=
  reindex_pi_measurable target (laneIndex n).forward

/-- A measure of Church tables read on `Fin` lanes. -/
noncomputable def finPopulation {n : Nat}
    (population : Measure (Space.pi fun _ : Shape.Index [n] => target)) :
    Measure (Space.pi fun _ : Fin n => target) :=
  population.map tableFin (tableFin_measurable n)

/-- A kernel between Church tables read on `Fin` lanes: relabel the input, run
the kernel, and relabel its draw. -/
noncomputable def finStep {n : Nat}
    (step : Kernel (Space.pi fun _ : Shape.Index [n] => target)
      (Space.pi fun _ : Shape.Index [n] => result)) :
    Kernel (Space.pi fun _ : Fin n => target) (Space.pi fun _ : Fin n => result) :=
  (step.precomp churchTable (churchTable_measurable n)).map tableFin (tableFin_measurable n)

theorem finStep_apply {n : Nat}
    (step : Kernel (Space.pi fun _ : Shape.Index [n] => target)
      (Space.pi fun _ : Shape.Index [n] => result))
    (table : Fin n → β) : finStep step table = finPopulation (step (churchTable table)) :=
  rfl

/-- Running a step, then relabeling, is relabeling, then running the step on
`Fin` lanes. -/
theorem finPopulation_bind {n : Nat}
    (population : Measure (Space.pi fun _ : Shape.Index [n] => target))
    (step : Kernel (Space.pi fun _ : Shape.Index [n] => target)
      (Space.pi fun _ : Shape.Index [n] => result)) :
    finPopulation (population.bind step) = (finPopulation population).bind (finStep step) := by
  refine (Measure.eq_iff_lintegral _ _).mpr fun function measurable => ?_
  unfold finPopulation
  rw [lintegral_map _ _ _ measurable,
    Measure.lintegral_bind _ _ (ENNRealMeasurable.comp measurable (tableFin_measurable n)),
    Measure.lintegral_bind _ _ measurable,
    lintegral_map _ _ _ (Kernel.lintegral_measurable _ measurable)]
  refine congrArg (lintegral population) (funext fun table => ?_)
  have relabeled : churchTable (tableFin table) = table :=
    reindex_forward_inverse (laneIndex n) table
  rw [finStep_apply, relabeled, finPopulation, lintegral_map _ _ _ measurable]

/-- Composed steps read on `Fin` lanes compose. -/
theorem finStep_comp {n : Nat}
    (first : Kernel (Space.pi fun _ : Shape.Index [n] => target)
      (Space.pi fun _ : Shape.Index [n] => result))
    (second : Kernel (Space.pi fun _ : Shape.Index [n] => result)
      (Space.pi fun _ : Shape.Index [n] => last)) :
    finStep (first.comp second) = (finStep first).comp (finStep second) :=
  Kernel.ext fun table => finPopulation_bind (first (churchTable table)) second

end Populations

/-! ### Marked populations -/

section Names

variable (extent : Nat)

/-- The Church type of a population with one lane marked. -/
abbrev markedTy (ty : Ty) : Ty := .product (populationTy (extent + 1) ty) (.index [extent + 1])

/-- A marked population of a first-order type is first-order. -/
abbrev markedType {ty : Ty} (result : FirstOrder ty) : FirstOrder (markedTy extent ty) :=
  .product (populationType (extent + 1) result) (.index [extent + 1])

variable {β : Type}

/-- Every map between discrete spaces is measurable. -/
theorem discrete_measurable {γ δ : Type} (function : γ → δ) :
    MeasurableMap (Space.discrete γ) (Space.discrete δ) function :=
  fun _ => Space.discrete_measurable _

/-- A marked Church population read on `Fin` lanes. -/
def markedFin (marked : (Shape.Index [extent + 1] → β) × Shape.Index [extent + 1]) :
    (Fin (extent + 1) → β) × Fin (extent + 1) :=
  (tableFin marked.1, marked.2.1)

/-- A marked population on `Fin` lanes read as a Church population. -/
def markedChurch (marked : (Fin (extent + 1) → β) × Fin (extent + 1)) :
    (Shape.Index [extent + 1] → β) × Shape.Index [extent + 1] :=
  (fun lane => marked.1 lane.1, (marked.2, ()))

theorem markedFin_measurable (space : Space β) :
    MeasurableMap
      (Space.product (Space.pi fun _ : Shape.Index [extent + 1] => space)
        (Space.discrete (Shape.Index [extent + 1])))
      (Space.product (Space.pi fun _ : Fin (extent + 1) => space)
        (Space.discrete (Fin (extent + 1))))
      (markedFin extent) :=
  Space.pair_measurable
    (MeasurableMap.comp (tableFin_measurable (extent + 1)) (Space.first_measurable _ _))
    (MeasurableMap.comp (discrete_measurable fun lane : Shape.Index [extent + 1] => lane.1)
      (Space.second_measurable _ _))

end Names

/-! ### Conditional programs on `Fin` lanes -/

section Conditional

variable (extent : Nat) {context : Ctx} {environment : FirstOrderContext context} {current : Ty}
  {currentType : FirstOrder current}


/-- A conditional kernel of Church programs, read at one environment on `Fin`
lanes. -/
noncomputable def finConditional (environment : FirstOrderContext context) {ty : Ty}
    {result : FirstOrder ty}
    (kernel : Kernel (Space.product result.space environment.space)
      (markedType extent result).space)
    (input : Env base context) :
    Kernel result.space (markedSpace (Fin (extent + 1)) result.space) :=
  (sectionAt (environment := environment) kernel input).map (markedFin extent)
    (show MeasurableMap (markedType extent result).space
      (markedSpace (Fin (extent + 1)) result.space) (markedFin extent)
      from markedFin_measurable extent _)


/-- A conditional program read on `Fin` lanes is s-finite. -/
noncomputable def finConditionalFinite (environment : FirstOrderContext context) {ty : Ty}
    {result : FirstOrder ty}
    {kernel : Kernel (Space.product result.space environment.space)
      (markedType extent result).space}
    (finite : Kernel.IsSFinite kernel) (input : Env base context) :
    Kernel.IsSFinite (finConditional extent environment kernel input) :=
  (sectionAtFinite finite input).map _
    (show MeasurableMap (markedType extent result).space
      (markedSpace (Fin (extent + 1)) result.space) (markedFin extent)
      from markedFin_measurable extent _)

/-- A conditional probability program read on `Fin` lanes is Markov. -/
theorem finConditional_markov {program : Code (current :: context) .prob (markedTy extent current)}
    (meaning : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      (markedType extent currentType) program)
    (input : Env base context) (value : current.denote base) :
    Measure.IsProbability (finConditional extent environment (meaning).kernel input value) := by
  rw [finConditional, Kernel.map_apply, sectionAt_apply]
  exact (meaning.kernel_isProbability (value, input)).map _ (markedFin_measurable extent _)

end Conditional

/-! ### Conditional laws read on `Fin` lanes -/

section Reading

open Ch.Meaning.FirstOrder.Values (toAtomic_measurable ofAtomic_measurable)
open Ch.Meaning.Space.Comparison (toAtomic ofAtomic toAtomic_ofAtomic ofAtomic_toAtomic)

variable (extent : Nat) {current : Ty} (currentType : FirstOrder current)

/-- A marked Church population read on `Fin` lanes. -/
noncomputable def readMarked
    (marked : (Types.space (markedTy extent current)).Carrier) :
    (Fin (extent + 1) → current.denote base × NNReal) × Fin (extent + 1) :=
  markedFin extent (toAtomic (markedType extent currentType) marked)

theorem readMarked_measurable :
    MeasurableMap (Types.space (markedTy extent current)).toMeasurable
      (markedSpace (Fin (extent + 1)) currentType.space) (readMarked extent currentType) :=
  MeasurableMap.comp
    (show MeasurableMap (markedType extent currentType).space
      (markedSpace (Fin (extent + 1)) currentType.space) (markedFin extent)
      from markedFin_measurable extent _)
    (toAtomic_measurable (markedType extent currentType))

/-- A Church population read on `Fin` lanes. -/
noncomputable def readPopulation
    (population : (Types.space (populationTy (extent + 1) current)).Carrier) :
    Fin (extent + 1) → current.denote base × NNReal :=
  tableFin (toAtomic (populationType (extent + 1) currentType) population)

theorem readPopulation_measurable :
    MeasurableMap (Types.space (populationTy (extent + 1) current)).toMeasurable
      (populationSpace (Fin (extent + 1)) currentType.space) (readPopulation extent currentType) :=
  MeasurableMap.comp (tableFin_measurable (extent + 1))
    (toAtomic_measurable (populationType (extent + 1) currentType))

/-- A kernel from values to marked Church populations, read on `Fin` lanes. -/
noncomputable def markedKernel
    (conditional : Probability.QuasiBorel.Hom (Types.space current)
      (Probability.QuasiBorel.SFinite.object (Types.space (markedTy extent current)))) :
    Kernel currentType.space (markedSpace (Fin (extent + 1)) currentType.space) :=
  ((Probability.QuasiBorel.SFinite.toKernel conditional).map (readMarked extent currentType)
      (readMarked_measurable extent currentType)).precomp
    (ofAtomic currentType) (ofAtomic_measurable currentType)

theorem markedKernel_apply
    (conditional : Probability.QuasiBorel.Hom (Types.space current)
      (Probability.QuasiBorel.SFinite.object (Types.space (markedTy extent current))))
    (point : current.denote base) :
    markedKernel extent currentType conditional point =
      (conditional (ofAtomic currentType point)).val.map (readMarked extent currentType)
        (readMarked_measurable extent currentType) :=
  rfl

/-- The Church marking of a population reads as Probability's marking of the
population's reading. -/
theorem mark_read (population : (Types.space (populationTy (extent + 1) current)).Carrier) :
    (SMC.Population.Marked.mark (extent + 1) current population).val.map
        (readMarked extent currentType) (readMarked_measurable extent currentType) =
      markedLane (Lanes.fin (extent + 1)) currentType.space
        (readPopulation extent currentType population) := by
  apply (Measure.eq_iff_lintegral _ _).mpr
  intro function measurable
  rw [lintegral_map _ _ _ measurable, lintegral_markedLane _ _ measurable]
  unfold SMC.Population.Marked.mark
  rw [Probability.QuasiBorel.SFinite.lintegral_laneAverage]
  change ENNReal.mul (ENNReal.finite (Lanes.fin (extent + 1)).share)
      (ENNReal.additiveLaws.listSum ((List.finRange (extent + 1)).map fun lane =>
        lintegral (SMC.Population.Marked.markAt (extent + 1) current lane population).val
          fun marked => function (readMarked extent currentType marked))) =
    ENNReal.mul (ENNReal.finite (Lanes.fin (extent + 1)).share)
      (ENNReal.additiveLaws.listSum ((List.finRange (extent + 1)).map fun lane =>
        ENNReal.mul (drawWeight (readPopulation extent currentType population lane))
          (function (readPopulation extent currentType population, lane))))
  refine congrArg (ENNReal.mul _)
    (congrArg ENNReal.additiveLaws.listSum (List.map_congr_left fun lane _ => ?_))
  have weight : drawWeight (readPopulation extent currentType population lane) =
      ENNReal.finite (population (lane, ())).2 :=
    rfl
  have marked : readMarked extent currentType (population, (lane, ())) =
      (readPopulation extent currentType population, lane) :=
    rfl
  have atLane : (SMC.Population.Marked.markAt (extent + 1) current lane population).val =
      Measure.smul (ENNReal.finite (population (lane, ())).2)
        (Measure.dirac _ (population, (lane, ()))) :=
    Probability.QuasiBorel.SFinite.weightedPoint_val _ _
  rw [atLane, lintegral_smul_measure, lintegral_dirac _ _
    (ENNRealMeasurable.comp measurable (readMarked_measurable extent currentType)), weight, marked]

/-- A conditional law of laws along the Church marking reads, at a first-order
value type, as Probability's conditional law on `Fin` lanes. -/
theorem conditionalLaw_read
    {draws : Probability.QuasiBorel.SFinite.Law (Types.space (populationTy (extent + 1) current))}
    {target : Probability.QuasiBorel.SFinite.Law (Types.space current)}
    {conditional : Probability.QuasiBorel.Hom (Types.space current)
      (Probability.QuasiBorel.SFinite.object (Types.space (markedTy extent current)))}
    (law : Probability.QuasiBorel.SFinite.ConditionalLaw
      (SMC.Population.Marked.mark (extent + 1) current)
      (SMC.Population.Marked.reference (extent + 1) current) draws target conditional) :
    ConditionalLaw (Lanes.fin (extent + 1))
      (draws.val.map (readPopulation extent currentType)
        (readPopulation_measurable extent currentType))
      (target.val.map (toAtomic currentType) (toAtomic_measurable currentType))
      (markedKernel extent currentType conditional) := by
  constructor
  · apply (Measure.eq_iff_lintegral _ _).mpr
    intro function measurable
    have readMeasurable :=
      ENNRealMeasurable.comp measurable (readMarked_measurable extent currentType)
    have left : lintegral ((target.val.map (toAtomic currentType)
          (toAtomic_measurable currentType)).bind (markedKernel extent currentType conditional))
          function =
        lintegral (Probability.QuasiBorel.SFinite.bind target conditional).val
          fun marked => function (readMarked extent currentType marked) := by
      rw [Measure.lintegral_bind _ _ measurable,
        lintegral_map _ _ _ (Kernel.lintegral_measurable _ measurable),
        Probability.QuasiBorel.SFinite.bind_val, Measure.lintegral_bind _ _ readMeasurable]
      refine lintegral_congr _ fun value => ?_
      rw [markedKernel_apply, ofAtomic_toAtomic, lintegral_map _ _ _ measurable]
      rfl
    have right : lintegral (extended (Lanes.fin (extent + 1))
          (draws.val.map (readPopulation extent currentType)
            (readPopulation_measurable extent currentType))) function =
        lintegral (Probability.QuasiBorel.SFinite.bind draws
            (SMC.Population.Marked.mark (extent + 1) current)).val
          fun marked => function (readMarked extent currentType marked) := by
      unfold extended
      rw [Measure.lintegral_bind _ _ measurable,
        lintegral_map _ _ _ (Kernel.lintegral_measurable _ measurable),
        Probability.QuasiBorel.SFinite.bind_val, Measure.lintegral_bind _ _ readMeasurable]
      refine lintegral_congr _ fun population => ?_
      rw [← mark_read, lintegral_map _ _ _ measurable]
      rfl
    rw [left, right, law.disintegrates]
  · intro point
    let pairSpace := Probability.QuasiBorel.Space.product (Types.space current)
      (Types.space (markedTy extent current))
    let reading : pairSpace.Carrier →
        current.denote base × ((Fin (extent + 1) → current.denote base × NNReal) ×
          Fin (extent + 1)) :=
      fun pair => (toAtomic currentType pair.1, readMarked extent currentType pair.2)
    have readingMeasurable : MeasurableMap pairSpace.toMeasurable
        (Space.product currentType.space (markedSpace (Fin (extent + 1)) currentType.space))
        reading :=
      Space.pair_measurable
        (MeasurableMap.comp (toAtomic_measurable currentType)
          (Probability.QuasiBorel.Space.first _ _).toMeasurable)
        (MeasurableMap.comp (readMarked_measurable extent currentType)
          (Probability.QuasiBorel.Space.second _ _).toMeasurable)
    let held := conditional (ofAtomic currentType point)
    have concentrated := law.pinned (ofAtomic currentType point)
      (Probability.QuasiBorel.Hom.comp (Probability.QuasiBorel.SFinite.unit pairSpace)
        (Probability.QuasiBorel.Space.pair
          (SMC.Population.Marked.reference (extent + 1) current)
          (Probability.QuasiBorel.Hom.identity _)))
      (Probability.QuasiBorel.Hom.comp (Probability.QuasiBorel.SFinite.unit pairSpace)
        (Probability.QuasiBorel.Space.pair
          (Probability.QuasiBorel.Hom.constant _ _ (ofAtomic currentType point))
          (Probability.QuasiBorel.Hom.identity _)))
      fun marked here => by
        show Probability.QuasiBorel.SFinite.unit pairSpace
            (SMC.Population.Marked.reference (extent + 1) current marked, marked) =
          Probability.QuasiBorel.SFinite.unit pairSpace (ofAtomic currentType point, marked)
        rw [here]
    have sides := congrArg
      (fun law : Probability.QuasiBorel.SFinite.Law pairSpace =>
        law.val.map reading readingMeasurable) concentrated
    change (Probability.QuasiBorel.SFinite.map _ held).val.map reading readingMeasurable =
      (Probability.QuasiBorel.SFinite.map _ held).val.map reading readingMeasurable at sides
    rw [Probability.QuasiBorel.SFinite.map_val, Probability.QuasiBorel.SFinite.map_val,
      Measure.map_comp, Measure.map_comp] at sides
    unfold HoldsAt
    rw [markedKernel_apply, Measure.map_comp, Measure.map_comp]
    refine Eq.trans ?_ (sides.trans (Measure.map_congr_function _ _ _
      (funext fun marked => Prod.ext (toAtomic_ofAtomic currentType point) rfl)))
    exact Measure.map_congr_function _ _ _ rfl
    exact Kernel.pair_left_measurable point

end Reading

/-! ### Selected lanes on `Fin` lanes -/

section Selected

variable {α : Type}

/-- Church lanes are `Fin` lanes: the enumeration of `[n]` is `Fin n`'s. -/
theorem enumerate_fin (count : Nat) :
    Shape.enumerate [count] = (List.finRange count).map fun lane =>
      ((lane, ()) : Shape.Index [count]) := by
  simp only [Shape.enumerate, List.map_cons, List.map_nil]
  induction List.finRange count with
  | nil => rfl
  | cons _ _ rest =>
      simp only [List.flatMap_cons, List.map_cons, List.singleton_append]
      exact congrArg _ rest

/-- Church lanes take the same share as `Fin` lanes. -/
theorem churchLanes_share (count : Nat) [NeZero count] :
    (churchLanes count).share = (Lanes.fin count).share := by
  have counts := (count_bijection (Lanes.fin count) (churchLanes count) (laneIndex count)).2
  unfold Lanes.share
  simp only [counts]

/-- Church lanes are `Fin` lanes, listed in the same order. -/
theorem churchList_fin (count : Nat) [NeZero count] :
    (churchLanes count).list = (Lanes.fin count).list.map fun lane =>
      ((lane, ()) : Shape.Index [count]) :=
  enumerate_fin count

variable {γ : Type}

/-- The total weight over Church lanes is the total over `Fin` lanes. -/
theorem totalWeight_fin (count : Nat) [NeZero count] (draws : Shape.Index [count] → γ × NNReal) :
    totalWeight (churchLanes count) draws = totalWeight (Lanes.fin count) (tableFin draws) := by
  unfold totalWeight
  rw [churchList_fin]
  exact congrArg _ List.map_map

/-- The mean weight over Church lanes is the mean over `Fin` lanes. -/
theorem meanWeight_fin (count : Nat) [NeZero count] (draws : Shape.Index [count] → γ × NNReal) :
    meanWeight (churchLanes count) draws = meanWeight (Lanes.fin count) (tableFin draws) := by
  rw [meanWeight_eq, meanWeight_eq, churchLanes_share, totalWeight_fin]

/-- The categorical law over Church lanes, read on `Fin` lanes. -/
theorem categorical_fin (count : Nat) [NeZero count] (weights : Shape.Index [count] → NNReal) :
    (categorical (churchLanes count).list weights).map (fun lane => lane.1)
        (discrete_measurable _) =
      categorical (Lanes.fin count).list fun lane => weights (lane, ()) := by
  unfold categorical categoricalShare
  refine (map_listSum _ _ _).trans ?_
  rw [churchList_fin]
  refine congrArg Measure.listSum
    (List.map_map.trans (List.map_map.trans (List.map_congr_left fun lane _ => ?_)))
  show (Measure.smul _ (Measure.dirac _ _)).map _ _ = _
  rw [Measure.map_smul, Measure.map_dirac]
  exact congrArg
    (fun total =>
      Measure.smul
        (ENNReal.finite (NNReal.div (weights (lane, ())) (NNReal.additiveLaws.listSum total)))
        (Measure.dirac (Space.discrete (Fin count)) lane))
    List.map_map


variable (extent : Nat)

/-- The uniform lane: the Church refresh's law at total weight zero. -/
noncomputable def uniformFallback (space : Space α) :
    Kernel (populationSpace (Fin (extent + 1)) space) (Space.discrete (Fin (extent + 1))) :=
  Kernel.const _ (categorical (Lanes.fin (extent + 1)).list fun _ => NNReal.one)

theorem uniformFallback_markov (space : Space α) (draws : Fin (extent + 1) → α × NNReal) :
    Measure.IsProbability (uniformFallback extent space draws) := by
  rw [uniformFallback, Kernel.const_apply]
  refine categorical_isProbability _ ?_
  cases listed : (Lanes.fin (extent + 1)).list with
  | nil => exact absurd listed (Lanes.fin (extent + 1)).nonempty
  | cons _ _ =>
      intro total
      exact NNReal.one_ne_zero (NNReal.add_eq_zero_iff.mp total).1


variable {current : Ty} (currentType : FirstOrder current)

/-- The marked lane's law on `Fin` lanes, at the uniform fallback, is the
Church lane draw at the weights. -/
theorem laneLaw_church (population : Shape.Index [extent + 1] → current.denote base × NNReal) :
    laneLaw (Lanes.fin (extent + 1)) currentType.space (uniformFallback extent currentType.space)
        (tableFin population) =
      (laneDraw (extent + 1) fun lane => (population lane).2).map (fun lane => lane.1)
        (discrete_measurable _) := by
  have total := totalWeight_fin (extent + 1) population
  by_cases zero : totalWeight (Lanes.fin (extent + 1)) (tableFin population) = NNReal.zero
  · rw [laneDraw_zero (extent + 1) _ (total.trans zero)]
    refine Eq.trans ?_ (categorical_fin (extent + 1) fun _ => NNReal.one).symm
    unfold laneLaw
    rw [Kernel.piecewise_apply_of_mem _ _ _ _ (tableFin population) ((zeroTotal_iff _ _).mpr zero),
      uniformFallback, Kernel.const_apply]
  · rw [laneDraw_positive (extent + 1) _ (fun equal => zero (total.symm.trans equal))]
    refine Eq.trans ?_ (categorical_fin (extent + 1) fun lane => (population lane).2).symm
    rw [laneLaw_positive _ _ _ _ zero]
    rfl

/-- Lane `k` of `Fin count` sits at position `k`. -/
theorem finRange_idxOf :
    (count : Nat) →
      [BEq (Fin count)] →
      [LawfulBEq (Fin count)] →
      (lane : Fin count) →
      List.idxOf lane (List.finRange count) = lane.val
  | 0, _, _, lane => lane.elim0
  | count + 1, _, _, lane => by
      rw [List.finRange_succ]
      cases lane using Fin.cases with
      | zero => simp
      | succ inner =>
          rw [List.idxOf_cons]
          have rest : List.idxOf inner.succ ((List.finRange count).map Fin.succ) = inner.val := by
            rw [← finRange_idxOf count inner]
            simp only [List.idxOf, List.findIdx_map]
            congr 1
            funext other
            show (other.succ == inner.succ) = (other == inner)
            rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Fin.succ_inj]
          have apart : ((0 : Fin (count + 1)) == inner.succ) = false :=
            beq_eq_false_iff_ne.mpr (Fin.succ_ne_zero inner).symm
          rw [apart, rest]
          rfl

end Selected

end RePPL.Inference.SMC.Particle.Lanes
