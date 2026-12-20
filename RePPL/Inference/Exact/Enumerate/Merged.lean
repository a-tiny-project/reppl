module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Exact.Enumerate.Dense
public import RePPL.Ch.Meaning.Fold.Kernel
import Probability.Measure.Kernel.Composition.Bind.ListSum
meta import Trust.Claim

@[expose] public section

/-! # Merged tables of a weighted chain

A program that draws a lane, restores the draw's total as a score, scores the lane
again and returns it has a dense table as its law: its weight at a lane is the
draw's weight there times the later score. A fold of such programs over a list of
units keeps one such table of the state, and each step merges every path into the
state it reaches: `α'(y) = p(y) · ∑ₓ α(x) · l(y, x)`. So the table's size is the
number of states, not of paths, and a step's work is the square of that.

`Tabulates` says a table value is a program's law. The rules here read a fold of
restored draws and give its table, with the prior outside the sum, so a step does
`|S|² + |S|` multiplications. A list of units reads alike in both directions, so
the emitted right fold states the program's left fold. A program of another
spelling has no rule here. -/

set_option autoImplicit false

namespace RePPL.Inference.Exact.Enumerate.Merged

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type.Domain Ch.Syntax.Type Ch.Carrier.Lanes Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Probability.Measure Probability.Real Probability.Analysis Probability.Algebra
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Universe (additive_zero)

variable {context : Ctx} {count : Nat} [NeZero count]

/-- A weight per lane. -/
abbrev Weights (count : Nat) : Ty := .tensor [count] (.real .nonneg)

/-- The lanes as a finite universe. -/
abbrev lanes (count : Nat) [nonzero : NeZero count] : Universe (.index [count]) :=
  @Universe.index count nonzero

/-- The lane type as a first-order reading. -/
abbrev lane (count : Nat) [NeZero count] : FirstOrder (.index [count]) := (lanes count).firstOrder

/-- The measure with these weights at each lane, in lane order. -/
noncomputable def law (count : Nat) [NeZero count] (weights : Shape.Index [count] → NNReal) :
    Measure (lane count).space :=
  Measure.listSum ((indexLanes count).list.map fun point =>
    Measure.smul (ENNReal.finite (weights point)) (Measure.dirac _ point))

/-- A table's law is the law of its weights. -/
theorem measure_index (table : (Weights count).denote base) :
    (lanes count).measure (lane count) table = law count table := by
  unfold Universe.measure RuntimeTable.measure Universe.rows law
  rw [List.map_map]
  rfl

/-- `table` is `source`'s law, at every first-order reading of the context. -/
structure Tabulates {grade : Grade} (source : Code context grade (.index [count]))
    (table : Val context (Weights count)) : Prop where
  pure : Core.Pure table
  sound : ∀ environment : FirstOrderContext context,
    ∃ meaning : FirstOrderInterpretation environment (lane count) source,
      ∀ input, meaning.kernel input = law count (table.eval base pure input)

/-- A continuation that returns the drawn lane, weighted: `weight` at each lane. -/
structure Ends (next : Code (.unit :: .index [count] :: context) .sfin (.index [count]))
    (weight : Val (.index [count] :: context) (.real .nonneg)) : Prop where
  pure : Core.Pure weight
  sound : ∀ environment : FirstOrderContext context,
    ∃ meaning : FirstOrderInterpretation
        (FirstOrderContext.cons FirstOrder.unit (FirstOrderContext.cons (lane count) environment))
        (lane count) next,
      ∀ (point : Shape.Index [count]) (input : Env base context),
        meaning.kernel ((), point, input) =
          Measure.smul (ENNReal.finite (weight.eval base pure (point, input)))
            (Measure.dirac _ point)

/-- A draw from `weights`, with their total restored as a score. `lifted` is
`weights` beneath the draw. -/
abbrev restored (weights : Val context (Weights count))
    (lifted : Val (.index [count] :: context) (Weights count))
    (next : Code (.unit :: .index [count] :: context) .sfin (.index [count])) :
    Code context .sfin (.index [count]) :=
  ch% do
    let point ← Distributions.Categorical.Code.code count weights
    score (sum lifted)
    next

/-- A kernel scaled at every point binds as the scaled measure does. -/
theorem bind_scaled {α β : Type} {source : Space α} {target : Space β} (measure : Measure source)
    (factor : ENNReal) (kernel scaled : Kernel source target)
    (reads : ∀ point, scaled point = Measure.smul factor (kernel point)) :
    measure.bind scaled = (Measure.smul factor measure).bind kernel := by
  rw [Measure.smul_bind]
  apply Measure.ext
  intro set measurable
  rw [Measure.bind_apply _ _ measurable, Measure.smul_apply_measurable _ _ measurable,
    Measure.bind_apply _ _ measurable,
    show (fun point => scaled point set) = fun point => ENNReal.mul factor (kernel point set)
      from funext fun point => by rw [reads, Measure.smul_apply_measurable _ _ measurable]]
  exact lintegral_smul _ _ (kernel.measurable measurable)

/-- Two scaled point masses at one point add their scales. -/
theorem smul_add_scales {β : Type} {space : Space β} (left right : ENNReal) (point : β) :
    Measure.add (Measure.smul left (Measure.dirac space point))
        (Measure.smul right (Measure.dirac space point)) =
      Measure.smul (ENNReal.add left right) (Measure.dirac space point) := by
  apply Measure.ext
  intro set measurable
  rw [Measure.add_apply_measurable _ _ measurable, Measure.smul_apply_measurable _ _ measurable,
    Measure.smul_apply_measurable _ _ measurable, Measure.smul_apply_measurable _ _ measurable,
    ENNReal.mul_comm left, ENNReal.mul_comm right, ENNReal.mul_comm (ENNReal.add left right),
    ENNReal.mul_add]

/-- Sums of scaled point masses over one list of points add pointwise. -/
theorem add_points {β : Type} {space : Space β} (points : List β) (left right : β → ENNReal) :
    Measure.add
        (Measure.listSum
          (points.map fun point => Measure.smul (left point) (Measure.dirac space point)))
        (Measure.listSum
          (points.map fun point => Measure.smul (right point) (Measure.dirac space point))) =
      Measure.listSum (points.map fun point =>
        Measure.smul (ENNReal.add (left point) (right point)) (Measure.dirac space point)) := by
  induction points with
  | nil => exact Measure.zero_add _
  | cons point others previous =>
      change Measure.add
          (Measure.add (Measure.smul (left point) (Measure.dirac space point))
            (Measure.listSum (others.map _)))
          (Measure.add (Measure.smul (right point) (Measure.dirac space point))
            (Measure.listSum (others.map _))) =
        Measure.add (Measure.smul (ENNReal.add (left point) (right point)) (Measure.dirac space point))
          (Measure.listSum (others.map _))
      rw [← previous, ← smul_add_scales, Measure.add_assoc, Measure.add_assoc]
      congr 1
      rw [← Measure.add_assoc, Measure.add_comm (Measure.listSum _), Measure.add_assoc]

/-- A sum of scaled tables over the same points is one table, summed at each point. -/
theorem listSum_merge {α β : Type} {space : Space β} (points : List β) (outer : List α)
    (factor : α → ENNReal) (each : α → β → ENNReal) :
    Measure.listSum (outer.map fun item =>
        Measure.smul (factor item)
          (Measure.listSum
            (points.map fun point => Measure.smul (each item point) (Measure.dirac space point)))) =
      Measure.listSum (points.map fun point =>
        Measure.smul
          (ENNReal.additiveLaws.listSum
            (outer.map fun item => ENNReal.mul (factor item) (each item point)))
          (Measure.dirac space point)) := by
  induction outer with
  | nil =>
      refine (Measure.listSum_zero _ fun measure member => ?_).symm
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
      exact Measure.zero_smul _
  | cons item rest previous =>
      change Measure.add (Measure.smul (factor item) (Measure.listSum (points.map _)))
        (Measure.listSum (rest.map _)) = _
      rw [previous, Measure.smul_listSum, List.map_map]
      simp only [Function.comp_def, Measure.smul_smul]
      exact add_points points (fun point => ENNReal.mul (factor item) (each item point))
        fun point =>
          ENNReal.additiveLaws.listSum
            (rest.map fun other => ENNReal.mul (factor other) (each other point))

/-- A table bound against a step with a prior and a link is the merged table. -/
theorem law_bind (table prior : Shape.Index [count] → NNReal)
    (link : Shape.Index [count] → Shape.Index [count] → NNReal)
    (kernel : Kernel (lane count).space (lane count).space)
    (reads : ∀ state,
      kernel state = law count fun point => NNReal.mul (prior point) (link point state)) :
    (law count table).bind kernel = law count fun point =>
      NNReal.mul (prior point)
        (NNReal.additiveLaws.listSum ((indexLanes count).list.map fun state =>
          NNReal.mul (table state) (link point state))) := by
  unfold law
  rw [Measure.listSum_bind, List.map_map]
  have each : ∀ state ∈ (indexLanes count).list,
      ((fun measure => measure.bind kernel) ∘ fun point =>
          Measure.smul (ENNReal.finite (table point)) (Measure.dirac (lane count).space point))
        state =
        Measure.smul (ENNReal.finite (table state)) (Measure.listSum ((indexLanes count).list.map
          fun point => Measure.smul
            (ENNReal.finite (NNReal.mul (prior point) (link point state)))
            (Measure.dirac (lane count).space point))) := by
    intro state _
    simp only [Function.comp_apply]
    rw [Measure.smul_bind, Measure.dirac_bind, reads]
    rfl
  rw [List.map_congr_left each]
  refine (listSum_merge _ _ (fun state => ENNReal.finite (table state)) fun state point =>
      ENNReal.finite (NNReal.mul (prior point) (link point state))).trans
    ?_
  refine congrArg Measure.listSum (List.map_congr_left fun point _ => ?_)
  congr 1
  have pulled : NNReal.mul (prior point)
        (NNReal.additiveLaws.listSum
          ((indexLanes count).list.map fun state => NNReal.mul (table state) (link point state))) =
      NNReal.additiveLaws.listSum ((indexLanes count).list.map fun state =>
        NNReal.mul (prior point) (NNReal.mul (table state) (link point state))) :=
    (NNReal.semiring.listSum_map_mul_left _ _ _).symm
  show _ = ENNReal.finite (NNReal.mul (prior point) _)
  rw [pulled,
    NNReal.additiveLaws.listSum_map_hom ENNReal.additiveLaws ENNReal.finite rfl (fun _ _ => rfl)]
  refine congrArg ENNReal.additiveLaws.listSum (List.map_congr_left fun state _ => ?_)
  rw [ENNReal.finite_mul_finite]
  refine congrArg ENNReal.finite ?_
  rw [← NNReal.mul_assoc, NNReal.mul_comm (table state), NNReal.mul_assoc]

/-- The law of a restored draw whose continuation weighs each lane. -/
theorem kernel_restored {weights : Val context (Weights count)}
    {lifted : Val (.index [count] :: context) (Weights count)}
    {next : Code (.unit :: .index [count] :: context) .sfin (.index [count])}
    {weight : Val (.index [count] :: context) (.real .nonneg)} (weightsPure : Core.Pure weights)
    (liftedPure : Core.Pure lifted)
    (same : ∀ point input,
      lifted.eval base liftedPure (point, input) = weights.eval base weightsPure input)
    (ends : Ends next weight) (environment : FirstOrderContext context) :
    ∃ meaning : FirstOrderInterpretation environment (lane count) (restored weights lifted next),
      ∀ input,
        meaning.kernel input = law count fun point =>
          NNReal.mul (weights.eval base weightsPure input point)
            (weight.eval base ends.pure (point, input)) := by
  obtain ⟨nextMeaning, nextLaw⟩ := ends.sound environment
  have scorePure : Core.Pure
      (.reduce .sum (.real .nonneg rfl) lifted : Val (.index [count] :: context) (.real .nonneg)) :=
    (lanes count).total_pure liftedPure
  have scoreMeaning : FirstOrderInterpretation (FirstOrderContext.cons (lane count) environment)
      FirstOrder.unit (.score (.reduce .sum (.real .nonneg rfl) lifted)) :=
    FirstOrderInterpretation.score scorePure
  have inner := scoreMeaning.bind nextMeaning
  have draw := Universe.categoricalMeaning environment weightsPure
  refine ⟨draw.bind inner, fun input => ?_⟩
  rw [FirstOrderInterpretation.kernel_bind draw inner,
    Distributions.Categorical.Law.code_reading weightsPure draw input]
  let answer : Kernel (lane count).space (lane count).space :=
    nextMeaning.kernel.precomp (fun point => ((), point, input)) (MeasurableMap.from_discrete _ _)
  have total : ∀ point,
      (.reduce .sum (.real .nonneg rfl) lifted : Val (.index [count] :: context)
            (.real .nonneg)).eval
          base scorePure (point, input) =
        laneTotal count (weights.eval base weightsPure input) := by
    intro point
    have atTotal :=
      (lanes count).eval_total base NNReal.additiveLaws rfl additive_zero liftedPure (point, input)
    exact atTotal.trans (by rw [same]; rfl)
  refine (bind_scaled _ (ENNReal.finite (laneTotal count (weights.eval base weightsPure input)))
      answer _ fun point => ?_).trans
    ?_
  · rw [Kernel.precomp_apply, FirstOrderInterpretation.kernel_bind scoreMeaning nextMeaning,
      FirstOrderInterpretation.kernel_score_apply scoreMeaning scorePure, Measure.smul_bind,
      Measure.dirac_bind, total]
    rfl
  · rw [Universe.laneDraw_scaled, Measure.listSum_bind, List.map_map]
    refine congrArg Measure.listSum (List.map_congr_left fun point _ => ?_)
    show (Measure.smul _ (Measure.dirac _ point)).bind answer = _
    rw [Measure.smul_bind, Measure.dirac_bind]
    show Measure.smul _ (nextMeaning.kernel ((), point, input)) = _
    rw [nextLaw, Measure.smul_smul, ENNReal.finite_mul_finite]

/-- Returning the drawn lane weighs each lane one. -/
theorem ends_ret :
    Ends (context := context) (count := count) (.lift (.ret (.var (.tail .head))))
      ((.rat .nonneg ⟨1, rfl⟩)) := by
  have readPure : Core.Pure
      (.var (.tail .head) : Val (.unit :: .index [count] :: context) (.index [count])) := rfl
  refine ⟨rfl,
    fun environment => ⟨(FirstOrderInterpretation.ret readPure).lift, fun point input => ?_⟩⟩
  rw [FirstOrderInterpretation.kernel_lift_apply, FirstOrderInterpretation.kernel_ret_eval readPure]
  simp only [phrase_eval, Var.get]
  rw [show LiteralForm.denote base (place := .top) (.real .nonneg) (⟨1, rfl⟩ : RatIn .nonneg) =
      NNReal.one
      from NNReal.ofRat_one]
  exact (Measure.one_smul _).symm

/-- A score before returning the drawn lane is that lane's weight. -/
theorem ends_score {score : Val (.unit :: .index [count] :: context) (.real .nonneg)}
    (scorePure : Core.Pure score) :
    Ends (.bind (.score score) (.lift (.ret (.var (.tail (.tail .head))))))
      (.app (.lam score) .unit) := by
  have readPure : Core.Pure (.var (.tail (.tail .head)) : Val
    (.unit :: .unit :: .index [count] :: context) (.index [count])) := rfl
  have weightPure : Core.Pure
      (.app (.lam score) .unit : Val (.index [count] :: context) (.real .nonneg)) := by
    simp only [Core.Pure] at scorePure
    simp [Core.Pure, Phrase.admitted, total_reads, scorePure]
  refine ⟨weightPure, fun environment => ?_⟩
  have scoreMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons FirstOrder.unit (FirstOrderContext.cons (lane count) environment))
      FirstOrder.unit (.score score) := FirstOrderInterpretation.score scorePure
  have returned : FirstOrderInterpretation
      (FirstOrderContext.cons FirstOrder.unit
        (FirstOrderContext.cons FirstOrder.unit (FirstOrderContext.cons (lane count) environment)))
      (lane count) (.lift (.ret (.var (.tail (.tail .head))))) :=
    (FirstOrderInterpretation.ret readPure).lift
  refine ⟨scoreMeaning.bind returned, fun point input => ?_⟩
  rw [FirstOrderInterpretation.kernel_bind scoreMeaning returned,
    FirstOrderInterpretation.kernel_score_apply scoreMeaning scorePure, Measure.smul_bind,
    Measure.dirac_bind, Kernel.precomp_apply, FirstOrderInterpretation.kernel_lift_apply,
    FirstOrderInterpretation.kernel_ret_eval readPure]
  simp only [phrase_eval, Var.get, Ty.share]

/-- A restored draw whose continuation only returns the lane is `weights`' law. -/
theorem tabulates_first {weights : Val context (Weights count)}
    {lifted : Val (.index [count] :: context) (Weights count)} (weightsPure : Core.Pure weights)
    (liftedPure : Core.Pure lifted)
    (same : ∀ point input,
      lifted.eval base liftedPure (point, input) = weights.eval base weightsPure input) :
    Tabulates (restored weights lifted (.lift (.ret (.var (.tail .head))))) weights := by
  refine ⟨weightsPure, fun environment => ?_⟩
  obtain ⟨meaning, reads⟩ := kernel_restored weightsPure liftedPure same ends_ret environment
  refine ⟨meaning, fun input => (reads input).trans (congrArg (law count) (funext fun point => ?_))⟩
  simp only [phrase_eval]
  rw [show LiteralForm.denote base (place := .top) (.real .nonneg) (⟨1, rfl⟩ : RatIn .nonneg) =
      NNReal.one
      from NNReal.ofRat_one]
  exact NNReal.mul_one _

/-- One step of a fold: from `x`, the law at `y` is `prior(y) · link(y, x)`, and the
prior does not read the state. -/
structure Steps (step : Code (.unit :: .index [count] :: context) .sfin (.index [count]))
    (prior : Val (.index [count] :: context) (.real .nonneg))
    (link : Val (.index [count] :: .unit :: .index [count] :: context) (.real .nonneg)) : Prop where
  priorPure : Core.Pure prior
  linkPure : Core.Pure link
  sound : ∀ environment : FirstOrderContext context,
    ∃ meaning : FirstOrderInterpretation
        (FirstOrderContext.cons FirstOrder.unit (FirstOrderContext.cons (lane count) environment))
        (lane count) step,
      ∀ (state : Shape.Index [count]) (input : Env base context),
        meaning.kernel ((), state, input) = law count fun point =>
          NNReal.mul (prior.eval base priorPure (point, input))
            (link.eval base linkPure (point, (), state, input))

/-- A restored draw is a step, when its weights do not read the state. -/
theorem steps_restored {weights : Val context (Weights count)}
    {inStep : Val (.unit :: .index [count] :: context) (Weights count)}
    {lifted : Val (.index [count] :: .unit :: .index [count] :: context) (Weights count)}
    {next : Code (.unit :: .index [count] :: .unit :: .index [count] :: context) .sfin
      (.index [count])}
    {weight : Val (.index [count] :: .unit :: .index [count] :: context) (.real .nonneg)}
    (weightsPure : Core.Pure weights) (inStepPure : Core.Pure inStep)
    (liftedPure : Core.Pure lifted)
    (reads : ∀ (state : Shape.Index [count]) input,
      inStep.eval base inStepPure ((), state, input) = weights.eval base weightsPure input)
    (same : ∀ point rest,
      lifted.eval base liftedPure (point, rest) = inStep.eval base inStepPure rest)
    (ends : Ends next weight) :
    Steps (restored inStep lifted next) (.tensorIndex (Phrase.weaken _ weights) (.var .head))
      weight := by
  have weakened : Core.Pure (Phrase.weaken (.index [count]) weights) :=
    (Phrase.admitted_rename _ _).trans weightsPure
  have priorPure : Core.Pure (.tensorIndex (Phrase.weaken _ weights) (.var .head) : Val
    (.index [count] :: context) (.real .nonneg)) := by
    simp only [Core.Pure] at weakened
    simp [Core.Pure, Phrase.admitted, total_reads, weakened]
  refine ⟨priorPure, ends.pure, fun environment => ?_⟩
  obtain ⟨meaning, law'⟩ := kernel_restored inStepPure liftedPure same ends
    (FirstOrderContext.cons FirstOrder.unit (FirstOrderContext.cons (lane count) environment))
  refine ⟨meaning,
    fun state input => (law' _).trans (congrArg (law count) (funext fun point => ?_))⟩
  rw [reads]
  simp only [phrase_eval, Var.get]
  rw [Universe.eval_weaken]

/-- Beneath the state's new lane, the fold's binders. -/
def priorMap :
    Renaming (.index [count] :: context) (.index [count] :: Weights count :: .unit :: context) :=
  Renaming.lift fun boundVar => .tail (.tail boundVar)

/-- A renaming that sends a new head to `image`. -/
def extend {source target : Ctx} {bound : Ty} (image : Var target bound)
    (rename : Renaming source target) : Renaming (bound :: source) target
  | _, .head => image
  | _, .tail boundVar => rename boundVar

/-- Beneath the old lane and the new one, the fold's binders. -/
def linkMap :
    Renaming (.index [count] :: .unit :: .index [count] :: context)
      (.index [count] :: .index [count] :: Weights count :: .unit :: context) :=
  extend (.tail .head)
    (extend (.tail (.tail (.tail .head)))
      (extend .head fun boundVar => .tail (.tail (.tail (.tail boundVar)))))

omit [NeZero count] in
theorem eval_priorMap (point : Shape.Index [count]) (table : (Weights count).denote base)
    (input : Env base context) :
    Renaming.eval base (priorMap (count := count)) (point, table, (), input) = (point, input) := by
  apply Env.ext
  intro _ boundVar
  simp only [Renaming.eval, Var.get_tabulate]
  cases boundVar <;> rfl

omit [NeZero count] in
theorem eval_linkMap (state point : Shape.Index [count]) (table : (Weights count).denote base)
    (input : Env base context) :
    Renaming.eval base (linkMap (count := count)) (state, point, table, (), input) =
      (point, (), state, input) := by
  apply Env.ext
  intro _ boundVar
  simp only [Renaming.eval, Var.get_tabulate]
  rcases boundVar with _ | (_ | (_ | rest)) <;> rfl

/-- The state's new table: the prior outside the sum over the old table. -/
def merge (prior : Val (.index [count] :: context) (.real .nonneg))
    (link : Val (.index [count] :: .unit :: .index [count] :: context) (.real .nonneg)) :
    Val (Weights count :: .unit :: context) (Weights count) :=
  ch% element, table ⊢ tabulate fun (point : Fin [count]) =>
    prior.rename priorMap * sum (tabulate fun (previous : Fin [count]) =>
      table[previous] * link.rename linkMap)

omit [NeZero count] in
theorem merge_pure {prior : Val (.index [count] :: context) (.real .nonneg)}
    {link : Val (.index [count] :: .unit :: .index [count] :: context) (.real .nonneg)}
    (priorPure : Core.Pure prior) (linkPure : Core.Pure link) : Core.Pure (merge prior link) := by
  have priorRenamed : Core.Pure (prior.rename (priorMap (count := count))) :=
    (Phrase.admitted_rename _ _).trans priorPure
  have linkRenamed : Core.Pure (link.rename (linkMap (count := count))) :=
    (Phrase.admitted_rename _ _).trans linkPure
  simp only [Core.Pure] at priorRenamed linkRenamed
  simp [merge, Core.Pure, Phrase.admitted, total_reads, priorRenamed, linkRenamed]

theorem eval_merge {prior : Val (.index [count] :: context) (.real .nonneg)}
    {link : Val (.index [count] :: .unit :: .index [count] :: context) (.real .nonneg)}
    (priorPure : Core.Pure prior) (linkPure : Core.Pure link) (table : (Weights count).denote base)
    (input : Env base context) :
    (merge prior link).eval base (merge_pure priorPure linkPure) (table, (), input) =
      fun point =>
        NNReal.mul (prior.eval base priorPure (point, input))
          (NNReal.additiveLaws.listSum ((indexLanes count).list.map fun state =>
            NNReal.mul (table state) (link.eval base linkPure (point, (), state, input)))) := by
  funext point
  have priorRenamed : Core.Pure (prior.rename (priorMap (count := count))) :=
    (Phrase.admitted_rename _ _).trans priorPure
  have linkRenamed : Core.Pure (link.rename (linkMap (count := count))) :=
    (Phrase.admitted_rename _ _).trans linkPure
  have cellPure : Core.Pure (.mul (d := .nonneg) (e := .nonneg) rfl
    (.tensorIndex (.var (.tail (.tail .head))) (.var .head))
    (link.rename (linkMap (count := count))) :
    Val (.index [count] :: .index [count] :: Weights count :: .unit :: context)
      (.real .nonneg)) := by
    simp only [Core.Pure] at linkRenamed
    simp only [Core.Pure, Phrase.admitted, Bool.and_eq_true]
    exact ⟨⟨rfl, rfl⟩, linkRenamed⟩
  have tablePure : Core.Pure (.tabulate (.mul (d := .nonneg) (e := .nonneg) rfl
    (.tensorIndex (.var (.tail (.tail .head))) (.var .head))
    (link.rename (linkMap (count := count)))) :
    Val (.index [count] :: Weights count :: .unit :: context) (Weights count)) := by
    simp only [Core.Pure] at cellPure
    simp [Core.Pure, Phrase.admitted]
    exact ⟨⟨rfl, rfl⟩, linkRenamed⟩
  have summed := (lanes count).eval_total base NNReal.additiveLaws rfl additive_zero tablePure
    (point, table, (), input)
  simp only [Universe.total, phrase_eval, BinaryOp.eval] at summed
  simp only [merge, phrase_eval, BinaryOp.eval]
  simp only [summed, Phrase.eval_rename base prior priorMap priorRenamed, JDen.comap, eval_priorMap]
  change NNReal.mul _ _ = NNReal.mul _ _
  refine congrArg (NNReal.mul _)
    (congrArg NNReal.additiveLaws.listSum (List.map_congr_left fun state _ => ?_))
  simp only [Universe.read, phrase_eval, Var.get]
  rw [Phrase.eval_rename base link linkMap linkRenamed]
  simp only [JDen.comap, eval_linkMap]
  rfl

omit [NeZero count] in
theorem mergeStep_pure {prior : Val (.index [count] :: context) (.real .nonneg)}
    {link : Val (.index [count] :: .unit :: .index [count] :: context) (.real .nonneg)}
    (priorPure : Core.Pure prior) (linkPure : Core.Pure link) :
    Core.Pure (.lam (.lam (merge prior link)) : Val context
      (.arrow .unit (.arrow (Weights count) (Weights count)))) := by
  have body := merge_pure priorPure linkPure
  simp only [Core.Pure] at body
  simp [Core.Pure, Phrase.admitted, total_reads, body]

/-- The fold's table: a right fold of `merge` from the initial table. -/
def foldTable (start : Val context (Weights count))
    (prior : Val (.index [count] :: context) (.real .nonneg))
    (link : Val (.index [count] :: .unit :: .index [count] :: context) (.real .nonneg))
    (values : Val context (.list .unit)) : Val context (Weights count) :=
  ch% foldr (fun element table => merge prior link) start values

omit [NeZero count] in
theorem foldTable_pure {start : Val context (Weights count)}
    {prior : Val (.index [count] :: context) (.real .nonneg)}
    {link : Val (.index [count] :: .unit :: .index [count] :: context) (.real .nonneg)}
    {values : Val context (.list .unit)} (startPure : Core.Pure start) (priorPure : Core.Pure prior)
    (linkPure : Core.Pure link) (valuesPure : Core.Pure values) :
    Core.Pure (foldTable start prior link values) :=
  Surface.Derived.List.foldValue_pure (mergeStep_pure priorPure linkPure) startPure valuesPure

/-- A right fold over units reads as a left fold. -/
theorem foldr_units {γ : Type} (step : Unit → γ → γ) (start : γ) (values : List Unit) :
    values.foldr step start = values.foldl (fun state _ => step () state) start := by
  induction values generalizing start with
  | nil => rfl
  | cons _ rest previous =>
      rw [List.foldl_cons, ← previous, List.foldr_cons]
      clear previous
      induction rest with
      | nil => rfl
      | cons _ others inner => simp only [List.foldr_cons, inner]

/-- A fold of steps from a table is the table the code computes. -/
theorem tabulates_foldM {initial : Code context .sfin (.index [count])}
    {step : Code (.unit :: .index [count] :: context) .sfin (.index [count])}
    {start : Val context (Weights count)} {prior : Val (.index [count] :: context) (.real .nonneg)}
    {link : Val (.index [count] :: .unit :: .index [count] :: context) (.real .nonneg)}
    {values : Val context (.list .unit)} (first : Tabulates initial start)
    (each : Steps step prior link) (valuesPure : Core.Pure values) :
    Tabulates (Syntax.Core.Code.foldM initial step values)
      (foldTable start prior link values) := by
  refine ⟨foldTable_pure first.pure each.priorPure each.linkPure valuesPure, fun environment => ?_⟩
  obtain ⟨initialMeaning, initialLaw⟩ := first.sound environment
  obtain ⟨stepMeaning, stepLaw⟩ := each.sound environment
  have valuesSafe := Meaning.Safe.of_pure valuesPure (region := Set.univ)
  have whole : FirstOrderInterpretation environment (lane count)
      (Syntax.Core.Code.foldM initial step values) :=
    ⟨Meaning.Fold.Rule.Fold.foldM_safe initialMeaning.safe stepMeaning.safe valuesSafe⟩
  refine ⟨whole, fun input => ?_⟩
  rw [FirstOrderInterpretation.kernel_foldM whole initialMeaning stepMeaning valuesPure valuesSafe
      input,
    initialLaw]
  have folded : ∀ (units : List Unit) (table : (Weights count).denote base),
      (law count table).bind (Kernel.foldList (stepMeaning.stepKernelAt input) units) =
        law count
          (units.foldl
            (fun state _ =>
              (merge prior link).eval base (merge_pure each.priorPure each.linkPure)
                (state, (), input))
            table) := by
    intro units
    induction units with
    | nil => intro table; exact Kernel.bind_foldList_nil _ _
    | cons _ rest previous =>
        intro table
        rw [Kernel.foldList_cons, ← Measure.bind_assoc, List.foldl_cons, ← previous,
          eval_merge each.priorPure each.linkPure]
        refine congrArg (Measure.bind · _) ?_
        exact law_bind table _ _ _ fun state => stepLaw state input
  refine (folded _ _).trans (congrArg (law count) ?_)
  simp only [foldTable]
  rw [Surface.Derived.ListLaw.eval_foldValue base (mergeStep_pure each.priorPure each.linkPure)
      first.pure valuesPure input]
  simp only [phrase_eval, Ty.share]
  exact (foldr_units
    (fun element state =>
      (merge prior link).eval base (merge_pure each.priorPure each.linkPure)
        (state, element, input))
    _ _).symm

/-- A chain's mass and moment, from its table bound once. -/
def summary (table : Val context (Weights count))
    (query : Val (.index [count] :: context) (.real .nonneg)) :
    Val context (.product (.real .nonneg) (.real .nonneg)) :=
  let mass : Val (Weights count :: context) (.real .nonneg) :=
    (lanes count).total (ch% table ⊢ table)
  ch% let weights := table; (mass, (lanes count).expectCode query)

theorem summary_pure {table : Val context (Weights count)}
    {query : Val (.index [count] :: context) (.real .nonneg)} (tablePure : Core.Pure table)
    (queryPure : Core.Pure query) : Core.Pure (summary table query) := by
  have mass := (lanes count).total_pure (table := .var .head)
    (show Core.Pure (.var .head : Val (Weights count :: context) (Weights count)) from rfl)
  have moment := (lanes count).expectCode_pure queryPure
  simp only [Core.Pure] at tablePure mass moment
  simp [summary, Core.Pure, Phrase.admitted, total_reads, tablePure, mass, moment]

/-- The table's total is the program's mass, and its integral of `query` is the
program's integral. -/
theorem summary_law {grade : Grade} {source : Code context grade (.index [count])}
    {table : Val context (Weights count)} {query : Val (.index [count] :: context) (.real .nonneg)}
    (tabulates : Tabulates source table) (queryPure : Core.Pure query)
    (environment : FirstOrderContext context) :
    ∃ meaning : FirstOrderInterpretation environment (lane count) source,
      ∀ input,
        ENNReal.finite
              ((summary table query).eval base (summary_pure tabulates.pure queryPure) input).1 =
            meaning.kernel input Set.univ ∧
          ENNReal.finite
              ((summary table query).eval base (summary_pure tabulates.pure queryPure) input).2 =
            lintegral (meaning.kernel input) fun point =>
              ENNReal.finite (query.eval base queryPure (point, input)) := by
  obtain ⟨meaning, reads⟩ := tabulates.sound environment
  refine ⟨meaning, fun input => ?_⟩
  rw [reads, ← measure_index]
  simp only [summary, phrase_eval, Ty.share]
  constructor
  · rw [Universe.measure_univ]
    exact congrArg ENNReal.finite
      (((lanes count).eval_total base NNReal.additiveLaws rfl additive_zero rfl _).trans
        (by simp only [phrase_eval, Var.get]; rfl))
  · exact (lanes count).expectCode_eval (lane count) environment queryPure _ input

end RePPL.Inference.Exact.Enumerate.Merged
