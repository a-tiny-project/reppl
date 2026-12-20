module
import RePPL.Ch.Meaning.Safe.Tactic

public import RePPL.Choir.Law.Region.Answers
public import RePPL.Choir.Law.Region.Generated
public import RePPL.Choir.Law.Region.Quotient
public import RePPL.Distributions.Categorical.Law
public import RePPL.Ch.Meaning.Safe.Values
public import Probability.Measure.Integral.Density.Zero
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Region

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning RePPL.Ch.Meaning.Space.Primitive RePPL.Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open Distributions.Categorical.Law (laneWeights laneDraw_categorical reduce_laneTotal
  laneTotal_test_zero laneTotal_test_positive)

theorem _root_.RePPL.Choir.Dialect.Region.lanes_measurable (count : Nat) :
    Measure.MeasurableMap (Measure.Space.discrete (Shape.Index [count]))
      (space (.index [count])).toMeasurable (fun lane => lane) := by
  rw [QuasiBorel.Space.toMeasurable_of_standardBorel_real
      (Syntax.FirstOrder.standardBorel (Syntax.FirstOrder.index [count]))]
  exact Measure.MeasurableMap.identity _

/-- A categorical law is the lane draw at its weights, carried to the lane
index along the identity. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.embed_categorical (count : Nat)
    [NeZero count] (weights : (space (.tensor [count] (.real .nonneg))).Carrier) :
    (Laws.embed .prob (space (.index [count])) (categoricalValue count weights)).val =
      (Carrier.Lanes.laneDraw count fun lane => weights lane).map (fun lane => lane)
        (Dialect.Region.lanes_measurable count) :=
  Measure.Measure.content_ext fun _ _ => rfl

/-- A finite sum of nonnegative values is zero only when each listed value is. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.listSum_vanishes {ι : Type}
    (values : ι → Real.NNReal) :
    ∀ (items : List ι),
      Real.NNReal.additiveLaws.listSum (items.map values) = Real.NNReal.zero →
        ∀ item, item ∈ items → values item = Real.NNReal.zero
  | [], _, _, member => nomatch member
  | head :: tail, total, item, member => by
      have split := Real.NNReal.add_eq_zero_iff.mp total
      cases member with
      | head => exact split.1
      | tail _ later => exact listSum_vanishes values tail split.2 item later

/-- Weighting a lane draw by a density on its lanes: the tilted weights' total
over the total of the weights the draw reads, times the draw from the tilted
weights. At tilted total zero both sides are zero. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.withDensity_laneDraw (count : Nat)
    [NeZero count] (weights density : Shape.Index [count] → Real.NNReal) :
    (Carrier.Lanes.laneDraw count weights).withDensity
        (fun lane => Real.ENNReal.finite (density lane)) =
      Measure.Measure.smul
        (Real.ENNReal.finite (Real.NNReal.div
          (Carrier.Lanes.laneTotal count fun lane =>
            Real.NNReal.mul (laneWeights count weights lane) (density lane))
          (Carrier.Lanes.laneTotal count (laneWeights count weights))))
        (Carrier.Lanes.laneDraw count fun lane =>
          Real.NNReal.mul (laneWeights count weights lane) (density lane)) := by
  rw [laneDraw_categorical count weights]
  by_cases zero : Carrier.Lanes.laneTotal count (fun lane =>
      Real.NNReal.mul (laneWeights count weights lane) (density lane)) = Real.NNReal.zero
  · rw [zero, Real.NNReal.zero_div]
    refine Eq.trans ?_ (Measure.Measure.zero_smul _).symm
    apply Measure.Measure.ext
    intro set setMeasurable
    rw [Measure.Measure.withDensity_apply _ _ setMeasurable,
      ← Measure.lintegral_indicator _ _ setMeasurable, Analysis.lintegral_categorical,
      Measure.Measure.zero_apply]
    refine Real.ENNReal.additiveLaws.listSum_map_eq_zero _ _ fun lane listed => ?_
    have product := Dialect.Region.listSum_vanishes _ _ zero lane listed
    cases Real.NNReal.mul_eq_zero_iff.mp product with
    | inl unread =>
        show Real.ENNReal.mul
            (Real.ENNReal.finite (Real.NNReal.div (laneWeights count weights lane) _)) _ =
          Real.ENNReal.zero
        rw [unread, Real.NNReal.zero_div]
        exact Real.ENNReal.zero_mul _
    | inr unweighed =>
        by_cases member : set lane
        · rw [Measure.ennrealIndicator_of_mem member]
          show Real.ENNReal.mul _ (Real.ENNReal.finite (density lane)) = Real.ENNReal.zero
          rw [unweighed]
          exact Real.ENNReal.mul_zero _
        · rw [Measure.ennrealIndicator_of_not_mem member]
          exact Real.ENNReal.mul_zero _
  · rw [Carrier.Lanes.laneDraw_positive count _ zero]
    exact Analysis.withDensity_categorical _ _ _ zero

open RePPL.Distributions.Categorical.Code (effective positiveTotal)

/-- The effective weights are safe wherever the original weights are. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.effective_safe {context : Ctx} {count : Nat}
    (weights : Val context (.tensor [count] (.real .nonneg)))
    (weightsSafe : Safe weights Measure.Set.univ) :
    Safe (effective weights) Measure.Set.univ := by
  unfold effective positiveTotal
  safe

/-- The effective tensor reads the source's weights at positive total and
ones at zero total, exactly matching the categorical draw's uniform fallback. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.meaning_effective
    {context : Ctx} {count : Nat} [NeZero count]
    (weights : Val context (.tensor [count] (.real .nonneg)))
    (weightsSafe : Safe weights Measure.Set.univ) (input : (environment context).Carrier)
    (index : Shape.Index [count]) :
    Safe.Meaning.meaning (effective weights)
        (Dialect.Region.effective_safe weights weightsSafe) input index =
      laneWeights count (fun other => Safe.Meaning.meaning weights weightsSafe input other)
        index := by
  have live : Safe (positiveTotal weights) Measure.Set.univ := by
    unfold positiveTotal
    safe
  have total : Safe.Meaning.meaning (positiveTotal weights) live input =
      Carrier.Base.base.lt (Carrier.Base.base.rat 0)
        (Carrier.Lanes.laneTotal count
          (fun other => Safe.Meaning.meaning weights weightsSafe input other)).val := by
    refine (Safe.Values.binary_apply (.lt .nonneg) _ _ live (Safe.literal _ _)
      (Safe.reduce .sum (.real .nonneg rfl) weightsSafe) input).trans ?_
    erw [(Safe.Values.reduce_apply .sum (.real .nonneg rfl) weights (Safe.reduce _ _ weightsSafe)
      weightsSafe input).trans (reduce_laneTotal count _)]
    simp only [Safe.Rules.literal_apply]
    rfl
  have fallback : Safe (Phrase.tabulate (Dialect.Region.one (context := .index [count] :: context)))
      Measure.Set.univ := Safe.tabulate (Safe.literal _ _)
  erw [Safe.Values.ite_apply _ _ _ (Dialect.Region.effective_safe weights weightsSafe)
    live weightsSafe fallback input]
  rw [total]
  unfold laneWeights
  by_cases zero : Carrier.Lanes.laneTotal count
      (fun other => Safe.Meaning.meaning weights weightsSafe input other) = Real.NNReal.zero
  · erw [laneTotal_test_zero count _ zero]
    simp only [zero, ↓reduceIte, Bool.cond_false]
    erw [Safe.Values.tabulate_apply _ fallback (Safe.literal _ _) input index]
    exact (Safe.Rules.literal_apply (context := .index [count] :: context) _ _ _
        (index, input)).trans Real.NNReal.ofRat_one
  · erw [laneTotal_test_positive count _ zero]
    simp only [zero, ↓reduceIte, Bool.cond_true]

private theorem _root_.RePPL.Choir.Dialect.Region.tilt_safe {context : Ctx} {count : Nat}
    (weights : Val context (.tensor [count] (.real .nonneg)))
    (density : Val (.index [count] :: context) (.real .nonneg))
    (weightsSafe : Safe weights Measure.Set.univ) (densitySafe : Safe density Measure.Set.univ) :
    Safe (Dialect.Region.tilt weights density) Measure.Set.univ := by
  have factor := Safe.rename _ (Renaming.lift (Renaming.weaken (.tensor [count] (.real .nonneg))))
    densitySafe
  exact Safe.app (Safe.lam (Safe.tabulate (Safe.binary _
    (Safe.tensorIndex (Safe.var _) (Safe.var _)) factor)))
    (Dialect.Region.effective_safe weights weightsSafe)

/-- The tilted tensor reads the effective lane weights times the density. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.meaning_tilt {context : Ctx} {count : Nat}
    [NeZero count] (weights : Val context (.tensor [count] (.real .nonneg)))
    (density : Val (.index [count] :: context) (.real .nonneg))
    (weightsSafe : Safe weights Measure.Set.univ) (densitySafe : Safe density Measure.Set.univ)
    (tiltSafe : Safe (Dialect.Region.tilt weights density) Measure.Set.univ)
    (input : (environment context).Carrier) (index : Shape.Index [count]) :
    Safe.Meaning.meaning (Dialect.Region.tilt weights density) tiltSafe input index =
      Real.NNReal.mul
        (laneWeights count (fun other => Safe.Meaning.meaning weights weightsSafe input other)
          index)
        (Safe.Meaning.meaning density densitySafe (index, input)) := by
  have read := Dialect.Region.effective_safe weights weightsSafe
  have factor := Safe.rename _ (Renaming.lift (Renaming.weaken (.tensor [count] (.real .nonneg))))
    densitySafe
  have entry : Safe
      (Phrase.tensorIndex (.var (.tail .head)) (.var .head) :
        Val (.index [count] :: .tensor [count] (.real .nonneg) :: context) (.real .nonneg))
      Measure.Set.univ := Safe.tensorIndex (Safe.var _) (Safe.var _)
  have body := Safe.binary (.mul (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl) entry factor
  erw [Safe.Values.app_apply _ _ tiltSafe (Safe.lam (Safe.tabulate body)) read input]
  rw [Safe.Values.lam_apply _ _ (Safe.tabulate body),
    Safe.Values.tabulate_apply _ _ body, Safe.Values.binary_apply _ _ _ body entry factor,
    Safe.Rules.tensorIndex_apply _ _ entry (Safe.var _) (Safe.var _),
    Safe.Values.var_apply, Safe.Values.var_apply]
  have given := Safe.Meaning.rename_at density densitySafe
    (Renaming.lift (Renaming.weaken (.tensor [count] (.real .nonneg)))) factor
    (index, Safe.Meaning.meaning (effective weights) read input, input) (index, input)
    (fun boundVar => by cases boundVar <;> rfl)
  change Real.NNReal.mul (Safe.Meaning.meaning (effective weights) read input index)
    (Safe.Meaning.meaning _ factor _) = _
  rw [given, Dialect.Region.meaning_effective weights weightsSafe input index]

/-- The generated categorical mass is the ratio of tilted and effective
weight totals. The classifier quotient includes its zero case. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.meaning_categorical_mass {context : Ctx}
    (count : Nat) (nonzero : NeZero count) (weights : Val context (.tensor [count] (.real .nonneg)))
    (density : Val (.index [count] :: context) (.real .nonneg))
    (weightsSafe : Safe weights Measure.Set.univ) (densitySafe : Safe density Measure.Set.univ)
    (massSafe : Safe (Dialect.Region.categorical count nonzero weights density).1 Measure.Set.univ)
    (input : (environment context).Carrier) :
    Safe.Meaning.meaning (Dialect.Region.categorical count nonzero weights density).1 massSafe
        input =
      Real.NNReal.div
        (Carrier.Lanes.laneTotal count (fun index =>
          Real.NNReal.mul
            (laneWeights count (fun other => Safe.Meaning.meaning weights weightsSafe input other)
              index)
            (Safe.Meaning.meaning density densitySafe (index, input))))
        (Carrier.Lanes.laneTotal count
          (laneWeights count
            (fun other => Safe.Meaning.meaning weights weightsSafe input other))) := by
  letI := nonzero
  have tiltSafe := Dialect.Region.tilt_safe weights density weightsSafe densitySafe
  have lanesSafe := Dialect.Region.effective_safe weights weightsSafe
  refine (Dialect.Region.meaning_quotient
      (Phrase.reduce .sum (.real .nonneg rfl) (Dialect.Region.tilt weights density))
      (Phrase.reduce .sum (.real .nonneg rfl) (effective weights))
      (Safe.reduce _ _ tiltSafe) (Safe.reduce _ _ lanesSafe) massSafe input).trans
    ?_
  rw [Safe.Values.reduce_apply .sum (.real .nonneg rfl) (Dialect.Region.tilt weights density)
      (Safe.reduce _ _ tiltSafe) tiltSafe input,
    Safe.Values.reduce_apply .sum (.real .nonneg rfl)
      (effective weights) (Safe.reduce _ _ lanesSafe) lanesSafe input]
  have tilted :=
    funext (Dialect.Region.meaning_tilt weights density weightsSafe densitySafe tiltSafe input)
  have lanes := funext (Dialect.Region.meaning_effective weights weightsSafe input)
  change Real.NNReal.div
    (Carrier.Base.base.reduce (shape := [count]) .sum (.real .nonneg rfl) (fun index => Safe.Meaning.meaning (Dialect.Region.tilt weights density) tiltSafe input index))
    (Carrier.Base.base.reduce (shape := [count]) .sum (.real .nonneg rfl) (fun index =>
      Safe.Meaning.meaning (effective weights) lanesSafe input index)) = _
  rw [tilted, lanes, reduce_laneTotal count, reduce_laneTotal count]

@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.draw_safe {context : Ctx} (count : Nat)
    (nonzero : NeZero count) (weights : Val context (.tensor [count] (.real .nonneg)))
    {scope : Safe.Region context} (weightsSafe : Safe weights scope) :
    Safe (Dialect.Region.draw count nonzero weights) scope := by
  letI := nonzero
  exact Safe.Meaning.bind_safe _ _ (Safe.prim _ (Safe.argsCons weightsSafe Safe.argsNil))
    (RePPL.Distributions.Categorical.Law.code_safe (Safe.var _))

@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.draw_law {context : Ctx} (count : Nat)
    (nonzero : NeZero count) (weights : Val context (.tensor [count] (.real .nonneg)))
    (weightsSafe : Safe weights Measure.Set.univ)
    (drawSafe : Safe (Dialect.Region.draw count nonzero weights) Measure.Set.univ)
    (input : (environment context).Carrier) :
    Safe.Meaning.meaning (Dialect.Region.draw count nonzero weights) drawSafe input =
      @categoricalValue count nonzero (Safe.Meaning.meaning weights weightsSafe input) := by
  letI := nonzero
  let requirement := Phrase.prim (.require (.positiveTotal [count])) (.argsCons weights .argsNil)
  have requirementSafe : Safe requirement Measure.Set.univ :=
    Safe.prim _ (Safe.argsCons weightsSafe Safe.argsNil)
  have bodySafe := RePPL.Distributions.Categorical.Law.code_safe (region := Measure.Set.univ)
    (Safe.var (Var.head : Var (.tensor [count] (.real .nonneg) :: context) _))
  have checked : Safe.Meaning.meaning requirement requirementSafe input =
      Laws.unit .prob (space (.tensor [count] (.real .nonneg)))
        (Safe.Meaning.meaning weights weightsSafe input) := by
    rw [Safe.Rules.prim_apply _ _ requirementSafe (Safe.argsCons weightsSafe Safe.argsNil),
      Safe.Rules.argsCons_apply _ _ _ weightsSafe Safe.argsNil]
    rfl
  change Safe.Meaning.meaning
    (Phrase.bind requirement (RePPL.Distributions.Categorical.Code.code count (.var .head))) drawSafe input = _
  rw [Safe.Meaning.bind_apply_everywhere requirement _ drawSafe requirementSafe bodySafe input,
    Laws.sequence_apply, checked]
  refine (Laws.pure_bind .prob _ _).trans ?_
  refine (RePPL.Distributions.Categorical.Law.code_law _ (Safe.var _) bodySafe
      (Safe.Meaning.meaning weights weightsSafe input, input)).trans
    ?_
  apply congrArg (categoricalValue count)
  exact (Safe.Values.var_apply .head _ _).trans rfl

@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.draw_reading {context : Ctx} {count : Nat}
    (nonzero : NeZero count) {environment : Carrier.Space.FirstOrderContext context}
    {weights : Val context (.tensor [count] (.real .nonneg))} (pure : Pure weights)
    (reading : Safe.FirstOrder.FirstOrderInterpretation environment
      (Syntax.FirstOrder.index [count]) (Dialect.Region.draw count nonzero weights))
    (input : Env Carrier.Base.base context) :
    reading.kernel input =
      @Carrier.Lanes.laneDraw count nonzero (weights.eval Carrier.Base.base pure input) := by
  letI := nonzero
  let weightsSafe := Safe.of_pure pure Measure.Set.univ
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_apply, FirstOrder.Values.lawMeasure_eq,
    Dialect.Region.draw_law count nonzero weights weightsSafe reading.safe]
  refine (categoricalValue_toGiry count _).trans ?_
  exact congrArg (Carrier.Lanes.laneDraw count)
    (Safe.FirstOrder.toAtomic_meaning_ofAtomic environment
      (Syntax.FirstOrder.tensor [count] (Syntax.FirstOrder.real .nonneg)) weights pure weightsSafe
      input)

/-- A categorical source answers its tilted law on every caller region.
The supported syntax supplies safety on fallback lanes, including zero mass. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.answers_categorical_weights {context : Ctx}
    (count : Nat) (nonzero : NeZero count) (weights : Val context (.tensor [count] (.real .nonneg)))
    (density : Val (.index [count] :: context) (.real .nonneg))
    (weightsAllowed : Dialect.Region.suspends weights = false)
    (densityAllowed : Dialect.Region.suspends density = false) :
    Dialect.Region.Answers
      (@RePPL.Distributions.Categorical.Code.code context count nonzero weights) density
      (Dialect.Region.categorical count nonzero weights density) := by
  letI := nonzero
  have weightsSafe := Dialect.Region.value_safe weights weightsAllowed Measure.Set.univ
  have densitySafe := Dialect.Region.value_safe density densityAllowed Measure.Set.univ
  have densityExtended := Dialect.Region.value_safe density densityAllowed
    (Safe.Region.extend (Measure.Set.univ : Safe.Region context) (.index [count]))
  have generated :=
    Dialect.Region.categorical_supported count nonzero weights density weightsAllowed densityAllowed
  have massSafe := Dialect.Region.value_safe
    (Dialect.Region.categorical count nonzero weights density).1 generated.1 Measure.Set.univ
  have samplerSafe := Dialect.Region.code_safe
    (Dialect.Region.categorical count nonzero weights density).2 generated.2 Measure.Set.univ
  have sourceSafe : Safe (RePPL.Distributions.Categorical.Code.code count weights)
      Measure.Set.univ := RePPL.Distributions.Categorical.Law.code_safe weightsSafe
  refine Dialect.Region.Answers.of_everywhere _ _ _ sourceSafe densityExtended massSafe samplerSafe
    fun input => ?_
  have tiltSafe := Dialect.Region.tilt_safe weights density weightsSafe densitySafe
  let read : Shape.Index [count] → Real.NNReal := fun other =>
    Safe.Meaning.meaning weights weightsSafe input other
  let weigh : Shape.Index [count] → Real.NNReal := fun other =>
    Safe.Meaning.meaning density densitySafe (other, input)
  have tilted :=
    funext (Dialect.Region.meaning_tilt weights density weightsSafe densitySafe tiltSafe input)
  have mass := Dialect.Region.meaning_categorical_mass count nonzero weights density weightsSafe
    densitySafe massSafe input
  have sourceRead : Safe.Meaning.meaning (RePPL.Distributions.Categorical.Code.code count weights)
        sourceSafe input =
      categoricalValue count (Safe.Meaning.meaning weights weightsSafe input) := by
    exact RePPL.Distributions.Categorical.Law.code_law weights weightsSafe sourceSafe input
  have samplerRead : Safe.Meaning.meaning
        (Dialect.Region.categorical count nonzero weights density).2 samplerSafe input =
      categoricalValue count
        (Safe.Meaning.meaning (Dialect.Region.tilt weights density) tiltSafe input) :=
    Dialect.Region.draw_law count nonzero (Dialect.Region.tilt weights density) tiltSafe samplerSafe
      input
  let densityAtInput := Dialect.Region.densityAt density Measure.Set.univ densityExtended
    (Safe.Region.everywhere context input)
  have densityValues : (fun index => densityAtInput index) =
      fun index => Real.ENNReal.finite (weigh index) := by
    funext index
    exact congrArg Real.ENNReal.finite
      (Safe.Meaning.meaningOn_eq_meaning density densitySafe densityExtended
        (Safe.Region.extendMap (Measure.Set.univ : Safe.Region context) (.index [count])
          (index, Safe.Region.everywhere context input)))
  apply SFinite.Law.ext
  rw [SFinite.weight_val, SFinite.scale_val, sourceRead, samplerRead,
    Dialect.Region.embed_categorical, Dialect.Region.embed_categorical, mass]
  refine (Measure.Measure.map_withDensity _ _ (Dialect.Region.lanes_measurable count)
      (SFinite.weight_measurable densityAtInput)).symm.trans
    (Eq.trans ?_ (Measure.Measure.map_smul _ _ _ (Dialect.Region.lanes_measurable count)))
  apply congrArg
    (fun law => Measure.Measure.map law (fun lane => lane) (Dialect.Region.lanes_measurable count))
  change (Carrier.Lanes.laneDraw count read).withDensity (fun index => densityAtInput index) = _
  refine (congrArg (fun values => (Carrier.Lanes.laneDraw count read).withDensity values)
      densityValues).trans
    ?_
  exact (Dialect.Region.withDensity_laneDraw count read weigh).trans (congrArg
    (fun tensor => Measure.Measure.smul _ (Carrier.Lanes.laneDraw count tensor)) tilted.symm)

end RePPL.Choir.Region
