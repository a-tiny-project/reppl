import RePPL.Distributions.Gamma.Code
import RePPL.Distributions.Categorical.Law
import RePPL.Ch.HigherOrder.Conservativity
import RePPL.Ch.HigherOrder.RecurKernel
import Problib.Analysis.Gamma.Cheng
import Problib.Analysis.Gamma.Rate
import Problib.Analysis.Gamma.Boost
import RePPL.Ch.Semantics.Build
import RePPL.Ch.Semantics.Loop
import RePPL.Ag.Continuous.Registry

/-! # The law of the Gamma sampler

Cheng's attempt draws two uniforms, guards `u > 0`, and runs the test
(`attempt_kernel`). Its accepted mass at a region is Problib's Cheng integral
(`attempt_accepted`), which is positive at every shape (`attempt_accepts`), so
the loop is a probability kernel. At shape at least one, the normalized
accepted mass is the Gamma law at rate one (`standard_law`).

The sampler branches on `shape < 1`. At shape at least one it divides Cheng's
draw by the rate (`direct_kernel`, through Problib's `law_map_div`). Below shape
one it draws at `shape + 1` and multiplies by `exp(log(1 - u)/shape)`
(`boost_kernel`, through Problib's `boost_rate_law`). Every interpretation of
`gamma` therefore draws the Gamma law at every shape and rate
(`gamma_kernel_raw`), and its meaning is the law-native `value`
(`gamma_law`). `gammaMeaning` builds the interpretation from the loop's
meaning read through each call's substitution.

A call `gamma shape rate` substitutes its arguments (`callSubstitution`). Its
first-order kernel is the Gamma law at the arguments' values
(`gamma_kernel`).
-/

set_option autoImplicit false
namespace RePPL.Distributions.Gamma
open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Ch.HigherOrder (interpret Interpretable uniformLaw FirstOrderInterpretation)
open Problib Problib.Measure Problib.Measure.Real Problib.Real

theorem shapeEnvironment : FirstOrderContext [.positive] := ⟨.positive, True.intro⟩

theorem drawEnvironment : FirstOrderContext [.unitInterval, .positive] :=
  ⟨.unitInterval, .positive, True.intro⟩

theorem pairEnvironment : FirstOrderContext [.unitInterval, .unitInterval, .positive] :=
  ⟨.unitInterval, .unitInterval, .positive, True.intro⟩

theorem innerEnvironment : FirstOrderContext [.unit, .unitInterval, .unitInterval, .positive] :=
  ⟨.unit, .unitInterval, .unitInterval, .positive, True.intro⟩

open Problib.Real.Construction.Dedekind in
/-- Cheng's decision at a shape and two draws, as the test block computes it. -/
noncomputable def decision (shape : base.positive) (first second : base.unitInterval) :
    Unit ⊕ base.positive :=
  let head := realFunction .log first.val
  let tail := realFunction .log (sub (selection.ofRat 1) first.val)
  let coin := realFunction .log (sub (selection.ofRat 1) second.val)
  let two := realFunction .log (selection.ofRat 2)
  let offset := div (sub head tail) (base.positiveSqrt shape).val
  let point := base.positiveMul shape (base.expPositive offset)
  match base.realLt (sub (add (sub shape.val (mul (selection.ofRat 2) two))
      (mul (add shape.val (base.positiveSqrt shape).val) offset)) point.val)
      (add (mul (selection.ofRat 2) head) coin) with
  | true => Sum.inl ()
  | false => Sum.inr point

theorem test_kernel (i : FirstOrderInterpretation innerEnvironment (.sum .unit .positive) test)
    (ρ : Env base [.unit, .unitInterval, .unitInterval, .positive]) :
    i.kernel ρ = Measure.dirac _ (decision ρ.2.2.2.1 ρ.2.2.1 ρ.2.1) := by
  refine (FirstOrderInterpretation.kernel_bind_apply FirstOrder.real i ρ).trans ?_
  rw [FirstOrderInterpretation.kernel_realFn_apply _ rfl ρ, Measure.dirac_bind, Measure.Kernel.precomp_apply]
  refine (FirstOrderInterpretation.kernel_bind_apply FirstOrder.real _ _).trans ?_
  rw [FirstOrderInterpretation.kernel_realFn_apply _ rfl _, Measure.dirac_bind, Measure.Kernel.precomp_apply]
  refine (FirstOrderInterpretation.kernel_bind_apply FirstOrder.real _ _).trans ?_
  rw [FirstOrderInterpretation.kernel_realFn_apply _ rfl _, Measure.dirac_bind, Measure.Kernel.precomp_apply]
  refine (FirstOrderInterpretation.kernel_bind_apply FirstOrder.real _ _).trans ?_
  rw [FirstOrderInterpretation.kernel_realFn_apply _ rfl _, Measure.dirac_bind, Measure.Kernel.precomp_apply]
  refine (FirstOrderInterpretation.kernel_bind_apply FirstOrder.real _ _).trans ?_
  rw [FirstOrderInterpretation.kernel_ret_eval rfl _ _, Measure.dirac_bind, Measure.Kernel.precomp_apply]
  refine (FirstOrderInterpretation.kernel_bind_apply FirstOrder.positive _ _).trans ?_
  rw [FirstOrderInterpretation.kernel_ret_eval rfl _ _, Measure.dirac_bind, Measure.Kernel.precomp_apply]
  rw [FirstOrderInterpretation.kernel_ret_eval rfl _ _]
  congr 1
  obtain ⟨inside, v, u, shape, rest⟩ := ρ
  simp only [Phrase.eval, decision, Var.get, BinaryOp.eval, UnaryOp.eval]
  split <;> split <;> first
    | rfl
    | (exfalso; rename_i one two; exact Bool.noConfusion (one.symm.trans two))
    | (exfalso; rename_i _ one _ two; exact Bool.noConfusion (one.symm.trans two))

open Problib.Real.Construction.Dedekind in
/-- One attempt's outcome: the guard, then Cheng's decision. -/
noncomputable def outcome (shape : base.positive) (first second : base.unitInterval) :
    Unit ⊕ base.positive :=
  match base.realLt (selection.ofRat 0) first.val with
  | true => decision shape first second
  | false => Sum.inl ()

/-- One attempt draws two uniforms and reports its outcome. -/
theorem attempt_kernel (a : FirstOrderInterpretation shapeEnvironment (.sum .unit .positive) attempt)
    (shape : base.positive) {set : Set (Unit ⊕ base.positive)}
    (measurable : (FirstOrder.sum .unit .positive).space.Measurable set) :
    a.kernel (shape, ()) set = lintegral uniform01 (fun first => lintegral uniform01
      (fun second => Measure.dirac (FirstOrder.sum .unit .positive).space
        (outcome shape first second) set)) := by
  refine (congrArg (fun measure : Measure _ => measure set)
    (FirstOrderInterpretation.kernel_bind_apply FirstOrder.unitInterval a (shape, ()))).trans ?_
  rw [FirstOrderInterpretation.kernel_uniform_apply, Measure.bind_apply _ _ measurable]
  congr 1
  funext first
  rw [Measure.Kernel.precomp_apply]
  refine (congrArg (fun measure : Measure _ => measure set)
    (FirstOrderInterpretation.kernel_bind_apply FirstOrder.unitInterval _ _)).trans ?_
  rw [FirstOrderInterpretation.kernel_uniform_apply, Measure.bind_apply _ _ measurable]
  congr 1
  funext second
  rw [Measure.Kernel.precomp_apply]
  have left : FirstOrderInterpretation innerEnvironment (.sum .unit .positive)
      (Code.ret (Val.inl Val.unit)) := ⟨a.interpretable.2.2.2.1⟩
  have right : FirstOrderInterpretation innerEnvironment (.sum .unit .positive) test :=
    ⟨a.interpretable.2.2.2.2⟩
  rw [FirstOrderInterpretation.kernel_sumCases_apply FirstOrder.unit FirstOrder.unit _ left right rfl]
  unfold outcome
  simp only [gate, Phrase.eval, Var.get, BinaryOp.eval, UnaryOp.eval]
  split <;> split
  · rw [Sum.elim_inr, test_kernel]
  · rename_i one _ two; exact Bool.noConfusion (one.symm.trans two)
  · rename_i one _ two; exact Bool.noConfusion (two.symm.trans one)
  · rw [Sum.elim_inl, FirstOrderInterpretation.kernel_ret_eval rfl]
    rfl

/-- The proposal's index, `√a`. -/
noncomputable abbrev index (shape : base.positive) : Carrier := (base.positiveSqrt shape).val

theorem realLt_true {left right : Carrier} :
    base.realLt left right = true ↔ Construction.Dedekind.lt left right :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

theorem realLt_false {left right : Carrier} :
    base.realLt left right = false ↔ ¬Construction.Dedekind.lt left right :=
  @decide_eq_false_iff_not _ (Classical.propDecidable _)

open Problib.Real.Construction.Dedekind in
/-- The attempt accepts into `region` exactly where Cheng's test passes and
the proposal lies in `region`. -/
theorem outcome_accepts (shape : base.positive) (first second : base.unitInterval)
    (region : Set base.positive) :
    Set.image Sum.inr region (outcome shape first second) ↔
      Analysis.Gamma.Cheng.accepts shape.val (index shape) first.val second.val ∧
        Set.image Subtype.val region
          (Analysis.Gamma.Cheng.proposal shape.val (index shape) first.val) := by
  unfold outcome
  cases gateValue : base.realLt (selection.ofRat 0) first.val with
  | false =>
    simp only
    have notPositive : ¬lt zero first.val := by
      rw [← ofRat_zero]; exact realLt_false.mp gateValue
    constructor
    · rintro ⟨_, _, equal⟩; cases equal
    · rintro ⟨⟨positive, _⟩, _⟩; exact absurd positive notPositive
  | true =>
    simp only
    have positive : lt zero first.val := by
      rw [← ofRat_zero]; exact realLt_true.mp gateValue
    unfold decision
    simp only [ofRat_one]
    cases testValue : base.realLt _ _ with
    | true =>
      simp only
      constructor
      · rintro ⟨_, _, equal⟩; cases equal
      · rintro ⟨⟨_, test⟩, _⟩
        exact absurd test (not_le_of_lt (realLt_true.mp testValue))
    | false =>
      simp only
      have test := realLt_false.mp testValue
      constructor
      · rintro ⟨point, member, equal⟩
        exact ⟨⟨positive, not_lt_iff_le.mp test⟩, point, member,
          congrArg Subtype.val (Sum.inr.inj equal)⟩
      · rintro ⟨_, point, member, equal⟩
        refine ⟨point, member, congrArg Sum.inr (Subtype.ext equal)⟩


/-- The accepted part of one attempt is Cheng's accepted mass, with the
region read on the line. -/
theorem attempt_accepted (a : FirstOrderInterpretation shapeEnvironment (.sum .unit .positive) attempt)
    (shape : base.positive) {region : Set base.positive}
    (measurable : FirstOrder.positive.space.Measurable region) :
    Measure.Kernel.accepted a.kernel (shape, ()) region =
      lintegral restrictedUnit (Analysis.Gamma.Cheng.accepted shape.val (index shape)
        (Set.image Subtype.val region)) := by
  have lineMeasurable : borel.Measurable (Set.image Subtype.val region) :=
    inclusion.image_measurable region measurable
  have sumMeasurable : (FirstOrder.sum .unit .positive).space.Measurable
      (Set.image Sum.inr region) :=
    (MeasurableEmbedding.inr (Space.discrete Unit) FirstOrder.positive.space).image_measurable
      region measurable
  unfold Measure.Kernel.accepted
  rw [Measure.Kernel.comap_apply, Measure.comap_apply _ _ measurable]
  change a.kernel (shape, ()) (Set.image Sum.inr region) = _
  rw [attempt_kernel a shape sumMeasurable, ← uniform01_map_unitInclusion,
    lintegral_map _ _ unitInclusion_measurable
      (Analysis.Gamma.Cheng.accepted_measurable _ _ lineMeasurable)]
  congr 1
  funext first
  let accepting : Set Carrier := fun second =>
    Analysis.Gamma.Cheng.accepts shape.val (index shape) first.val second ∧
      Set.image Subtype.val region (Analysis.Gamma.Cheng.proposal shape.val (index shape) first.val)
  have pointwise : (fun second => Measure.dirac (FirstOrder.sum .unit .positive).space
      (outcome shape first second) (Set.image Sum.inr region)) =
      ennrealIndicator (Set.preimage unitInclusion accepting) (fun _ => ENNReal.one) := by
    classical
    funext second
    rw [Measure.dirac_apply _ _ sumMeasurable]
    by_cases member : Set.image Sum.inr region (outcome shape first second)
    · rw [ite_eq_left member, ennrealIndicator_of_mem (region := Set.preimage unitInclusion accepting)
        ((outcome_accepts _ _ _ _).mp member)]
    · rw [ite_eq_right member, ennrealIndicator_of_not_mem
        (region := Set.preimage unitInclusion accepting)
        (fun accepted => member ((outcome_accepts _ _ _ _).mpr accepted))]
  have acceptingMeasurable : borel.Measurable accepting :=
    Analysis.Gamma.Cheng.accepts_measurable shape.val (index shape) first.val
      (Set.image Subtype.val region)
  refine (congrArg (lintegral uniform01) pointwise).trans ?_
  rw [lintegral_indicator _ _ (unitInclusion_measurable acceptingMeasurable), lintegral_const,
    ENNReal.one_mul, Measure.restrict_apply_univ,
    ← Measure.map_apply _ _ unitInclusion_measurable acceptingMeasurable, uniform01_map_unitInclusion]
  rfl

/-- The attempt's kernel meaning, built by the reflected fold. -/
@[trust_claim] noncomputable def attemptMeaning : Interpretation shapeEnvironment (.sum .unit .positive) attempt :=
  Interpretation.built _ _ attempt (by repeat constructor)

@[trust_claim] theorem attempt_admitted : attempt.admitted = true := rfl

theorem attempt_retryAccepted (shape : base.positive) {region : Set base.positive}
    (measurable : FirstOrder.positive.space.Measurable region) :
    Interpretation.retryAccepted .positive attemptMeaning (shape, ()) region =
      lintegral restrictedUnit
        (Analysis.Gamma.Cheng.accepted shape.val (index shape) (Set.image Subtype.val region)) := by
  show Measure.Kernel.accepted attemptMeaning.meaning.kernel (shape, ()) region = _
  rw [← FirstOrderInterpretation.kernel_ofInterpretation attemptMeaning]
  exact attempt_accepted _ shape measurable

open Problib.Real.Construction.Dedekind in
theorem proposal_positive (shape : base.positive) (first : Carrier) :
    lt zero (Analysis.Gamma.Cheng.proposal shape.val (index shape) first) :=
  mul_positive shape.property (Analysis.exp_positive _)

theorem accepted_positive_image (shape : base.positive) :
    Analysis.Gamma.Cheng.accepted shape.val (index shape) (Set.image Subtype.val (Set.univ : Set base.positive)) =
      Analysis.Gamma.Cheng.accepted shape.val (index shape) Set.univ := by
  funext first
  unfold Analysis.Gamma.Cheng.accepted
  congr 1
  funext second
  apply propext
  refine ⟨fun member => ⟨member.1, True.intro⟩, fun member => ⟨member.1, ?_⟩⟩
  exact ⟨⟨_, proposal_positive shape first⟩, True.intro, rfl⟩

/-- The attempt accepts with positive mass at every shape. -/
@[trust_claim] theorem attempt_accepts : Interpretation.LoopAccepts .positive attemptMeaning := by
  intro ⟨shape, rest⟩
  cases rest
  rw [attempt_retryAccepted shape FirstOrder.positive.space.univ, accepted_positive_image]
  exact Analysis.Gamma.Cheng.acceptance_positive _ _

/-- The attempt accepts with positive mass on the law side too, at every law
interpretation of it: its kernel is the kernel interpretation's
(`kernel_ofInterpretation`), whose acceptance `attempt_accepts` proves. -/
@[trust_claim] theorem attempt_lawAccepts
    (a : FirstOrderInterpretation shapeEnvironment (.sum .unit .positive) attempt) :
    FirstOrderInterpretation.LoopAccepts (o := .positive) a := by
  intro ρ
  show Real.ENNReal.lt _ (Kernel.accepted
    (FirstOrderInterpretation.ofInterpretation attemptMeaning).kernel ρ Set.univ)
  rw [FirstOrderInterpretation.kernel_ofInterpretation]
  exact attempt_accepts ρ

/-- Cheng's loop: the attempt retried until it accepts. -/
@[trust_claim] noncomputable def standardMeaning : Interpretation shapeEnvironment .positive standard :=
  Interpretation.loop .positive attemptMeaning attempt_admitted attempt_accepts

open Problib.Real.Construction.Dedekind in
theorem index_square (shape : base.positive) : mul (index shape) (index shape) = shape.val := by
  have square := congrArg NNReal.toReal (Analysis.sqrt_square (NNReal.ofReal shape.val))
  rw [NNReal.toReal_mul, NNReal.toReal_ofReal shape.property.1] at square
  exact square

open Problib.Real.Construction.Dedekind in
theorem one_le_index {shape : base.positive} (one_le : le one shape.val) : le one (index shape) := by
  have nonnegative : le zero (index shape) := (base.positiveSqrt shape).property.1
  apply not_lt_iff_le.mp
  intro below
  have product := mul_le_mul_nonnegative_left (le_of_lt below) nonnegative
  rw [mul_one, index_square] at product
  exact not_le_of_lt below (le_trans one_le product)

open Problib.Real.Construction.Dedekind in
theorem positive_image_univ :
    Set.image Subtype.val (Set.univ : Set base.positive) = Ioi zero := by
  funext value
  apply propext
  refine ⟨fun ⟨point, _, equal⟩ => equal ▸ point.property, fun positive => ?_⟩
  exact ⟨⟨value, positive⟩, True.intro, rfl⟩

/-- The Gamma law at a shape and rate one, on the positive reals. -/
noncomputable def standardLaw (shape : base.positive) : Measure FirstOrder.positive.space :=
  (Analysis.Gamma.law shape.val Construction.Dedekind.one).comap inclusion

open Problib.Real.Construction.Dedekind in
/-- At shape at least one, Cheng's loop draws the Gamma law at rate one. -/
@[trust_claim] theorem standard_law (shape : base.positive) (one_le : le one shape.val) :
    standardMeaning.meaning.kernel (shape, ()) = standardLaw shape := by
  have accepts := attempt_accepts (shape, ())
  have normalized := Measure.Kernel.loop_retry_eq_normalize
    (Interpretation.retryWeight .positive attemptMeaning)
    (Interpretation.retryWeight_measurable .positive attemptMeaning)
    (Interpretation.retryAccepted .positive attemptMeaning)
    (Interpretation.retry_conservative .positive attemptMeaning) (shape, ()) accepts
  refine (Interpretation.loopKernel_eq .positive attemptMeaning attempt_admitted attempt_accepts
    (shape, ()) accepts).trans (normalized.trans ?_)
  apply Measure.normalize_eq_of_smul_eq
  apply Measure.ext
  intro region measurable
  rw [Measure.smul_apply_measurable _ _ measurable, standardLaw, Measure.comap_apply _ _ measurable,
    attempt_retryAccepted shape FirstOrder.positive.space.univ, attempt_retryAccepted shape measurable]
  show ENNReal.mul _ (Analysis.Gamma.law shape.val one (Set.image Subtype.val region)) = _
  have lineMeasurable : borel.Measurable (Set.image Subtype.val region) :=
    inclusion.image_measurable region measurable
  have univMeasurable : borel.Measurable (Set.image Subtype.val (Set.univ : Set base.positive)) :=
    inclusion.image_measurable _ FirstOrder.positive.space.univ
  rw [Analysis.Gamma.Cheng.accepted_integral (index_square shape) (one_le_index one_le) lineMeasurable,
    Analysis.Gamma.Cheng.accepted_integral (index_square shape) (one_le_index one_le) univMeasurable,
    positive_image_univ, Analysis.Gamma.law_positive shape.property one_positive, ENNReal.mul_one]


theorem branchEnvironment : FirstOrderContext [.unit, .positive, .positive] :=
  ⟨.unit, .positive, .positive, True.intro⟩

open Problib.Real.Construction.Dedekind in
/-- Every interpretation of the loop has its kernel. -/
theorem standard_kernel (s : FirstOrderInterpretation shapeEnvironment .positive standard)
    (shape : base.positive) (one_le : le one shape.val) : s.kernel (shape, ()) = standardLaw shape := by
  show (FirstOrderInterpretation.ofInterpretation standardMeaning).kernel (shape, ()) = _
  rw [FirstOrderInterpretation.kernel_ofInterpretation]
  exact standard_law shape one_le

/-- The source of a call `standard argument`: its entries are pure where the
argument is. -/
theorem call_pure {context : Ctx} {argument : context ⊢ ℝ>0} (pure : Pure argument) :
    ∀ {ty : Ty} (boundVar : Var [.positive] ty),
      Pure ((Substitution.comp (Substitution.lift Surface.closedSubstitution)
        (Substitution.single argument)) boundVar)
  | _, .head => pure

open Problib.Real.Construction.Dedekind in
/-- Every interpretation of the loop has its kernel, at every input of shape at
least one. -/
theorem standard_kernel_at (s : FirstOrderInterpretation shapeEnvironment .positive standard)
    (input : Env base [.positive]) (one_le : le one input.1.val) :
    s.kernel input = standardLaw input.1 := by
  obtain ⟨shape, ⟨⟩⟩ := input
  exact standard_kernel s shape one_le

open Problib.Real.Construction.Dedekind in
/-- The call at shape at least one draws Cheng's law at the shape. -/
theorem directCall_kernel (c : FirstOrderInterpretation branchEnvironment .positive directCall)
    (rate shape : base.positive) (one_le : le one shape.val) :
    c.kernel ((), (rate, (shape, ()))) = standardLaw shape := by
  have call := FirstOrderInterpretation.kernel_subst_apply (p := standard)
    (substitution := Substitution.comp (Substitution.lift Surface.closedSubstitution)
      (Substitution.single (Val.var (.tail (.tail .head))))) c
    (FirstOrderInterpretation.ofInterpretation standardMeaning)
    (call_pure (argument := Val.var (.tail (.tail .head))) rfl) ((), (rate, (shape, ())))
  refine call.trans ?_
  exact standard_kernel_at _ _ one_le

open Problib.Real.Construction.Dedekind in
/-- The boosted call draws Cheng's law at the shape plus one. -/
theorem boostCall_kernel (c : FirstOrderInterpretation branchEnvironment .positive boostCall)
    (rate shape : base.positive) :
    c.kernel ((), (rate, (shape, ()))) =
      (Analysis.Gamma.law (add shape.val (selection.ofRat 1)) one).comap inclusion := by
  have call := FirstOrderInterpretation.kernel_subst_apply (p := standard)
    (substitution := Substitution.comp (Substitution.lift Surface.closedSubstitution)
      (Substitution.single ((Val.var (.tail (.tail .head))).positiveAdd
        (Val.positive (Surface.positiveRat 1 (by decide)))))) c
    (FirstOrderInterpretation.ofInterpretation standardMeaning)
    (call_pure (argument := (Val.var (.tail (.tail .head))).positiveAdd
      (Val.positive (Surface.positiveRat 1 (by decide)))) rfl) ((), (rate, (shape, ())))
  refine call.trans ?_
  refine standard_kernel_at _ _ ?_
  show le one (add shape.val (selection.ofRat 1))
  rw [ofRat_one]
  have := shape.property.1
  real_grind

open Problib.Real.Construction.Dedekind in
theorem direct_kernel (d : FirstOrderInterpretation branchEnvironment .positive direct)
    (rate shape : base.positive) (one_le : le one shape.val) :
    (d.kernel ((), (rate, (shape, ())))).map inclusion.function inclusion.measurable =
      Analysis.Gamma.law shape.val rate.val := by
  have divide : Measure.MeasurableMap FirstOrder.positive.space FirstOrder.positive.space
      (fun point => base.positiveDiv point rate) :=
    positiveDiv_measurable (Measure.MeasurableMap.identity _) (Measure.MeasurableMap.constant _ _ rate)
  have bound := FirstOrderInterpretation.kernel_bind_apply FirstOrder.positive d ((), (rate, (shape, ())))
  rw [directCall_kernel _ rate shape one_le] at bound
  refine Eq.trans (congrArg (fun measure => Measure.map measure inclusion.function inclusion.measurable)
    (?_ : _ = (standardLaw shape).map (fun point => base.positiveDiv point rate) divide)) ?_
  · refine bound.trans ?_
    rw [← Measure.bind_deterministic]
    congr 1
  have shapePositive := shape.property
  refine (Measure.map_comp _ _ _ _ _).trans ?_
  refine Eq.trans ?_ ((congrArg (fun measure => Measure.map measure (fun value => div value rate.val)
    (Analysis.Gamma.div_rate_measurable rate.val))
    (Analysis.Gamma.law_comap_map shapePositive one_positive)).trans
    (Analysis.Gamma.law_map_div shapePositive rate.property))
  exact (Measure.map_comp (standardLaw shape) inclusion.function (fun value => div value rate.val)
    inclusion.measurable (Analysis.Gamma.div_rate_measurable rate.val)).symm

/-- The chance that boosting a Gamma draw `point` and dividing by the rate
lands in the region. -/
noncomputable def boostSection (shape rate : base.positive) (region : Set Carrier)
    (point : Carrier) : ENNReal :=
  restrictedUnit (Set.preimage
    (fun second => Construction.Dedekind.div (Analysis.Gamma.Boost.boost shape.val point second) rate.val)
    region)

open Problib.Real.Construction.Dedekind in
theorem boost_kernel (b : FirstOrderInterpretation branchEnvironment .positive boost)
    (rate shape : base.positive) :
    (b.kernel ((), (rate, (shape, ())))).map inclusion.function inclusion.measurable =
      Analysis.Gamma.law shape.val rate.val := by
  have shapePositive := shape.property
  have bound := FirstOrderInterpretation.kernel_bind_apply FirstOrder.positive b ((), (rate, (shape, ())))
  rw [boostCall_kernel _ rate shape] at bound
  apply Measure.ext
  intro region measurable
  rw [Measure.map_apply _ _ _ measurable]
  refine (congrArg (fun measure : Measure FirstOrder.positive.space =>
    measure (Set.preimage inclusion.function region)) bound).trans ?_
  rw [Measure.bind_apply _ _ (inclusion.measurable measurable)]
  refine (congrArg (lintegral _) (funext fun point =>
    (?_ : _ = boostSection shape rate region point.val))).trans ?_
  · rw [Measure.Kernel.precomp_apply]
    refine (congrArg (fun measure : Measure FirstOrder.positive.space =>
      measure (Set.preimage inclusion.function region))
      (FirstOrderInterpretation.kernel_bind_apply FirstOrder.unitInterval _ _)).trans ?_
    rw [FirstOrderInterpretation.kernel_uniform_apply,
      Measure.bind_apply _ _ (inclusion.measurable measurable)]
    let accepting : Set Carrier := Set.preimage
      (fun second => div (Analysis.Gamma.Boost.boost shape.val point.val second) rate.val) region
    have acceptingMeasurable : borel.Measurable accepting :=
      (Measure.MeasurableMap.comp (measurable_div (Analysis.Gamma.Boost.boost_measurable shape.val)
        (Measure.MeasurableMap.constant _ borel rate.val)) (Space.pair_measurable
          (Measure.MeasurableMap.constant borel borel point.val) (Measure.MeasurableMap.identity borel)))
        measurable
    refine (congrArg (lintegral uniform01) (funext fun draw =>
      (?_ : _ = ennrealIndicator (Set.preimage unitInclusion accepting) (fun _ => ENNReal.one) draw))).trans ?_
    · classical
      rw [Measure.Kernel.precomp_apply]
      refine (congrArg (fun measure : Measure FirstOrder.positive.space =>
        measure (Set.preimage inclusion.function region))
        (FirstOrderInterpretation.kernel_bind_apply FirstOrder.real _ _)).trans ?_
      rw [FirstOrderInterpretation.kernel_realFn_apply _ rfl _, Measure.dirac_bind,
        Measure.Kernel.precomp_apply, FirstOrderInterpretation.kernel_ret_eval rfl _ _,
        Measure.dirac_apply _ _ (inclusion.measurable measurable)]
      have same : region (div (mul point.val (Analysis.exp (div (realFunction .log
          (sub (selection.ofRat 1) draw.val)) shape.val))) rate.val) ↔
          Set.preimage unitInclusion accepting draw := by
        show _ ↔ region (div (mul point.val (Analysis.exp (div (Analysis.Logarithm.logIntegral
          (sub one draw.val)) shape.val))) rate.val)
        rw [ofRat_one]
        rfl
      show (if region (div (mul point.val (Analysis.exp (div (realFunction .log
          (sub (selection.ofRat 1) draw.val)) shape.val))) rate.val) then ENNReal.one
        else ENNReal.zero) = _
      by_cases member : region (div (mul point.val (Analysis.exp (div (realFunction .log
          (sub (selection.ofRat 1) draw.val)) shape.val))) rate.val)
      · rw [ite_eq_left member, ennrealIndicator_of_mem (same.mp member)]
      · rw [ite_eq_right member, ennrealIndicator_of_not_mem (fun inside => member (same.mpr inside))]
    rw [lintegral_indicator _ _ (unitInclusion_measurable acceptingMeasurable), lintegral_const,
      ENNReal.one_mul, Measure.restrict_apply_univ,
      ← Measure.map_apply _ _ unitInclusion_measurable acceptingMeasurable, uniform01_map_unitInclusion]
    rfl
  have sectionMeasurable := Analysis.Gamma.Boost.boost_section_measurable shape.val rate.val measurable
  refine (lintegral_map _ _ inclusion.measurable sectionMeasurable).symm.trans ?_
  show lintegral (((Analysis.Gamma.law (add shape.val (selection.ofRat 1)) one).comap inclusion).map
    inclusion.function inclusion.measurable) _ = _
  refine (congrArg (fun measure => lintegral measure _) (Analysis.Gamma.law_comap_map
    (by rw [ofRat_one]; have := one_positive; have := shapePositive; real_grind) one_positive)).trans ?_
  rw [ofRat_one]
  exact Analysis.Gamma.Boost.boost_rate_law shapePositive rate.property measurable

open Problib.Real.Construction.Dedekind in
/-- At every shape and rate, every interpretation of the sampler draws the
Gamma law there, read on the positive reals. -/
@[trust_claim] theorem gamma_kernel_raw (g : FirstOrderInterpretation gammaEnvironment .positive gamma)
    (rate shape : base.positive) :
    g.kernel (rate, (shape, ())) = (Analysis.Gamma.law shape.val rate.val).comap inclusion := by
  let left : FirstOrderInterpretation branchEnvironment .positive direct := ⟨g.interpretable.2.1⟩
  let right : FirstOrderInterpretation branchEnvironment .positive boost := ⟨g.interpretable.2.2⟩
  have cases := FirstOrderInterpretation.kernel_sumCases_apply FirstOrder.unit FirstOrder.unit
    (scrutinee := boosted) (first := direct) (second := boost) g left right rfl (rate, (shape, ()))
  refine cases.trans ?_
  have back : ∀ measure : Measure FirstOrder.positive.space,
      measure.map inclusion.function inclusion.measurable = Analysis.Gamma.law shape.val rate.val →
        measure = (Analysis.Gamma.law shape.val rate.val).comap inclusion := by
    intro measure equal
    rw [← equal, Measure.comap_map]
  apply back
  simp only [boosted, Phrase.eval, Var.get, BinaryOp.eval, UnaryOp.eval]
  split
  · exact boost_kernel right rate shape
  · rename_i below
    have notBelow : ¬lt shape.val (selection.ofRat 1) := realLt_false.mp below
    rw [ofRat_one] at notBelow
    exact direct_kernel left rate shape (not_lt_iff_le.mp notBelow)


/-- The call `standard shape` at the branch context. -/
abbrev directSubstitution : RePPL.Ch.Substitution [.positive] [.unit, .positive, .positive] :=
  Substitution.comp (Substitution.lift Surface.closedSubstitution)
    (Substitution.single (Val.var (.tail (.tail .head))))

/-- The call `standard (shape + 1)` at the branch context. -/
abbrev boostSubstitution : RePPL.Ch.Substitution [.positive] [.unit, .positive, .positive] :=
  Substitution.comp (Substitution.lift Surface.closedSubstitution)
    (Substitution.single ((Val.var (.tail (.tail .head))).positiveAdd
      (Val.positive (Surface.positiveRat 1 (by decide)))))

theorem directSubstitution_measurable :
    MeasurableSubstitution shapeEnvironment branchEnvironment directSubstitution :=
  (MeasurableSubstitution.build? shapeEnvironment branchEnvironment directSubstitution).reconstruct
    ⟨(ValueEvidence.build? branchEnvironment .positive (Val.var (.tail (.tail .head)))).reconstruct
      (by repeat constructor), by repeat constructor⟩

theorem boostSubstitution_measurable :
    MeasurableSubstitution shapeEnvironment branchEnvironment boostSubstitution :=
  (MeasurableSubstitution.build? shapeEnvironment branchEnvironment boostSubstitution).reconstruct
    ⟨(ValueEvidence.build? branchEnvironment .positive ((Val.var (.tail (.tail .head))).positiveAdd
      (Val.positive (Surface.positiveRat 1 (by decide))))).reconstruct
      (by repeat constructor), by repeat constructor⟩

/-- The sampler's interpretation: the branch, each arm's call to Cheng's loop
read through its substitution, and the loop-free tails. -/
@[trust_claim] noncomputable def gammaMeaning : Interpretation gammaEnvironment .positive gamma :=
  let branch := (ValueEvidence.build? gammaEnvironment (.sum .unit .unit) boosted).reconstruct
    (by repeat constructor)
  Interpretation.sumCases .unit .unit boosted (pure := branch.pure) branch.measurable
    ((standardMeaning.subst branchEnvironment directSubstitution
      directSubstitution_measurable).bind
      (Interpretation.built _ _ directReturn (by repeat constructor)))
    ((standardMeaning.subst branchEnvironment boostSubstitution
      boostSubstitution_measurable).bind
      (Interpretation.built _ _ boostTail (by repeat constructor)))

-- The loop's readiness, registered beside its proofs, so every module that
-- reaches the sampler's law reaches them.
attribute [church] attempt_accepts attempt_lawAccepts attemptMeaning standardMeaning gammaMeaning

/-- A probability law of a first-order type is determined by its measure. -/
private theorem lawMeasure_injective {ty : Ty} (result : FirstOrder ty)
    {first second : QuasiBorel.Probability.Law (HigherOrder.space ty)}
    (equal : HigherOrder.lawMeasure .prob result first = HigherOrder.lawMeasure .prob result second) :
    first = second := by
  have giry : QuasiBorel.Probability.StandardBorel.toGiry result.standardBorel
      (QuasiBorel.Probability.map (HigherOrder.toAtomic result) first) =
        QuasiBorel.Probability.StandardBorel.toGiry result.standardBorel
          (QuasiBorel.Probability.map (HigherOrder.toAtomic result) second) := Subtype.ext equal
  have mapped := congrArg (QuasiBorel.Probability.StandardBorel.ofGiry result.standardBorel) giry
  rw [QuasiBorel.Probability.StandardBorel.ofGiry_toGiry,
    QuasiBorel.Probability.StandardBorel.ofGiry_toGiry] at mapped
  have inverse : QuasiBorel.Hom.comp (HigherOrder.ofAtomic result) (HigherOrder.toAtomic result) =
      QuasiBorel.Hom.identity _ := QuasiBorel.Hom.ext (HigherOrder.ofAtomic_toAtomic result)
  have back := congrArg (QuasiBorel.Probability.map (HigherOrder.ofAtomic result)).toFun mapped
  change (QuasiBorel.Hom.comp (QuasiBorel.Probability.map (HigherOrder.ofAtomic result))
    (QuasiBorel.Probability.map (HigherOrder.toAtomic result))) first =
      (QuasiBorel.Hom.comp (QuasiBorel.Probability.map (HigherOrder.ofAtomic result))
        (QuasiBorel.Probability.map (HigherOrder.toAtomic result))) second at back
  rw [← QuasiBorel.Probability.map_comp, inverse, QuasiBorel.Probability.map_id] at back
  exact back

/-- The sampler has a meaning. -/
@[trust_claim] theorem gamma_interpretable : Interpretable gamma :=
  (FirstOrderInterpretation.ofInterpretation gammaMeaning).interpretable

/-- The sampler's meaning at a shape and rate is the Gamma law there. -/
@[trust_claim] theorem gamma_law (interpretable : Interpretable gamma)
    (input : (HigherOrder.environment [.positive, .positive]).Carrier) :
    interpret gamma interpretable input = value input := by
  apply lawMeasure_injective FirstOrder.positive
  let g : FirstOrderInterpretation gammaEnvironment .positive gamma := ⟨interpretable⟩
  have read := FirstOrderInterpretation.kernel_apply g
    (HigherOrder.toAtomicEnvironment gammaEnvironment input)
  rw [HigherOrder.ofAtomicEnvironment_toAtomicEnvironment] at read
  rw [← read]
  have valueRead : HigherOrder.lawMeasure .prob FirstOrder.positive (value input) =
      kernel (HigherOrder.toAtomicEnvironment gammaEnvironment input) := by
    refine Eq.trans ?_ (value_toGiry input)
    show (QuasiBorel.Probability.StandardBorel.toGiry _
      (QuasiBorel.Probability.map (HigherOrder.toAtomic FirstOrder.positive) (value input))).val = _
    rw [show HigherOrder.toAtomic FirstOrder.positive = QuasiBorel.Hom.identity _ from
      QuasiBorel.Hom.ext fun _ => rfl, QuasiBorel.Probability.map_id]
    rfl
  rw [valueRead]
  generalize HigherOrder.toAtomicEnvironment gammaEnvironment input = point
  obtain ⟨rate, shape, ⟨⟩⟩ := point
  exact gamma_kernel_raw g rate shape

/-! ### Calls -/

section Call

variable {context : Ctx}

/-- The substitution a call `gamma shape rate` elaborates to. -/
abbrev callSubstitution (shape rate : context ⊢ ℝ>0) :
    RePPL.Ch.Substitution [.positive, .positive] context :=
  Substitution.comp (Substitution.lift (Substitution.comp
    (Substitution.lift Surface.closedSubstitution) (Substitution.single shape)))
    (Substitution.single rate)

/-- The shape, weakened past the rate and then given the rate, is the shape. -/
theorem weaken_subst_single (shape rate : context ⊢ ℝ>0) :
    (shape.weaken .positive).subst (Substitution.single rate) = shape := by
  have identity : (Substitution.preRename (Renaming.weaken .positive) (Substitution.single rate) :
      RePPL.Ch.Substitution context context) = @Substitution.id context := by
    funext _ boundVar
    rfl
  rw [Phrase.weaken, Phrase.subst_rename, identity]
  exact Phrase.subst_id shape

/-- Each entry of a call's substitution is pure where the arguments are. -/
theorem callSubstitution_pure {shape rate : context ⊢ ℝ>0} (shapePure : Pure shape)
    (ratePure : Pure rate) :
    ∀ {ty : Ty} (boundVar : Var [.positive, .positive] ty), Pure (callSubstitution shape rate boundVar)
  | _, .head => ratePure
  | _, .tail .head => by
    show Pure ((shape.weaken .positive).subst (Substitution.single rate))
    rw [weaken_subst_single]
    exact shapePure

/-- A call's substitution reads the rate above the shape. -/
theorem callSubstitution_eval {shape rate : context ⊢ ℝ>0} (shapePure : Pure shape)
    (ratePure : Pure rate) (input : Env base context) :
    RePPL.Ch.Substitution.eval base (callSubstitution shape rate)
        (callSubstitution_pure shapePure ratePure) input =
      (rate.eval base ratePure input, (shape.eval base shapePure input, ())) := by
  have same : ∀ {phrase : context ⊢ ℝ>0} (equal : phrase = shape) (pure : Pure phrase),
      phrase.eval base pure input = shape.eval base shapePure input := by
    intro phrase equal pure
    subst equal
    rfl
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  exact same (phrase := (shape.weaken .positive).subst (Substitution.single rate))
    (weaken_subst_single shape rate) _

/-- A call's first-order kernel is the Gamma law at the call's shape and rate. -/
@[trust_claim] theorem gamma_kernel {environment : FirstOrderContext context}
    {shape rate : context ⊢ ℝ>0} (shapePure : Pure shape) (ratePure : Pure rate)
    (meaning : FirstOrderInterpretation environment .positive
      (gamma.subst (callSubstitution shape rate)))
    (input : Env base context) :
    meaning.kernel input =
      kernel (rate.eval base ratePure input, (shape.eval base shapePure input, ())) := by
  let source : FirstOrderInterpretation gammaEnvironment .positive gamma := ⟨gamma_interpretable⟩
  rw [FirstOrderInterpretation.kernel_subst_apply meaning source
    (callSubstitution_pure shapePure ratePure), callSubstitution_eval]
  exact gamma_kernel_raw source _ _

end Call

end RePPL.Distributions.Gamma
