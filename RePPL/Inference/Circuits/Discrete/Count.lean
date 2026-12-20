module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Circuits.Discrete.Compile
public import RePPL.Inference.Circuits.Discrete.Scan
public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Distributions.Categorical.Call
public import RePPL.Ch.Meaning.Measurable.Evidence
public import Probability.Measure.Kernel.Measurable
public import Probability.Measure.Integral.Lebesgue.Transport
public import Probability.Measure.Integral.Lebesgue.Measure
import Probability.Inference.Necessity.Sequential
import RePPL.Ch.Syntax.Notation
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Circuits.Discrete.Count

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference.KnowledgeCompilation
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space

/-! The fragment's Church meaning is a measure on the tuples of Booleans and
finite values it returns. Its integral is the finite sum the grammar computes, and each value's
mass is the weighted count of its accepting circuit operation. An accepted certificate's
diagram counts are those masses, so the fragment's expectations follow from
the certificate with no premise. The trace is the assignment of the circuit's
inputs, which derivation introduces. The Church program keeps its measure
semantics. -/

/-- Every fragment is safe everywhere, at every first-order reading of its
environment: each of its forms is a safe reading's constructor. -/
@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Fragment.Within.reading
    {depth : Nat} {context : Ctx} {grade : Grade} {ty : Ty} {source : Code context grade ty}
    (fragment : Fragment.Within depth source)
    (environment : FirstOrderContext context) (result : FirstOrder ty) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result source := by
  induction fragment with
  | ret output => exact Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret output.pure
  | @flip _ _ threshold expression =>
      exact Meaning.Safe.FirstOrder.FirstOrderInterpretation.bind (a := .real .unitInterval)
        Meaning.Safe.FirstOrder.FirstOrderInterpretation.uniform
        (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret
          (Bool.and_eq_true_iff.mpr ⟨rfl, expression.pure⟩))
  | bind _ _ firstReading bodyReading =>
      exact (firstReading environment .bool).bind
        (bodyReading (FirstOrderContext.cons .bool environment) result)
  | score weightFragment _ bodyReading =>
      exact (Meaning.Safe.FirstOrder.FirstOrderInterpretation.score weightFragment.pure).bind
        (bodyReading (FirstOrderContext.cons .unit environment) result)
  | branch conditionFragment _ _ leftReading rightReading =>
      exact Meaning.Safe.FirstOrder.FirstOrderInterpretation.sumCases .unit .unit
        (Bool.and_eq_true_iff.mpr ⟨conditionFragment.pure, Bool.and_eq_true_iff.mpr ⟨rfl, rfl⟩⟩)
        (leftReading (FirstOrderContext.cons .unit environment) result)
        (rightReading (FirstOrderContext.cons .unit environment) result)
  | lift _ bodyReading => exact (bodyReading environment result).lift
  | @draw depth context count lanes place weights right ty body table _ bodyReading =>
      exact (@Distributions.Categorical.Call.callInterpretation context count lanes environment
        weights ⟨table.pure,
          Meaning.Measurable.Evidence.valueMeasurable environment _ weights table.pure⟩).bind
        (bodyReading (FirstOrderContext.cons (.index [count]) environment) result)

/-- The integral of a measurable payoff at every first-order reading of a
fragment is the integral the grammar computes. -/
@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Fragment.Within.lintegral_eq
    {depth : Nat} {context : Ctx} {grade : Grade} {ty : Ty} {source : Code context grade ty}
    (fragment : Fragment.Within depth source)
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result source)
    (input : Env base context) (payoff : ty.denote base → ENNReal)
    (measurable : ENNRealMeasurable result.space payoff) :
    lintegral (reading.kernel input) payoff = fragment.integral input payoff := by
  induction fragment with
  | ret output =>
      rw [reading.kernel_ret_eval output.pure input]
      refine (lintegral_dirac _ _ measurable).trans ?_
      rw [output.eval_eq]
      rfl
  | @flip _ _ threshold expression =>
      have pure : Pure (Val.lt .unitInterval (Val.var .head) threshold) :=
        Bool.and_eq_true_iff.mpr ⟨rfl, expression.pure⟩
      have evaluated : (fun draw : base.Refined .unitInterval =>
            (Val.lt .unitInterval (Val.var .head) threshold).eval base pure (draw, input)) =
          unitThreshold (expression.value input) := by
        funext draw
        simp only [phrase_eval, Var.get]
        change base.lt draw.val (threshold.eval base expression.pure (draw, input)).val = _
        rw [expression.eval_eq]
        rfl
      have measurable : MeasurableMap (FirstOrder.real .unitInterval).space result.space
          (fun draw =>
            (Val.lt .unitInterval (Val.var .head) threshold).eval base pure (draw, input)) := by
        exact (congrArg (MeasurableMap (FirstOrder.real .unitInterval).space result.space)
            evaluated).mpr
          (unitThreshold_measurable _)
      rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_ret (.real .unitInterval)
          pure reading (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret pure) input measurable,
        Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_uniform_apply]
      have mapped := Measure.map_congr_function uniform01 measurable
        (unitThreshold_measurable (expression.value input)) evaluated
      exact (congrArg (fun measure => lintegral measure payoff) mapped).trans
        (lintegral_bool _ payoff)
  | @bind depth context left right ty first body firstFragment bodyFragment firstEq bodyEq =>
      let firstReading := firstFragment.reading environment .bool
      let bodyReading := bodyFragment.reading (FirstOrderContext.cons .bool environment) result
      rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply .bool reading
          bodyReading input]
      refine (Measure.lintegral_bind _ _ measurable).trans ?_
      change lintegral (firstReading.kernel input)
        (fun value => lintegral (bodyReading.kernel (value, input)) payoff) = _
      rw [show (fun value => lintegral (bodyReading.kernel (value, input)) payoff) =
          (fun value => bodyFragment.integral (value, input) payoff)
          from funext fun value => bodyEq bodyReading (value, input) payoff measurable]
      exact firstEq firstReading input _ (Probability.Inference.Necessity.Sequential.discrete_ennrealMeasurable _)
  | @score depth context right ty weight body weightFragment bodyFragment bodyEq =>
      let scoreReading : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment .unit
          (.score weight) :=
        Meaning.Safe.FirstOrder.FirstOrderInterpretation.score weightFragment.pure
      let bodyReading := bodyFragment.reading (FirstOrderContext.cons .unit environment) result
      rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply .unit reading
          bodyReading input]
      refine (Measure.lintegral_bind _ _ measurable).trans ?_
      change lintegral (scoreReading.kernel input)
        (fun value => lintegral (bodyReading.kernel (value, input)) payoff) = _
      rw [scoreReading.kernel_score_apply weightFragment.pure input, lintegral_smul_measure,
        show lintegral (Measure.dirac (FirstOrder.space FirstOrder.unit) ())
            (fun value => lintegral (bodyReading.kernel (value, input)) payoff) =
          lintegral (bodyReading.kernel ((), input)) payoff
          from lintegral_dirac _ _ (fun _ => True.intro),
        weightFragment.eval_eq, bodyEq bodyReading ((), input) payoff measurable]
      rfl
  | @branch depth context ty condition left right conditionFragment leftFragment rightFragment leftEq rightEq =>
      have pure : Pure (Val.ite condition (Val.inl Val.unit) (Val.inr Val.unit)) :=
        Bool.and_eq_true_iff.mpr ⟨conditionFragment.pure, Bool.and_eq_true_iff.mpr ⟨rfl, rfl⟩⟩
      let leftReading := leftFragment.reading (FirstOrderContext.cons .unit environment) result
      let rightReading := rightFragment.reading (FirstOrderContext.cons .unit environment) result
      have selected : (Val.ite condition (Val.inl Val.unit) (Val.inr Val.unit)).eval base pure
            input =
          cond (conditionFragment.eval (Fragment.Valuation.of input)) (Sum.inl ())
            (Sum.inr ()) := by
        simp only [phrase_eval, conditionFragment.eval_eq]
        cases conditionFragment.eval (Fragment.Valuation.of input) <;> rfl
      rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_sumCases_apply .unit .unit reading
          leftReading rightReading pure input,
        selected]
      simp only [Fragment.Within.integral]
      cases conditionFragment.eval (Fragment.Valuation.of input)
      · exact rightEq rightReading ((), input) payoff measurable
      · exact leftEq leftReading ((), input) payoff measurable
  | lift body bodyEq =>
      rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_lift_apply]
      exact bodyEq ⟨reading.safe.lift_body⟩ input payoff measurable
  | @draw depth context count lanes place weights right ty body table bodyFragment bodyEq =>
      haveI := lanes
      let bodyReading :=
        bodyFragment.reading (FirstOrderContext.cons (.index [count]) environment) result
      rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply (.index [count])
          reading bodyReading input]
      refine (Measure.lintegral_bind _ _ measurable).trans ?_
      change lintegral ((reading.source (a := .index [count])).kernel input)
        (fun value => lintegral (bodyReading.kernel (value, input)) payoff) = _
      rw [show (fun value => lintegral (bodyReading.kernel (value, input)) payoff) =
          (fun value => bodyFragment.integral (value, input) payoff)
          from funext fun value => bodyEq bodyReading (value, input) payoff measurable,
        Distributions.Categorical.Law.code_reading table.pure reading.source input]
      exact Scan.lintegral_laneDraw count (table.pick (Fragment.Valuation.of input)) _
        (fun lane => by
          rw [table.eval_eq table.pure input]
          rfl) _

/-- The weights of a compiled fragment's inputs in the environment outside it.
Positions past the inputs are never summed. -/
@[trust_claim] noncomputable def _root_.RePPL.Inference.Circuits.Discrete.Compile.Compiled.weights
    {outer : Ctx} (compiled : Compile.Compiled outer) (environment : Env base outer) :
    Weights ENNReal :=
  fun key =>
    ((compiled.inputs[key]?).map (fun input => input.weights environment)).getD
      (ENNReal.one, ENNReal.zero)

/-- The indicator of a Boolean, as a payoff on circuit outputs. -/
noncomputable def indicator (value : Bool) : ENNReal := cond value ENNReal.one ENNReal.zero

/-- The weighted count of the assignments an accepting operation accepts. -/
@[trust_claim] noncomputable def _root_.RePPL.Inference.Circuits.Discrete.Compile.Compiled.count
    {outer : Ctx} (compiled : Compile.Compiled outer) (environment : Env base outer)
    (pattern : List Bool) : ENNReal :=
  orderedSum ENNReal.semiring (compiled.weights environment) (List.range compiled.inputs.size)
    (fun _ => false)
    (fun assignment => indicator (compiled.circuit.evalAt assignment (compiled.accept pattern)))

@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Run.Matches.of_getElem {outer : Ctx}
    (weights : Weights ENNReal) (environment : Env base outer) :
    (inputs : List (Run.Input outer)) →
      (offset : Nat) →
      (∀ index (bound : index < inputs.length),
        weights (offset + index) = inputs[index].weights environment) →
      Run.Matches weights environment offset inputs
  | [], _, _ => True.intro
  | _ :: rest, offset, equal =>
      ⟨by
          have first := equal 0 (by simp)
          rwa [Nat.add_zero, List.getElem_cons_zero] at first, Run.Matches.of_getElem weights
          environment rest (offset + 1) (fun index bound => by
            have shifted := equal (index + 1) (by simp only [List.length_cons]; omega)
            rwa [show offset + (index + 1) = offset + 1 + index by omega,
              List.getElem_cons_succ] at shifted)⟩

@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Fragment.compile_size {outer : Ctx}
    {grade : Grade} {ty : Ty} {source : Code outer grade ty} (fragment : Fragment source) :
    fragment.compile.inputs.size = outer.length + fragment.width := by
  simp [Fragment.compile, fragment.inputs_length]

/-- A compiled fragment's count of each bit pattern is the integral of the
indicator of the values with that pattern. -/
@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Fragment.count_eq {outer : Ctx}
    {grade : Grade} {ty : Ty} {source : Code outer grade ty} (fragment : Fragment source)
    (environment : Env base outer) (pattern : List Bool)
    (length : pattern.length = fragment.shape.width) :
    fragment.compile.count environment pattern =
      fragment.integral environment
        (fun returned => indicator (fragment.shape.bits returned == pattern)) := by
  let boundaries := (List.range outer.length).map (Run.Input.boundary (outer := outer))
  let own := fragment.inputs (Run.Frame.root outer)
  have inputsEq : fragment.compile.inputs = (boundaries ++ own).toArray := rfl
  have boundaryLength : boundaries.length = outer.length := by simp [boundaries]
  have weightAt : ∀ key,
      fragment.compile.weights environment key =
        (((boundaries ++ own)[key]?).map (fun input => input.weights environment)).getD
          (ENNReal.one, ENNReal.zero) := by
    intro key
    simp only [Compile.Compiled.weights, inputsEq, List.getElem?_toArray]
  unfold Compile.Compiled.count
  rw [fragment.compile_size, List.range_eq_range',
    show outer.length + fragment.width = outer.length + fragment.width from rfl,
    ← List.range'_append_1, Nat.zero_add, orderedSum_append, orderedSum_forced ENNReal.semiring _ _
      List.nodup_range' (Run.boundaryTarget outer environment) (fun key member => by
        rw [List.mem_range'_1] at member
        have found : (boundaries ++ own)[key]? = some (Run.Input.boundary key) := by
          rw [List.getElem?_append_left (by rw [boundaryLength]; omega)]
          simp [boundaries, show key < outer.length by omega]
        rw [weightAt, found]
        rfl)]
  rw [orderedSum_congr_outside ENNReal.semiring _ _ _ _
      (fun assignment =>
        cond (fragment.run outer.length (Fragment.Valuation.of environment) assignment).1
          (indicator
            (fragment.shape.bits
                (fragment.run outer.length (Fragment.Valuation.of environment) assignment).2 ==
              pattern))
          ENNReal.zero)
      (fun assignment reachable => by
        have agree : ∀ position,
            position < outer.length →
              assignment position = Run.boundaryTarget outer environment position := by
          intro position below
          rw [reachable position (fun member => by
            rw [List.mem_range'_1] at member
            omega)]
          simp [List.mem_range'_1, below]
        rw [fragment.compile_accept assignment environment agree pattern length]
        cases (fragment.run outer.length (Fragment.Valuation.of environment) assignment).1 <;> rfl)]
  refine Fragment.Within.sum fragment (Run.Frame.root outer) _ outer.length environment ?_ _
    (fun returned => indicator (fragment.shape.bits returned == pattern))
  apply Run.Matches.of_getElem
  intro index bound
  rw [weightAt, List.getElem?_append_right
      (by omega), boundaryLength, show outer.length + index - outer.length = index by omega,
    List.getElem?_eq_getElem bound]
  rfl

/-- The indicator of the values with one value's bit pattern is the indicator
of that value. -/
theorem point_indicator {ty : Ty} (shape : Fragment.Shape ty) (value : ty.denote base) :
    (fun returned => indicator (shape.bits returned == shape.bits value)) =
      ennrealIndicator (Set.singleton value) (fun _ => ENNReal.one) := by
  funext returned
  by_cases same : returned = value
  · subst same
    rw [ennrealIndicator_of_mem (region := Set.singleton returned) rfl, beq_self_eq_true]
    rfl
  · have differ : (shape.bits returned == shape.bits value) = false :=
      Bool.eq_false_iff.mpr fun equal => same (shape.bits_injective _ _ (eq_of_beq equal))
    rw [ennrealIndicator_of_not_mem (region := Set.singleton value) same, differ]
    rfl

/-- Each value's count is its mass at every first-order reading. -/
@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Fragment.count_mass {outer : Ctx}
    {grade : Grade} {ty : Ty} {source : Code outer grade ty} (fragment : Fragment source)
    {environment : FirstOrderContext outer} {result : FirstOrder ty}
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result source)
    (input : Env base outer) (value : ty.denote base) :
    fragment.compile.count input (fragment.shape.bits value) =
      interpretation.kernel input (Set.singleton value) := by
  have singleton := result.singleton_measurable value
  rw [fragment.count_eq input _ (fragment.shape.bits_length value), point_indicator,
    ← fragment.lintegral_eq interpretation input _
      (ENNRealMeasurable.indicator singleton (ENNRealMeasurable.constant _ _)),
    lintegral_indicator _ _ singleton, lintegral_const, ENNReal.one_mul,
    Measure.restrict_apply_univ]

/-- An accepted certificate's count of an accepting operation is the
fragment's count. -/
@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Fragment.certificate_count
    {outer : Ctx} {grade : Grade} {ty : Ty} {source : Code outer grade ty}
    (fragment : Fragment source) {certificate : Compilation}
    (accepted : checkCompilation fragment.compile.circuit certificate = true)
    (input : Env base outer) (pattern : List Bool) :
    certificate.diagram.countAt ENNReal.semiring certificate.order (fragment.compile.weights input)
        indicator (certificate.rootAt (fragment.compile.accept pattern)) =
      fragment.compile.count input pattern := by
  have valid := checkCompilation_valid accepted
  have permutation : certificate.order.Perm (List.range fragment.compile.circuit.variables) :=
    List.isPerm_iff.mp valid.2.1
  have nodup : certificate.order.Nodup := permutation.nodup_iff.mpr List.nodup_range
  have bound := fragment.accept_bound pattern
  rw [weighted_count_sound ENNReal.semiring certificate.diagram certificate.order valid.2.2.1 nodup
      _ indicator _ (certificate.rootAt_bound valid _ bound) (fun _ => false)]
  rw [orderedSum_congr ENNReal.semiring _ _ _ _
      (fun assignment =>
        indicator (fragment.compile.circuit.evalAt assignment (fragment.compile.accept pattern)))
      (fun assignment => by rw [certificate.node_sound valid assignment _ bound]),
    orderedSum_perm ENNReal.semiring _ permutation, fragment.compile_variables]
  rfl

/-- An accepted certificate's diagram count at a value's accepting operation is
the value's mass, at every input. -/
@[trust_claim] theorem fragment_count_eq {outer : Ctx} {grade : Grade} {ty : Ty}
    {source : Code outer grade ty} (fragment : Fragment source)
    {environment : FirstOrderContext outer} {result : FirstOrder ty}
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result source)
    {certificate : Compilation}
    (accepted : checkCompilation fragment.compile.circuit certificate = true)
    (input : Env base outer) (value : ty.denote base) :
    certificate.diagram.countAt ENNReal.semiring certificate.order
        (fragment.compile.weights input) indicator
        (certificate.rootAt (fragment.compile.accept (fragment.shape.bits value))) =
      interpretation.kernel input (Set.singleton value) := by
  rw [fragment.certificate_count accepted input, fragment.count_mass interpretation input value]

end RePPL.Inference.Circuits.Discrete.Count
