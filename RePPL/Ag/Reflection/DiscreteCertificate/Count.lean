import RePPL.Ag.Reflection.DiscreteCertificate.Compile
import RePPL.Ch.Semantics.Interpretation
import Problib.Measure.Kernel.Measurable
import Problib.Measure.Integral.Lebesgue.Transport
import Problib.Measure.Integral.Lebesgue.Measure
import RePPL.Ch.TypeNotation
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ag.Reflection.Discrete

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Inference.KnowledgeCompilation
open RePPL.Ch
open RePPL.Ch.Semantics

/-! The fragment's Church meaning is a measure on its Boolean output. Its
integral is the finite sum the grammar computes, and each Boolean's mass is the
weighted count of its accepting circuit operation. An accepted certificate's
diagram counts are those masses, so the fragment's expectations follow from
the certificate with no premise. The trace is the assignment of the circuit's
inputs, which derivation introduces. The Church program keeps its measure
semantics. -/

/-- Every function out of a discrete space is measurable. -/
private theorem discrete_measurable {α : Type} (function : α → ENNReal) :
    ENNRealMeasurable (Space.discrete α) function :=
  fun _ => True.intro

/-- The integral of a payoff against any derived meaning of a fragment is the
integral the grammar computes. -/
@[trust_claim] theorem Fragment.lintegral_eq {context : Ctx} {grade : Grade}
    {source : Code context grade (ty% 𝔹)} (fragment : Fragment source)
    {environment : FirstOrderContext context} {result : FirstOrder (ty% 𝔹)}
    {meaning : Meaning environment result grade} (derivation : Derivation source meaning)
    (input : Env base context) (payoff : Bool → ENNReal) :
    lintegral (meaning.kernel input) payoff = fragment.integral input payoff := by
  induction fragment generalizing payoff with
  | ret expression =>
      obtain ⟨pure, measurable, equal⟩ := derivation
      rw [equal]
      change lintegral (Measure.dirac (Space.discrete Bool) _) payoff = _
      rw [lintegral_dirac _ _ (discrete_measurable payoff), expression.eval_eq]
      rfl
  | @flip _ threshold expression =>
      obtain ⟨_, sourceMeaning, continuation, sourceDerivation, continuationDerivation,
        equal⟩ := derivation
      obtain ⟨pure, measurable, continuationEqual⟩ := continuationDerivation
      rw [equal, Meaning.bind_apply]
      refine (Measure.lintegral_bind _ _ (discrete_measurable payoff)).trans ?_
      change lintegral (sourceMeaning.kernel input)
        (fun draw => lintegral (continuation.kernel (draw, input)) payoff) = _
      rw [sourceDerivation, continuationEqual]
      change lintegral uniform01
        (fun draw => lintegral (Measure.dirac (Space.discrete Bool)
          (base.intervalLt draw (threshold.eval base (Pure.right pure) (draw, input))))
          payoff) = _
      simp only [expression.eval_eq, lintegral_dirac _ _ (discrete_measurable payoff)]
      exact (lintegral_map uniform01 _ (unitThreshold_measurable (expression.value input))
        (discrete_measurable payoff)).symm.trans (lintegral_bool _ payoff)
  | bind first body firstEq bodyEq =>
      obtain ⟨_, sourceMeaning, continuation, sourceDerivation, continuationDerivation,
        equal⟩ := derivation
      rw [equal, Meaning.bind_apply]
      refine (Measure.lintegral_bind _ _ (discrete_measurable payoff)).trans ?_
      change lintegral (sourceMeaning.kernel input)
        (fun value => lintegral (continuation.kernel (value, input)) payoff) = _
      rw [show (fun value => lintegral (continuation.kernel (value, input)) payoff) =
          (fun value => body.integral (value, input) payoff) from
        funext fun value => bodyEq continuationDerivation (value, input) payoff]
      exact firstEq sourceDerivation input _
  | score weight body bodyEq =>
      obtain ⟨_, sourceMeaning, continuation, sourceDerivation, continuationDerivation,
        equal⟩ := derivation
      obtain ⟨pure, measurable, sourceEqual⟩ := sourceDerivation
      rw [equal, Meaning.bind_apply]
      refine (Measure.lintegral_bind _ _ (discrete_measurable payoff)).trans ?_
      change lintegral (sourceMeaning.kernel input)
        (fun value => lintegral (continuation.kernel (value, input)) payoff) = _
      rw [sourceEqual, Meaning.score_apply, lintegral_smul_measure,
        show lintegral (Measure.dirac (FirstOrder.space FirstOrder.unit) ())
            (fun value => lintegral (continuation.kernel (value, input)) payoff) =
            lintegral (continuation.kernel ((), input)) payoff from
          lintegral_dirac _ _ (fun _ => True.intro),
        weight.eval_eq, bodyEq continuationDerivation ((), input) payoff]
      rfl
  | branch condition left right leftEq rightEq =>
      obtain ⟨_, _, pure, measurable, leftMeaning, rightMeaning, leftDerivation,
        rightDerivation, equal⟩ := derivation
      have selected : (Val.ite _ (Val.inl Val.unit) (Val.inr Val.unit)).eval base pure input =
          cond (condition.eval (Valuation.of input)) (Sum.inl ()) (Sum.inr ()) := by
        simp only [Phrase.eval, condition.eval_eq]
        cases condition.eval (Valuation.of input) <;> rfl
      rw [equal, Meaning.sumCases_apply, selected]
      simp only [Fragment.integral]
      cases condition.eval (Valuation.of input)
      · exact rightEq rightDerivation ((), input) payoff
      · exact leftEq leftDerivation ((), input) payoff
  | lift body bodyEq =>
      obtain ⟨sourceMeaning, sourceDerivation, equal⟩ := derivation
      rw [equal]
      exact bodyEq sourceDerivation input payoff

/-- The weights of a compiled fragment's inputs in the environment outside it.
Positions past the inputs are never summed. -/
@[trust_claim] noncomputable def Compiled.weights {outer : Ctx} (compiled : Compiled outer)
    (environment : Env base outer) : Weights ENNReal :=
  fun key => ((compiled.inputs[key]?).map (fun input => input.weights environment)).getD
    (ENNReal.one, ENNReal.zero)

/-- The indicator of a Boolean, as a payoff on circuit outputs. -/
noncomputable def indicator (value : Bool) : ENNReal :=
  cond value ENNReal.one ENNReal.zero

/-- The weighted count of the assignments an accepting operation accepts. -/
@[trust_claim] noncomputable def Compiled.count {outer : Ctx} (compiled : Compiled outer)
    (environment : Env base outer) (value : Bool) : ENNReal :=
  orderedSum ENNReal.semiring (compiled.weights environment)
    (List.range compiled.inputs.size) (fun _ => false)
    (fun assignment => indicator (compiled.circuit.evalAt assignment (compiled.accept value)))

@[trust_claim] theorem Matches.of_getElem {outer : Ctx} (weights : Weights ENNReal)
    (environment : Env base outer) :
    (inputs : List (Input outer)) → (offset : Nat) →
    (∀ index (bound : index < inputs.length),
      weights (offset + index) = inputs[index].weights environment) →
    Matches weights environment offset inputs
  | [], _, _ => True.intro
  | _ :: rest, offset, equal =>
      ⟨by
          have first := equal 0 (by simp)
          rwa [Nat.add_zero, List.getElem_cons_zero] at first,
        Matches.of_getElem weights environment rest (offset + 1) (fun index bound => by
          have shifted := equal (index + 1) (by simp only [List.length_cons]; omega)
          rwa [show offset + (index + 1) = offset + 1 + index by omega,
            List.getElem_cons_succ] at shifted)⟩

@[trust_claim] theorem Fragment.compile_size {outer : Ctx} {grade : Grade} {source : Code outer grade (ty% 𝔹)}
    (fragment : Fragment source) :
    fragment.compile.inputs.size = outer.length + fragment.width := by
  simp [Fragment.compile, fragment.inputs_length]

/-- A compiled fragment's count of each Boolean is the integral of that
Boolean's indicator. -/
@[trust_claim] theorem Fragment.count_eq {outer : Ctx} {grade : Grade} {source : Code outer grade (ty% 𝔹)}
    (fragment : Fragment source) (environment : Env base outer) (value : Bool) :
    fragment.compile.count environment value =
      fragment.integral environment (fun returned => indicator (returned == value)) := by
  let boundaries := (List.range outer.length).map (Input.boundary (outer := outer))
  let own := fragment.inputs (Frame.root outer)
  have inputsEq : fragment.compile.inputs = (boundaries ++ own).toArray := rfl
  have boundaryLength : boundaries.length = outer.length := by simp [boundaries]
  have weightAt : ∀ key, fragment.compile.weights environment key =
      (((boundaries ++ own)[key]?).map (fun input => input.weights environment)).getD
        (ENNReal.one, ENNReal.zero) := by
    intro key
    simp only [Compiled.weights, inputsEq, List.getElem?_toArray]
  unfold Compiled.count
  rw [fragment.compile_size, List.range_eq_range',
    show outer.length + fragment.width = outer.length + fragment.width from rfl,
    ← List.range'_append_1, Nat.zero_add, orderedSum_append,
    orderedSum_forced ENNReal.semiring _ _ List.nodup_range'
      (boundaryTarget outer environment)
      (fun key member => by
        rw [List.mem_range'_1] at member
        have found : (boundaries ++ own)[key]? = some (Input.boundary key) := by
          rw [List.getElem?_append_left (by rw [boundaryLength]; omega)]
          simp [boundaries, show key < outer.length by omega]
        rw [weightAt, found]
        rfl)]
  rw [orderedSum_congr_outside ENNReal.semiring _ _ _ _
      (fun assignment => cond (fragment.run outer.length (Valuation.of environment)
        assignment).1 (indicator ((fragment.run outer.length (Valuation.of environment)
          assignment).2 == value)) ENNReal.zero)
      (fun assignment reachable => by
        have agree : ∀ position, position < outer.length →
            assignment position = boundaryTarget outer environment position := by
          intro position below
          rw [reachable position (fun member => by
            rw [List.mem_range'_1] at member
            omega)]
          simp [List.mem_range'_1, below]
        rw [fragment.compile_accept assignment environment agree value]
        cases (fragment.run outer.length (Valuation.of environment) assignment).1 <;> rfl)]
  refine Fragment.sum fragment (Frame.root outer) _ outer.length environment ?_ _
    (fun returned => indicator (returned == value))
  apply Matches.of_getElem
  intro index bound
  rw [weightAt, List.getElem?_append_right (by omega), boundaryLength,
    show outer.length + index - outer.length = index by omega,
    List.getElem?_eq_getElem bound]
  rfl

/-- The fragment's integral of any payoff is the payoff weighed by the counts
of its two accepting operations, at every input. -/
@[trust_claim] theorem fragment_lintegral {outer : Ctx} {grade : Grade} {source : Code outer grade (ty% 𝔹)}
    (fragment : Fragment source) {environment : FirstOrderContext outer}
    (interpretation : Interpretation environment FirstOrder.bool source)
    (input : Env base outer) (payoff : Bool → ENNReal) :
    lintegral (interpretation.meaning.kernel input) payoff =
      ENNReal.add (ENNReal.mul (payoff true) (fragment.compile.count input true))
        (ENNReal.mul (payoff false) (fragment.compile.count input false)) := by
  have mass : ∀ value, fragment.compile.count input value =
      interpretation.meaning.kernel input (Set.singleton value) := by
    intro value
    rw [fragment.count_eq, ← fragment.lintegral_eq interpretation.derivation]
    show @lintegral Bool (Space.discrete Bool) (interpretation.meaning.kernel input) _ = _
    rw [lintegral_bool]
    cases value <;>
      simp [indicator, ENNReal.mul_one, ENNReal.mul_zero, ENNReal.add_zero, ENNReal.zero_add] <;>
      rfl
  show @lintegral Bool (Space.discrete Bool) (interpretation.meaning.kernel input) payoff = _
  rw [lintegral_bool, mass true, mass false, ENNReal.add_comm,
    ENNReal.mul_comm (payoff true), ENNReal.mul_comm (payoff false)]

/-- An accepted certificate's count of an accepting operation is the
fragment's count. -/
@[trust_claim] theorem Fragment.certificate_count {outer : Ctx} {grade : Grade}
    {source : Code outer grade (ty% 𝔹)} (fragment : Fragment source) {certificate : Compilation}
    (accepted : checkCompilation fragment.compile.circuit certificate = true)
    (input : Env base outer) (value : Bool) :
    certificate.diagram.countAt ENNReal.semiring certificate.order
        (fragment.compile.weights input) indicator
        (certificate.rootAt (fragment.compile.accept value)) =
      fragment.compile.count input value := by
  have valid := checkCompilation_valid accepted
  have permutation : certificate.order.Perm (List.range fragment.compile.circuit.variables) :=
    List.isPerm_iff.mp valid.2.1
  have nodup : certificate.order.Nodup := permutation.nodup_iff.mpr List.nodup_range
  have bound := fragment.accept_bound value
  rw [weighted_count_sound ENNReal.semiring certificate.diagram certificate.order
      valid.2.2.1 nodup _ indicator _ (certificate.rootAt_bound valid _ bound) (fun _ => false)]
  rw [orderedSum_congr ENNReal.semiring _ _ _ _
      (fun assignment => indicator
        (fragment.compile.circuit.evalAt assignment (fragment.compile.accept value)))
      (fun assignment => by rw [certificate.node_sound valid assignment _ bound]),
    orderedSum_perm ENNReal.semiring _ permutation, fragment.compile_variables]
  rfl

/-- An accepted certificate's diagram counts are the fragment's integrals, at
every input and every payoff. -/
@[trust_claim] theorem fragment_count_eq {outer : Ctx} {grade : Grade} {source : Code outer grade (ty% 𝔹)}
    (fragment : Fragment source) {environment : FirstOrderContext outer}
    (interpretation : Interpretation environment FirstOrder.bool source)
    {certificate : Compilation}
    (accepted : checkCompilation fragment.compile.circuit certificate = true)
    (input : Env base outer) (payoff : Bool → ENNReal) :
    lintegral (interpretation.meaning.kernel input) payoff =
      ENNReal.add
        (ENNReal.mul (payoff true)
          (certificate.diagram.countAt ENNReal.semiring certificate.order
            (fragment.compile.weights input) indicator
            (certificate.rootAt (fragment.compile.accept true))))
        (ENNReal.mul (payoff false)
          (certificate.diagram.countAt ENNReal.semiring certificate.order
            (fragment.compile.weights input) indicator
            (certificate.rootAt (fragment.compile.accept false)))) := by
  rw [fragment_lintegral fragment interpretation input payoff,
    fragment.certificate_count accepted input true,
    fragment.certificate_count accepted input false]

end RePPL.Ag.Reflection.Discrete
