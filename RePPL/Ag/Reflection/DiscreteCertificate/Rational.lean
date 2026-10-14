import RePPL.Ag.Reflection.DiscreteCertificate.Table
import RePPL.Ag.Table
import RePPL.Ch.Finite.View
import Problib.Measure.Equivalence.Preserving
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ag.Reflection.Discrete

open Problib.Measure Problib.Measure.Real Problib.Real Problib.Probability
open Problib.Inference.KnowledgeCompilation
open RePPL.Ch RePPL.Ch.Semantics

private theorem orderedSum_embed (weights : Weights NNRat) (order : List Nat)
    (assignment : Nat → Bool) (payoff : (Nat → Bool) → NNRat) :
    (orderedSum NNRat.semiring weights order assignment payoff).toENNReal =
      orderedSum ENNReal.semiring
        (fun key => ((weights key).1.toENNReal, (weights key).2.toENNReal)) order assignment
        (fun input => (payoff input).toENNReal) := by
  induction order generalizing assignment with
  | nil => rfl
  | cons key rest induction =>
      change NNRat.toENNReal ((_ * _) + (_ * _)) = ENNReal.add _ _
      rw [NNRat.toENNReal_add, NNRat.toENNReal_mul, NNRat.toENNReal_mul,
        induction, induction]

namespace CheckedTable

variable {context : Ctx} {grade : Grade} {source : Code context grade (ty% 𝔹)}
    {fragment : Fragment source}

/-- Exact arithmetic over the checked diagram. No source enumeration runs. -/
def rationalWeight (table : CheckedTable fragment) (weights : Weights NNRat)
    (value : Bool) : NNRat :=
  table.compilation.diagram.countAt NNRat.semiring table.compilation.order weights
    (fun accepted => if accepted then 1 else 0)
    (table.compilation.rootAt (fragment.compile.accept value))

/-- Representing the circuit input weights suffices to represent both restricted
counts. The premise concerns numeric inputs, not the source's inference law. -/
@[trust_claim] theorem rationalWeight_eq (table : CheckedTable fragment) (weights : Weights NNRat)
    (input : Env base context)
    (represents : ∀ key, ((weights key).1.toENNReal, (weights key).2.toENNReal) =
      fragment.compile.weights input key) (value : Bool) :
    (table.rationalWeight weights value).toENNReal = table.weight input value := by
  have valid := checkCompilation_valid table.accepted
  have permutation := List.isPerm_iff.mp valid.2.1
  have nodup := permutation.nodup_iff.mpr List.nodup_range
  have bound := table.compilation.rootAt_bound valid _ (fragment.accept_bound value)
  rw [rationalWeight, weight,
    weighted_count_sound NNRat.semiring _ _ valid.2.2.1 nodup _ _ _ bound (fun _ => false),
    weighted_count_sound ENNReal.semiring _ _ valid.2.2.1 nodup _ _ _ bound (fun _ => false),
    orderedSum_embed]
  have weightsEq : (fun key => ((weights key).1.toENNReal, (weights key).2.toENNReal)) =
      fragment.compile.weights input := funext represents
  rw [weightsEq]
  apply orderedSum_congr
  intro assignment
  cases table.compilation.diagram.eval assignment
      (table.compilation.rootAt (fragment.compile.accept value)) <;>
    simp [indicator]

/-- The two output rows retain their absolute masses. -/
def rows (table : CheckedTable fragment) (weights : Weights NNRat) : RePPL.Ag.Table Bool :=
  .cons true (table.rationalWeight weights true)
    (.cons false (table.rationalWeight weights false) .nil)

/-- The represented rows denote the original source at this environment. -/
@[trust_claim] theorem rows_law (table : CheckedTable fragment) (weights : Weights NNRat)
    (input : Env base context)
    (represents : ∀ key, ((weights key).1.toENNReal, (weights key).2.toENNReal) =
      fragment.compile.weights input key)
    {environment : FirstOrderContext context}
    (interpretation : Interpretation environment FirstOrder.bool source) :
    interpretation.meaning.kernel input = Finite.embedMeasure .bool (table.rows weights).toMeasure := by
  apply Measure.ext_of_lintegral
  intro payoff measurable
  change Bool → ENNReal at payoff
  change ENNRealMeasurable (Space.discrete Bool) payoff at measurable
  rw [table.lintegral_eq interpretation input payoff]
  change ENNReal.add _ _ = lintegral
    (Measure.add (Measure.smul _ (Measure.dirac (Space.discrete Bool) true))
      (Measure.add (Measure.smul _ (Measure.dirac (Space.discrete Bool) false))
        (Measure.zero (Space.discrete Bool)))) payoff
  rw [lintegral_add_measure, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac _ _ measurable, lintegral_dirac _ _ measurable,
    lintegral_zero_measure, ENNReal.add_zero,
    table.rationalWeight_eq weights input represents true,
    table.rationalWeight_eq weights input represents false,
    ENNReal.mul_comm (payoff true), ENNReal.mul_comm (payoff false)]

end CheckedTable

/-- Closed fragments have rational input weights: their grammar has no free
continuous parameter. The general table law remains available for open code. -/
def Input.rationalWeights : Input [] → NNRat × NNRat
  | .draw (.inl threshold) => (Finite.IntervalLiteral.complement threshold, threshold.value)
  | .draw (.inr impossible) => nomatch impossible
  | .leaf (.inl weight) => (1, weight)
  | .leaf (.inr impossible) => nomatch impossible
  | .boundary _ => (1, 0)

@[trust_claim] theorem Input.rationalWeights_eq (input : Input []) :
    (input.rationalWeights.1.toENNReal, input.rationalWeights.2.toENNReal) = input.weights () := by
  cases input with
  | draw threshold =>
      cases threshold with
      | inr impossible => exact nomatch impossible
      | inl literal =>
          have law := uniform_threshold literal
          change (uniform01.map (unitThreshold (base.intervalLiteral literal)) _) = _ at law
          have mass (value : Bool) :
              thresholdLaw (base.intervalLiteral literal) (Set.singleton value) =
                (if value then literal.value else Finite.IntervalLiteral.complement literal).toENNReal := by
            change (uniform01.map (unitThreshold (base.intervalLiteral literal)) _)
              (Set.singleton value) = _
            rw [law, FiniteMeasure.toMeasure_apply _ _ (Space.discrete_measurable _)]
            change (Finite.IntervalLiteral.complement literal *
              (if @decide (false = value) (Classical.propDecidable _) then 1 else 0) +
              (literal.value * (if @decide (true = value) (Classical.propDecidable _) then 1 else 0) + 0)).toENNReal = _
            cases value <;> simp
          exact Prod.ext (mass false).symm (mass true).symm
  | leaf weight =>
      cases weight with
      | inr impossible => exact nomatch impossible
      | inl literal => exact Prod.ext NNRat.toENNReal_one rfl
  | boundary position => exact Prod.ext NNRat.toENNReal_one NNRat.toENNReal_zero

/-- Rational weights for every circuit coordinate, including the unused tail. -/
def Compiled.rationalWeights (compiled : Compiled []) : Weights NNRat :=
  fun key => ((compiled.inputs[key]?).map Input.rationalWeights).getD (1, 0)

@[trust_claim] theorem Compiled.rationalWeights_eq (compiled : Compiled []) (key : Nat) :
    ((compiled.rationalWeights key).1.toENNReal,
      (compiled.rationalWeights key).2.toENNReal) = compiled.weights () key := by
  unfold Compiled.rationalWeights Compiled.weights
  cases compiled.inputs[key]? with
  | none => exact Prod.ext NNRat.toENNReal_one NNRat.toENNReal_zero
  | some input => exact input.rationalWeights_eq

end RePPL.Ag.Reflection.Discrete
