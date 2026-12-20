module
import RePPL.Ch.Syntax.Notation

public import RePPL.Inference.Circuits.Discrete.Table
public import RePPL.Inference.Exact.Table
public import RePPL.Ch.Exact.Representation.View
public import Probability.Measure.Equivalence.Preserving
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Circuits.Discrete.Rational

open Probability.Measure Probability.Measure.Real Probability.Real Probability.Discrete
open Probability.Inference.KnowledgeCompilation
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Uniform RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space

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
      rw [NNRat.toENNReal_add, NNRat.toENNReal_mul, NNRat.toENNReal_mul, induction, induction]

namespace CheckedTable

section Value

variable {context : Ctx} {grade : Grade} {ty : Ty} {source : Code context grade ty}
  {fragment : Fragment source}

/-- Exact arithmetic over the checked diagram. No source enumeration runs. -/
def _root_.RePPL.Inference.Circuits.Discrete.Table.CheckedTable.rationalWeight
    (table : Table.CheckedTable fragment) (weights : Weights NNRat) (pattern : List Bool) :
    NNRat :=
  table.compilation.diagram.countAt NNRat.semiring table.compilation.order weights
    (fun accepted => if accepted then 1 else 0)
    (table.compilation.rootAt (fragment.compile.accept pattern))

/-- Representing the circuit input weights suffices to represent every restricted
count. The premise concerns numeric inputs, not the source's inference law. -/
@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Table.CheckedTable.rationalWeight_eq
    (table : Table.CheckedTable fragment) (weights : Weights NNRat) (input : Env base context)
    (represents : ∀ key,
      ((weights key).1.toENNReal, (weights key).2.toENNReal) = fragment.compile.weights input key)
    (pattern : List Bool) :
    (table.rationalWeight weights pattern).toENNReal = table.weight input pattern := by
  have valid := checkCompilation_valid table.accepted
  have permutation := List.isPerm_iff.mp valid.2.1
  have nodup := permutation.nodup_iff.mpr List.nodup_range
  have bound := table.compilation.rootAt_bound valid _ (fragment.accept_bound pattern)
  rw [Table.CheckedTable.rationalWeight, Table.CheckedTable.weight,
    weighted_count_sound NNRat.semiring _ _ valid.2.2.1 nodup _ _ _ bound (fun _ => false),
    weighted_count_sound ENNReal.semiring _ _ valid.2.2.1 nodup _ _ _ bound (fun _ => false),
    orderedSum_embed]
  have weightsEq : (fun key => ((weights key).1.toENNReal, (weights key).2.toENNReal)) =
      fragment.compile.weights input := funext represents
  rw [weightsEq]
  apply orderedSum_congr
  intro assignment
  cases table.compilation.diagram.eval assignment
      (table.compilation.rootAt (fragment.compile.accept pattern)) <;> simp [Count.indicator]

/-- The count at every node of the checked diagram, in one pass. -/
def _root_.RePPL.Inference.Circuits.Discrete.Table.CheckedTable.nodeWeights
    (table : Table.CheckedTable fragment) (weights : Weights NNRat) : Array NNRat :=
  table.compilation.diagram.countPrefix NNRat.semiring table.compilation.order weights
    (fun accepted => if accepted then 1 else 0) table.compilation.diagram.nodes.size

/-- The count at one root, read off the counts at the nodes: the node's count
times the total weight of the inputs ordered before it. -/
def _root_.RePPL.Inference.Circuits.Discrete.Table.CheckedTable.weightFrom
    (table : Table.CheckedTable fragment) (weights : Weights NNRat) (values : Array NNRat)
    (root : Nat) : NNRat :=
  NNRat.semiring.multiplicative.mul
    (NNRat.semiring.multiplicative.listProduct
      ((table.compilation.order.take
          (table.compilation.diagram.position table.compilation.order root)).map
        fun key => NNRat.semiring.additive.add (weights key).1 (weights key).2))
    (values[root]?.getD NNRat.semiring.additive.zero)

/-- One pass over the nodes serves every outcome's count. -/
theorem _root_.RePPL.Inference.Circuits.Discrete.Table.CheckedTable.weightFrom_eq
    (table : Table.CheckedTable fragment) (weights : Weights NNRat) (pattern : List Bool) :
    table.weightFrom weights (table.nodeWeights weights)
        (table.compilation.rootAt (fragment.compile.accept pattern)) =
      table.rationalWeight weights pattern :=
  rfl

end Value

variable {context : Ctx} {grade : Grade} {source : Code context grade (ty% 𝔹)}
  {fragment : Fragment source}

/-- The two output rows retain their absolute masses. -/
def _root_.RePPL.Inference.Circuits.Discrete.Table.CheckedTable.rows
    (table : Table.CheckedTable fragment) (weights : Weights NNRat) : RePPL.Inference.Exact.Table Bool :=
  .cons true (table.rationalWeight weights [true])
    (.cons false (table.rationalWeight weights [false]) .nil)

/-- The represented rows denote the original source at this environment. -/
@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Table.CheckedTable.rows_law
    (table : Table.CheckedTable fragment) (weights : Weights NNRat) (input : Env base context)
    (represents : ∀ key,
      ((weights key).1.toENNReal, (weights key).2.toENNReal) = fragment.compile.weights input key)
    {environment : FirstOrderContext context}
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment FirstOrder.bool
      source) :
    interpretation.kernel input =
      Exact.Representation.View.embedMeasure .bool (table.rows weights).toMeasure := by
  apply Measure.ext_of_lintegral
  intro payoff measurable
  change Bool → ENNReal at payoff
  change ENNRealMeasurable (Space.discrete Bool) payoff at measurable
  rw [table.lintegral_eq interpretation input payoff]
  change ENNReal.add _ _ = lintegral
    (Measure.add (Measure.smul _ (Measure.dirac (Space.discrete Bool) true))
      (Measure.add (Measure.smul _ (Measure.dirac (Space.discrete Bool) false))
        (Measure.zero (Space.discrete Bool)))) payoff
  rw [lintegral_add_measure, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac _ _ measurable, lintegral_dirac _ _ measurable, lintegral_zero_measure,
    ENNReal.add_zero, table.rationalWeight_eq weights input represents [true],
    table.rationalWeight_eq weights input represents [false], ENNReal.mul_comm (payoff true),
    ENNReal.mul_comm (payoff false)]

end CheckedTable

/-- Closed fragments have rational input weights: their grammar has no free
continuous parameter. The general table law remains available for open code. -/
def _root_.RePPL.Inference.Circuits.Discrete.Run.Input.rationalWeights : Run.Input [] → NNRat × NNRat
  | .draw (.inl threshold) =>
      (Carrier.Threshold.thresholdComplement threshold, Carrier.Threshold.thresholdValue threshold)
  | .draw (.inr impossible) => nomatch impossible
  | .leaf (.inl weight) => (1, weight.toNNRat)
  | .leaf (.inr impossible) => nomatch impossible
  | .boundary _ => (1, 0)

@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Run.Input.rationalWeights_eq
    (input : Run.Input []) :
    (input.rationalWeights.1.toENNReal, input.rationalWeights.2.toENNReal) = input.weights () := by
  cases input with
  | draw threshold =>
      cases threshold with
      | inr impossible => exact nomatch impossible
      | inl literal =>
          have law := uniform_threshold literal
          change (uniform01.map (unitThreshold (intervalLiteral literal)) _) = _ at law
          have mass (value : Bool) : Run.thresholdLaw (intervalLiteral literal)
                (Set.singleton value) =
              (if value then Carrier.Threshold.thresholdValue literal
              else Carrier.Threshold.thresholdComplement literal).toENNReal := by
            change (uniform01.map (unitThreshold (intervalLiteral literal)) _)
              (Set.singleton value) = _
            rw [law, FiniteMeasure.toMeasure_apply _ _ (Space.discrete_measurable _)]
            change (Carrier.Threshold.thresholdComplement literal *
              (if @decide (false = value) (Classical.propDecidable _) then 1 else 0) +
              (Carrier.Threshold.thresholdValue literal * (if @decide (true = value) (Classical.propDecidable _) then 1 else 0) + 0)).toENNReal = _
            cases value <;> simp
          exact Prod.ext (mass false).symm (mass true).symm
  | leaf weight =>
      cases weight with
      | inr impossible => exact nomatch impossible
      | inl literal => exact Prod.ext NNRat.toENNReal_one rfl
  | boundary position => exact Prod.ext NNRat.toENNReal_one NNRat.toENNReal_zero

/-- Rational weights for every circuit coordinate, including the unused tail. -/
def _root_.RePPL.Inference.Circuits.Discrete.Compile.Compiled.rationalWeights
    (compiled : Compile.Compiled []) : Weights NNRat :=
  fun key => ((compiled.inputs[key]?).map Run.Input.rationalWeights).getD (1, 0)

@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Compile.Compiled.rationalWeights_eq
    (compiled : Compile.Compiled []) (key : Nat) :
    ((compiled.rationalWeights key).1.toENNReal, (compiled.rationalWeights key).2.toENNReal) =
      compiled.weights () key := by
  unfold Compile.Compiled.rationalWeights Compile.Compiled.weights
  cases compiled.inputs[key]? with
  | none => exact Prod.ext NNRat.toENNReal_one NNRat.toENNReal_zero
  | some input => exact input.rationalWeights_eq

end RePPL.Inference.Circuits.Discrete.Rational

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
