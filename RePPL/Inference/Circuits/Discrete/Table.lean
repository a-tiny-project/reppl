module
import RePPL.Ch.Syntax.Notation

public import RePPL.Inference.Circuits.Discrete.Count
public import RePPL.Inference.Circuits.Protocol
public import Probability.Inference.Weighting
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Circuits.Discrete.Table

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference.KnowledgeCompilation
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space

theorem _root_.RePPL.Inference.Circuits.Discrete.Run.Stick.integral_finite :
    (sticks : List Run.Stick) → (current : Nat) → (payoff : Nat → ENNReal) →
      (∀ lane, ENNReal.Finite (payoff lane)) →
      ENNReal.Finite (Run.Stick.integral sticks current payoff)
  | [], current, _, finite => finite current
  | .fixed true :: _, current, _, finite => finite current
  | .fixed false :: rest, current, payoff, finite =>
      Run.Stick.integral_finite rest (current + 1) payoff finite
  | .drawn threshold :: rest, current, payoff, finite =>
      have probability := uniform01_isProbability.map _
        (unitThreshold_measurable (Carrier.Uniform.intervalLiteral threshold))
      ENNReal.add_finite
        (ENNReal.mul_finite (probability.to_finite.apply _)
          (Run.Stick.integral_finite rest (current + 1) payoff finite))
        (ENNReal.mul_finite (probability.to_finite.apply _) (finite current))

/-- Finite score leaves and finitely many flips give finite integrals for
finite payoffs, even when score parameters vary over the nonnegative reals. -/
@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Fragment.Within.integral_finite
    {depth : Nat} {context : Ctx} {grade : Grade} {ty : Ty} {source : Code context grade ty}
    (fragment : Fragment.Within depth source) (input : Env base context) (payoff : ty.denote base → ENNReal)
    (finite : ∀ value, ENNReal.Finite (payoff value)) :
    ENNReal.Finite (fragment.integral input payoff) := by
  induction fragment with
  | ret expression => exact finite _
  | flip threshold =>
      have probability :=
        uniform01_isProbability.map _ (unitThreshold_measurable (threshold.value input))
      exact ENNReal.add_finite (ENNReal.mul_finite (probability.to_finite.apply _) (finite false))
        (ENNReal.mul_finite (probability.to_finite.apply _) (finite true))
  | bind first body firstFinite bodyFinite =>
      exact firstFinite input _ (fun value => bodyFinite (value, input) payoff finite)
  | score weight body bodyFinite =>
      exact ENNReal.mul_finite True.intro (bodyFinite ((), input) payoff finite)
  | branch condition left right leftFinite rightFinite =>
      change ENNReal.Finite (cond _ _ _)
      cases condition.eval (Fragment.Valuation.of input)
      · exact rightFinite ((), input) payoff finite
      · exact leftFinite ((), input) payoff finite
  | lift body bodyFinite => exact bodyFinite input payoff finite
  | draw lanes table body bodyFinite =>
      exact Run.Stick.integral_finite _ 0 _ (fun lane => bodyFinite (_, input) payoff finite)

/-- The request for a fragment's circuit. A fragment numbers its inputs in
program order and defines each value from earlier ones. Which end of that order
belongs at the diagram's root depends on the program: with the last input at
the root a chain's certificate grows with the program, and with the first it
grows with the program's square, while a draw from a table of rows needs the
indices that select the row above the rows. The request leaves the choice to
the producer, and the count reads the order the certificate states. The caller
states the work it allows the producer; a capacity it leaves out is the
producer's own. -/
def request (circuit : Circuit) (capacity : Protocol.Capacity := {}) : Lean.Json :=
  Protocol.request circuit .auto capacity

/-- A checked diagram for a recognized source. Its accepting roots, one per
bit pattern of the value the source returns, give restricted counts, retaining
the source and every outer environment. -/
abbrev CheckedTable {context : Ctx} {grade : Grade} {ty : Ty} {source : Code context grade ty}
    (fragment : Fragment source) :=
  Protocol.Checked fragment.compile.circuit

namespace CheckedTable

section Value

variable {context : Ctx} {grade : Grade} {ty : Ty} {source : Code context grade ty}
  {fragment : Fragment source}

/-- Decode and check an untrusted producer artifact against this source. -/
def decode (fragment : Fragment source) (artifact : String) :
    Except String (CheckedTable fragment) :=
  Protocol.decode fragment.compile.circuit artifact

/-- The exact mass of the returned value with one bit pattern, read from its
accepting root. -/
noncomputable def weight (table : CheckedTable fragment) (input : Env base context)
    (pattern : List Bool) : ENNReal :=
  table.compilation.diagram.countAt ENNReal.semiring table.compilation.order
    (fragment.compile.weights input) Count.indicator
    (table.compilation.rootAt (fragment.compile.accept pattern))

/-- Each restricted count is the mass of the matching source event. -/
@[trust_claim] theorem weight_eq (table : CheckedTable fragment)
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result source)
    (input : Env base context) (value : ty.denote base) :
    table.weight input (fragment.shape.bits value) =
      interpretation.kernel input (Set.singleton value) :=
  Count.fragment_count_eq fragment interpretation table.accepted input value

/-- The fragment grammar discharges finiteness for each table entry. -/
@[trust_claim] theorem weight_finite (table : CheckedTable fragment) (input : Env base context)
    (value : ty.denote base) :
    ENNReal.Finite (table.weight input (fragment.shape.bits value)) := by
  rw [weight, fragment.certificate_count table.accepted,
    fragment.count_eq _ _ (fragment.shape.bits_length value)]
  apply fragment.integral_finite
  intro returned
  cases fragment.shape.bits returned == fragment.shape.bits value <;> exact True.intro

/-- The finite carrier of a checked count. -/
noncomputable def finiteWeight (table : CheckedTable fragment) (input : Env base context)
    (value : ty.denote base) : NNReal :=
  (ENNReal.exists_finite_of_finite (table.weight_finite input value)).choose

@[trust_claim] theorem finiteWeight_eq (table : CheckedTable fragment) (input : Env base context)
    (value : ty.denote base) :
    ENNReal.finite (table.finiteWeight input value) =
      table.weight input (fragment.shape.bits value) :=
  (ENNReal.exists_finite_of_finite (table.weight_finite input value)).choose_spec.symm

/-- Measurability follows from the source kernel, independently of the external
compiler's implementation. -/
@[trust_claim] theorem finiteWeight_measurable (table : CheckedTable fragment)
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result source)
    (value : ty.denote base) :
    MeasurableMap (FirstOrderContext.space environment) nonnegativeBorel
      (fun input => table.finiteWeight input value) := by
  apply Probability.Inference.weight_measurable_of_finite
  have equal : (fun input => ENNReal.finite (table.finiteWeight input value)) =
      (fun input => interpretation.kernel input (Set.singleton value)) := funext fun input =>
    (table.finiteWeight_eq input value).trans (table.weight_eq interpretation input value)
  rw [equal]
  exact interpretation.kernel.measurable (result.singleton_measurable value)

end Value

section Boolean

variable {context : Ctx} {grade : Grade} {source : Code context grade (ty% 𝔹)}
  {fragment : Fragment source}

/-- A Boolean's bit pattern is the Boolean. -/
@[trust_claim] theorem bits_bool (fragment : Fragment source) (value : Bool) :
    fragment.shape.bits value = [value] := by
  rw [Fragment.Shape.unique fragment.shape .bool]
  rfl

/-- A Boolean source's restricted count is the mass of that Boolean. -/
@[trust_claim] theorem weight_bool (table : CheckedTable fragment)
    {environment : FirstOrderContext context}
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment FirstOrder.bool
      source)
    (input : Env base context) (value : Bool) :
    table.weight input [value] = interpretation.kernel input (Set.singleton value) :=
  (congrArg (table.weight input) (bits_bool fragment value)).symm.trans
    (table.weight_eq interpretation input value)

/-- Both restricted counts reconstruct every payoff of a Boolean source. -/
@[trust_claim] theorem lintegral_eq (table : CheckedTable fragment)
    {environment : FirstOrderContext context}
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment FirstOrder.bool
      source)
    (input : Env base context) (payoff : Bool → ENNReal) :
    lintegral (interpretation.kernel input) payoff =
      ENNReal.add (ENNReal.mul (payoff true) (table.weight input [true]))
        (ENNReal.mul (payoff false) (table.weight input [false])) := by
  show @lintegral Bool (Space.discrete Bool) (interpretation.kernel input) payoff = _
  rw [lintegral_bool, table.weight_bool interpretation input true,
    table.weight_bool interpretation input false, ENNReal.add_comm,
    ENNReal.mul_comm (payoff true), ENNReal.mul_comm (payoff false)]

/-- The absolute block normalizer, including the zero-mass case. -/
noncomputable def mass (table : CheckedTable fragment) (input : Env base context) : NNReal :=
  NNReal.add (table.finiteWeight input true) (table.finiteWeight input false)

@[trust_claim] theorem mass_eq (table : CheckedTable fragment)
    {environment : FirstOrderContext context}
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment FirstOrder.bool
      source)
    (input : Env base context) :
    interpretation.kernel input Set.univ = ENNReal.finite (table.mass input) := by
  have total := table.lintegral_eq interpretation input (fun _ => ENNReal.one)
  change @lintegral Bool (Space.discrete Bool) _ (fun _ => ENNReal.one) = _ at total
  rw [lintegral_const, ENNReal.one_mul, ENNReal.one_mul, ENNReal.one_mul] at total
  refine total.trans ?_
  rw [← congrArg (table.weight input) (bits_bool fragment true),
    ← congrArg (table.weight input) (bits_bool fragment false),
    ← table.finiteWeight_eq input true, ← table.finiteWeight_eq input false]
  rfl

@[trust_claim] theorem mass_measurable (table : CheckedTable fragment)
    {environment : FirstOrderContext context}
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment FirstOrder.bool
      source) : MeasurableMap environment.space nonnegativeBorel table.mass := by
  apply Probability.Inference.weight_measurable_of_finite
  have equal : (fun input => ENNReal.finite (table.mass input)) =
      (fun input => interpretation.kernel input Set.univ) := funext fun input =>
    (table.mass_eq interpretation input).symm
  rw [equal]
  exact interpretation.kernel.measurable (FirstOrder.space .bool).univ

end Boolean

end CheckedTable
end RePPL.Inference.Circuits.Discrete.Table
