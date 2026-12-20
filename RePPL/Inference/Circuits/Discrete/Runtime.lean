module
public import RePPL.Inference.Weighted.Law
public import RePPL.Inference.Weighted.Blocks.TableBlock
import RePPL.Ch.Surface
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Circuits.Discrete.Rational
public import RePPL.Inference.Circuits.Discrete.Fold
public import RePPL.Inference.Exact.Blocks.TableBlock
public import RePPL.Inference.Exact.Sampling.RuntimeBoolean
public import RePPL.Inference.Exact.Enumerate.Dense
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

namespace RePPL.Inference.Reflection.Discrete.CheckedTable

open Ch Ch.Syntax.Core Ch.Syntax.Countable Ch.Syntax.Type Ch.Carrier.Base Ch.Carrier.Space Exact.Encoded Exact.Blocks.ExactBlock Exact.Blocks.TableBlock Exact.Enumerate Exact.Enumerate.ListOps Exact.Enumerate.Listed Exact.Enumerate.Threshold Exact.Enumerate.Walk
open Probability.Measure Probability.Real

section Closed

variable {grade : Grade} {ty : Ty} {source : Code [] grade ty}
  {fragment : RePPL.Inference.Circuits.Discrete.Fragment source}

/-- A tuple of Booleans and indices is enumerated through its components. -/
def _root_.RePPL.Inference.Circuits.Discrete.Fragment.Shape.enumeration :
    {ty : Ty} → RePPL.Inference.Circuits.Discrete.Fragment.Shape ty → Enumeration (ty.denote base)
  | _, .unit => Enumeration.unit
  | _, .bool => Enumeration.bool
  | _, .index count _ => Enumeration.shapeIndex [count]
  | _, .product left right => Enumeration.product left.enumeration right.enumeration

/-- Every outcome's exact mass at a closed program, as one literal: a dense
table of rationals over the tuples of Booleans and finite values the program
returns, two entries at a Boolean. One pass over the checked diagram counts
every node, and each entry reads its outcome's root. No fold is left for the
delivered code to run. -/
def _root_.RePPL.Inference.Circuits.Discrete.Table.CheckedTable.literalCode
    (table : RePPL.Inference.Circuits.Discrete.Table.CheckedTable fragment) :
    Val [] ((RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).Dense (.real .nonneg)) :=
  let compiled := fragment.compile
  let weights := compiled.rationalWeights
  let values := table.nodeWeights weights
  .literal
    (RePPL.Inference.Circuits.Discrete.Value.literalForm fragment.shape (fun _ => .real .nonneg) .top)
    (RePPL.Inference.Circuits.Discrete.Value.literalValue fragment.shape (fun _ => .real .nonneg)
      (fun _ pattern =>
        thresholdWeight
          (table.weightFrom weights values (table.compilation.rootAt (compiled.accept pattern))))
      .top)

theorem _root_.RePPL.Inference.Circuits.Discrete.Table.CheckedTable.literalCode_pure
    (table : RePPL.Inference.Circuits.Discrete.Table.CheckedTable fragment) :
    Syntax.Core.Pure table.literalCode :=
  rfl

/-- The table certificate of a closed program at the closed encoding: the
program's law is the measure of the literal table. -/
@[trust_claim] noncomputable def
    _root_.RePPL.Inference.Circuits.Discrete.Table.CheckedTable.certificate
    (table : RePPL.Inference.Circuits.Discrete.Table.CheckedTable fragment)
    (meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation FirstOrderContext.nil
      (RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).firstOrder source) :
    TableCertificate FirstOrderContext.nil
      (RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).firstOrder source
      (Encoding.closed FirstOrderContext.nil)
      (RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).denseForm.toIntegralForm where
  table :=
    ⟨table.literalCode, table.literalCode_pure,
      Meaning.Measurable.Evidence.valueMeasurable _ _ _ table.literalCode_pure⟩
  sourceMeaning := meaning
  tableLaw input := by
    cases input
    change meaning.kernel () =
      (RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).measure
        (RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).firstOrder
        (table.literalCode.eval base table.literalCode_pure ())
    apply Measure.ext_of_atoms fragment.shape.enumeration.encode
      fragment.shape.enumeration.encode_injective
      (fun value =>
        (RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).firstOrder.singleton_measurable value)
    intro value
    rw [Exact.Enumerate.Universe.measure_singleton]
    refine (table.weight_eq meaning () value).symm.trans
      ((table.rationalWeight_eq fragment.compile.rationalWeights ()
        fragment.compile.rationalWeights_eq (fragment.shape.bits value)).symm.trans ?_)
    simp only [RePPL.Inference.Circuits.Discrete.Table.CheckedTable.literalCode, phrase_eval]
    exact congrArg ENNReal.finite
      (RePPL.Inference.Circuits.Discrete.Value.literalValue_read fragment.shape (fun _ => .real .nonneg)
        (fun _ pattern =>
          thresholdWeight
            (table.weightFrom fragment.compile.rationalWeights
              (table.nodeWeights fragment.compile.rationalWeights)
              (table.compilation.rootAt (fragment.compile.accept pattern))))
        (fun _ _ _ => rfl) .top value).symm

@[trust_claim] noncomputable def _root_.RePPL.Inference.Circuits.Discrete.Table.CheckedTable.answer
    (table : RePPL.Inference.Circuits.Discrete.Table.CheckedTable fragment)
    (meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation FirstOrderContext.nil
      (RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).firstOrder source) :=
  tableBlock (form := (RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).denseForm)
    (table.certificate meaning)

def _root_.RePPL.Inference.Circuits.Discrete.Table.CheckedTable.weightedCode
    (table : RePPL.Inference.Circuits.Discrete.Table.CheckedTable fragment) :
    Code [] .prob (.product ty (.real .nonneg)) :=
  let outcomes := RePPL.Inference.Circuits.Discrete.Value.space fragment.shape
  let draw : Code [outcomes.Dense (.real .nonneg)] .prob ty :=
    ch% weights ⊢ Universe.drawCode outcomes weights
  ch% sharedBlockCode table.literalCode
    (fun weights => outcomes.expectCode (TableCertificate.one (ty := ty)))
    (fun weights _ => draw weights)

theorem _root_.RePPL.Inference.Circuits.Discrete.Table.CheckedTable.answer_exhibit
    (table : RePPL.Inference.Circuits.Discrete.Table.CheckedTable fragment)
    (meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation FirstOrderContext.nil
      (RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).firstOrder source) :
    (table.answer meaning).exhibit = table.weightedCode :=
  rfl

theorem _root_.RePPL.Inference.Circuits.Discrete.Table.CheckedTable.weightedMeaning
    (table : RePPL.Inference.Circuits.Discrete.Table.CheckedTable fragment)
    (meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation FirstOrderContext.nil
      (RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).firstOrder source) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation FirstOrderContext.nil
      (.product (RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).firstOrder (.real .nonneg))
      table.weightedCode :=
  tableBlockMeaning (form := (RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).denseForm)
    (table.certificate meaning)

@[trust_claim] theorem
    _root_.RePPL.Inference.Circuits.Discrete.Table.CheckedTable.weighted_properlyWeighted
    (table : RePPL.Inference.Circuits.Discrete.Table.CheckedTable fragment)
    (meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation FirstOrderContext.nil
      (RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).firstOrder source) :
    Probability.Inference.ProperlyWeighted (meaning.kernel ())
      ((table.weightedMeaning meaning).kernel ()) := by
  obtain ⟨source, witness, weighted, sampled, realized⟩ :=
    Weighted.Law.view (RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).firstOrder
      (table.answer meaning)
  rw [← realized] at weighted
  exact weighted ()

end Closed

section Open

variable {context : Ctx} {grade : Grade} {source : Code context grade .bool}
  {fragment : RePPL.Inference.Circuits.Discrete.Fragment source}
  {environment : FirstOrderContext context} {α : Type} {parameters : Space α}
  {encoding : Encoding parameters environment}

/-- Both exact masses as a fold over the checked diagram, in the program's
own context: one step for each input of the circuit over a vector as wide as
the diagram's layout, reading the weights the free variables give when the
code runs. `literalCode` is the same count at a closed program, as a literal. -/
def _root_.RePPL.Inference.Circuits.Discrete.Table.CheckedTable.countCode
    (table : RePPL.Inference.Circuits.Discrete.Table.CheckedTable fragment) :
    Code context .prob Exact.Sampling.RuntimeBoolean.Masses :=
  RePPL.Inference.Circuits.Discrete.Fold.massesCode fragment.compile table.compilation

/-- The code certificate of a program in any first-order context, at any
encoding of parameters into it: the program's law at every encoded parameter
is the measure of the two masses `countCode` computes there. -/
@[trust_claim] noncomputable def
    _root_.RePPL.Inference.Circuits.Discrete.Table.CheckedTable.countCertificate
    (table : RePPL.Inference.Circuits.Discrete.Table.CheckedTable fragment)
    (meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment .bool source) :
    CodeCertificate environment .bool source encoding
      Exact.Sampling.RuntimeBoolean.form.toIntegralForm where
  table := RePPL.Inference.Circuits.Discrete.Fold.masses fragment.compile table.compilation environment _
  sourceMeaning := meaning
  tableLaw parameter := by
    change meaning.kernel (encoding.encode parameter) =
      Exact.Sampling.RuntimeBoolean.measure
        ((RePPL.Inference.Circuits.Discrete.Fold.masses fragment.compile table.compilation environment
          _).eval (encoding.encode parameter))
    have masses := RePPL.Inference.Circuits.Discrete.Fold.masses_weight table environment
      Exact.Sampling.RuntimeBoolean.form.toIntegralForm.table (encoding.encode parameter)
    apply Measure.ext_of_atoms Enumeration.bool.encode Enumeration.bool.encode_injective
      (fun _ => Space.discrete_measurable _)
    intro value
    cases value
    · rw [Exact.Sampling.RuntimeBoolean.pairMeasure_false]
      exact (table.weight_bool meaning _ false).symm.trans (congrArg Prod.fst masses).symm
    · rw [Exact.Sampling.RuntimeBoolean.pairMeasure_true]
      exact (table.weight_bool meaning _ true).symm.trans (congrArg Prod.snd masses).symm

end Open

section Dense

variable {context : Ctx} {grade : Grade} {ty : Ty} {source : Code context grade ty}
  {fragment : RePPL.Inference.Circuits.Discrete.Fragment source}
  {environment : FirstOrderContext context} {α : Type} {parameters : Space α}
  {encoding : Encoding parameters environment}

/-- Every outcome's exact mass as a fold over the checked diagram, in the
program's own context: a dense table over the tuples of Booleans and finite
values the program returns. One fold computes the vector, and each entry reads its outcome's
place in it. -/
def _root_.RePPL.Inference.Circuits.Discrete.Table.CheckedTable.tableCode
    (table : RePPL.Inference.Circuits.Discrete.Table.CheckedTable fragment) :
    Code context .prob ((RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).Dense (.real .nonneg)) :=
  RePPL.Inference.Circuits.Discrete.Fold.tableCode fragment.shape fragment.compile table.compilation

/-- The code certificate of a program that returns a tuple of Booleans and
finite values, in any
first-order context and at any encoding of parameters into it: the program's
law at every encoded parameter is the measure of the dense table `tableCode`
computes there. -/
@[trust_claim] noncomputable def
    _root_.RePPL.Inference.Circuits.Discrete.Table.CheckedTable.denseCertificate
    (table : RePPL.Inference.Circuits.Discrete.Table.CheckedTable fragment)
    (meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).firstOrder source) :
    CodeCertificate environment (RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).firstOrder
      source encoding
      (RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).denseForm.toIntegralForm where
  table :=
    RePPL.Inference.Circuits.Discrete.Fold.dense fragment.shape fragment.compile table.compilation
      environment _
  sourceMeaning := meaning
  tableLaw parameter := by
    change meaning.kernel (encoding.encode parameter) =
      (RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).measure
        (RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).firstOrder
        ((RePPL.Inference.Circuits.Discrete.Fold.dense fragment.shape fragment.compile table.compilation
          environment _).eval (encoding.encode parameter))
    apply Measure.ext_of_atoms fragment.shape.enumeration.encode
      fragment.shape.enumeration.encode_injective
      (fun value =>
        (RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).firstOrder.singleton_measurable value)
    intro value
    rw [Exact.Enumerate.Universe.measure_singleton]
    exact (table.weight_eq meaning _ value).symm.trans
      (RePPL.Inference.Circuits.Discrete.Fold.dense_weight table environment _ _ value).symm

end Dense

end RePPL.Inference.Reflection.Discrete.CheckedTable

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
