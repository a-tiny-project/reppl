module
public import RePPL.Inference.Exact.Integral.Kernel
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Exact.Encoded.Retained
public import RePPL.Inference.Exact.Enumerate.Counting
public import RePPL.Inference.Exact.Enumerate.Form
public import RePPL.Inference.Exact.Enumerate.Walk.Basic
public import RePPL.Inference.Exact.Blocks.Normalized
public import RePPL.Inference.Exact.Deterministic.Code
public import RePPL.Inference.Core.Rules
public import RePPL.Ch.Meaning.Safe.Rules
public import RePPL.Ch.Meaning.Safe.Values
meta import RePPL.Inference.Core.Rules
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # Exact producers from a table computed at run time

A table certificate states that a block's law, at every encoded parameter, is
the measure of a table that a Church value computes in the block's context, in
some table form. The producers here read the certificate once and are written
against the form alone: the integral of a Church test, the mass, the density
against a counting reference, the normalized sampler and the exact weighted
block. Each binds the table once, so the table
is computed once per run, and none of them evaluates the table while
elaborating. -/

set_option autoImplicit false

namespace RePPL.Inference.Exact.Blocks.TableBlock

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Exact.Presentation Exact.Encoded.Retained Exact.Plan Exact.Requests Exact.Encoded Probability.Measure Probability.Real Probability.Inference
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Enumerate.Form (IntegralForm DensityForm TableForm)

variable {α : Type} {parameters : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {ty : Ty} {result : FirstOrder ty} {grade : Grade} {block : Code context grade ty}
  {encoding : Encoding parameters environment}

/-- A block's law as a table computed at run time in `form`: at every encoded
parameter the block's kernel is the measure of the table value there.

`table` is a pure measurable program computing the table in the source's
free-variable context. `sourceMeaning` supplies the source program's safe
first-order kernel. `tableLaw` equates that kernel with the table's measure at
every parameter after `encoding` constructs its environment. `IntegralForm`
specifies the table representation and the laws of integrating against it.
The certificate permits a table whose size and entries depend on the input:
it does not require enumeration during proof checking. -/
structure TableCertificate (environment : FirstOrderContext context) (result : FirstOrder ty)
    (block : Code context grade ty) (encoding : Encoding parameters environment)
    (form : IntegralForm result) where
  table : ChurchValue environment form.table
  sourceMeaning : FirstOrderInterpretation environment result block
  tableLaw : ∀ parameter, sourceMeaning.kernel (encoding.encode parameter) =
    form.measure (table.eval (encoding.encode parameter))

namespace TableCertificate

section Integrals

variable {form : IntegralForm result}
  (certificate : TableCertificate environment result block encoding form)

/-- The constant test one, whose integral is the mass. -/
ch def one over context {ty : Ty} (outcome : ty) ⊢ ℝ≥0 := 1

theorem one_pure {context : Ctx} : Core.Pure (one (ty := ty) (context := context)) := rfl

theorem one_eval {context : Ctx} (input : Env base (ty :: context)) :
    ENNReal.finite ((one (ty := ty) (context := context)).eval base one_pure input) =
      ENNReal.one := by
  simp only [one, phrase_eval]
  exact congrArg ENNReal.finite NNReal.ofRat_one

/-- The integral of `test` against the table: the table bound once, then the
form's integral. The test reads the outcome and the runtime environment. -/
def integralCode (test : Val (ty :: context) (.real .nonneg)) : Val context (.real .nonneg) :=
  ch% let rows := certificate.table.value; form.expect test

theorem integralCode_pure {test : Val (ty :: context) (.real .nonneg)} (testPure : Core.Pure test) :
    Core.Pure (certificate.integralCode test) := by
  have body := form.expect_pure testPure
  have table := certificate.table.evidence.pure
  simp only [Core.Pure] at body table
  simp [integralCode, Core.Pure, Phrase.admitted, total_reads, body, table, form.table.total]

theorem integralCode_eval {test : Val (ty :: context) (.real .nonneg)} (testPure : Core.Pure test)
    (input : Env base context) :
    (certificate.integralCode test).eval base (certificate.integralCode_pure testPure) input =
      (form.expect test).eval base (form.expect_pure testPure)
        (certificate.table.eval input, input) := by
  simp only [integralCode, ChurchValue.eval, phrase_eval, Ty.share]

/-- The integral as a delivered value. -/
def integralValue {test : Val (ty :: context) (.real .nonneg)} (testPure : Core.Pure test) :
    ChurchValue environment (.real .nonneg) where
  value := certificate.integralCode test
  evidence :=
    ⟨certificate.integralCode_pure testPure,
      Meaning.Measurable.Evidence.valueMeasurable environment (.real .nonneg) _
        (certificate.integralCode_pure testPure)⟩

/-- The table's integral of `test` is the block's integral of `integrand` at
that parameter, where `test` reads `integrand` at every outcome and parameter. -/
theorem retained_integral_law {test : Val (ty :: context) (.real .nonneg)}
    (testPure : Core.Pure test) (integrand : α × ty.denote base → ENNReal)
    (reads : ∀ parameter outcome,
      ENNReal.finite (test.eval base testPure (outcome, encoding.encode parameter)) =
        integrand (parameter, outcome))
    (parameter : α) :
    ENNReal.finite ((certificate.integralValue testPure).eval (encoding.encode parameter)) =
      lintegral (certificate.sourceMeaning.kernel (encoding.encode parameter))
        (fun outcome => integrand (parameter, outcome)) := by
  change ENNReal.finite ((certificate.integralCode test).eval base
    (certificate.integralCode_pure testPure) (encoding.encode parameter)) = _
  rw [certificate.integralCode_eval testPure, form.expect_eval environment testPure,
    certificate.tableLaw]
  exact congrArg (lintegral _) (funext fun outcome => reads parameter outcome)

/-- The law at an integrand that does not read the parameter. -/
theorem integral_law {test : Val (ty :: context) (.real .nonneg)} (testPure : Core.Pure test)
    (integrand : ty.denote base → ENNReal)
    (reads : ∀ outcome input,
      ENNReal.finite (test.eval base testPure (outcome, input)) = integrand outcome)
    (parameter : α) :
    ENNReal.finite ((certificate.integralValue testPure).eval (encoding.encode parameter)) =
      lintegral (certificate.sourceMeaning.kernel (encoding.encode parameter)) integrand :=
  certificate.retained_integral_law testPure (fun point => integrand point.2)
    (fun _ outcome => reads outcome _) parameter

/-- The table's total is its mass. -/
theorem measure_univ (environment : FirstOrderContext context) (rows : form.Table.denote base)
    (input : Env base context) :
    form.measure rows Set.univ =
      ENNReal.finite ((form.expect one).eval base (form.expect_pure one_pure) (rows, input)) := by
  rw [form.expect_eval environment one_pure]
  simp only [one_eval]
  rw [lintegral_const, ENNReal.one_mul]

/-- The table, its mass and the integral of `test`, from one binding of the
table, so one call enumerates once. -/
def summaryCode (test : Val (ty :: context) (.real .nonneg)) :
    Val context (.product form.Table (.product (.real .nonneg) (.real .nonneg))) :=
  ch% let rows := certificate.table.value;
    (rows, (form.expect one, form.expect test))

theorem summaryCode_pure {test : Val (ty :: context) (.real .nonneg)} (testPure : Core.Pure test) :
    Core.Pure (certificate.summaryCode test) := by
  have mass := form.expect_pure (context := context) (one_pure (ty := ty))
  have body := form.expect_pure testPure
  have table := certificate.table.evidence.pure
  simp only [Core.Pure] at mass body table
  simp [summaryCode, Core.Pure, Phrase.admitted, Ty.total, mass, body, table, form.table.total]

theorem summaryCode_eval {test : Val (ty :: context) (.real .nonneg)} (testPure : Core.Pure test)
    (input : Env base context) :
    (certificate.summaryCode test).eval base (certificate.summaryCode_pure testPure) input =
      (certificate.table.eval input,
        (form.expect one).eval base (form.expect_pure one_pure)
          (certificate.table.eval input, input),
        (form.expect test).eval base (form.expect_pure testPure)
          (certificate.table.eval input, input)) := by
  simp only [summaryCode, ChurchValue.eval, phrase_eval, Var.get, Ty.share]

/-- The law of the one call, at every parameter: its table is the block's law,
its mass is the block's total, its integral is the block's integral of
`integrand` at that parameter. -/
@[trust_claim] theorem summary_law {test : Val (ty :: context) (.real .nonneg)}
    (testPure : Core.Pure test) (integrand : α × ty.denote base → ENNReal)
    (reads : ∀ parameter outcome,
      ENNReal.finite (test.eval base testPure (outcome, encoding.encode parameter)) =
        integrand (parameter, outcome))
    (parameter : α) :
    let summary := (certificate.summaryCode test).eval base (certificate.summaryCode_pure testPure)
      (encoding.encode parameter)
    certificate.sourceMeaning.kernel (encoding.encode parameter) = form.measure summary.1 ∧
      ENNReal.finite summary.2.1 =
        certificate.sourceMeaning.kernel (encoding.encode parameter) Set.univ ∧
      ENNReal.finite summary.2.2 =
        lintegral (certificate.sourceMeaning.kernel (encoding.encode parameter))
          (fun outcome => integrand (parameter, outcome)) := by
  intro summary
  have read : summary = _ := certificate.summaryCode_eval testPure (encoding.encode parameter)
  have kernel := certificate.tableLaw parameter
  refine ⟨by rw [read]; exact kernel, ?_, ?_⟩
  · rw [read, kernel]
    exact (measure_univ environment _ _).symm
  · rw [read]
    change ENNReal.finite ((form.expect test).eval base (form.expect_pure testPure) _) = _
    rw [form.expect_eval environment testPure, kernel]
    exact congrArg (lintegral _) (funext fun outcome => reads parameter outcome)

end Integrals

section Reads

variable {form : DensityForm result}
  (certificate : TableCertificate environment result block encoding form.toIntegralForm)

/-- The table's weight at the point bound at the head: the table bound once
above the point, then the form's read. -/
def densityCode : Val (ty :: context) (.real .nonneg) :=
  let table := (certificate.table.weaken result).value
  ch% point ⊢ let rows := table; form.read

theorem densityCode_pure : Core.Pure certificate.densityCode := by
  have body := form.read_pure (context := context)
  have table := (certificate.table.weaken result).evidence.pure
  simp only [Core.Pure] at body table
  simp [densityCode, Core.Pure, Phrase.admitted, total_reads, body, table, form.table.total]

/-- The density code reads the table's measure at the point. -/
theorem densityCode_eval (point : ty.denote base) (input : Env base context) :
    ENNReal.finite (certificate.densityCode.eval base certificate.densityCode_pure (point, input)) =
      form.measure (certificate.table.eval input) (Set.singleton point) := by
  simp only [densityCode, phrase_eval, Ty.share]
  change ENNReal.finite (form.read.eval base form.read_pure
    ((certificate.table.weaken result).eval (point, input), point, input)) = _
  rw [ChurchValue.weaken_eval, form.read_eval]

/-- The density as a delivered value over the point and the parameters. -/
def densityValue : ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg) where
  value := certificate.densityCode
  evidence :=
    ⟨certificate.densityCode_pure,
      Meaning.Measurable.Evidence.valueMeasurable _ (.real .nonneg) _ certificate.densityCode_pure⟩

end Reads

end TableCertificate

section Integrals

variable {form : IntegralForm result}

/-- The integral of a Church test, read from the table. -/
@[trust_claim] def tableIntegral
    (certificate : TableCertificate environment result block encoding form)
    {test : Val (ty :: context) (.real .nonneg)} (testPure : Core.Pure test)
    (integrand : (Ch.Meaning.Space.Types.space ty).Carrier → ENNReal)
    (measurable : ENNRealMeasurable
      (Probability.QuasiBorel.Space.toMeasurable (Ch.Meaning.Space.Types.space ty)) integrand)
    (reads : ∀ outcome input,
      ENNReal.finite (test.eval base testPure (outcome, input)) =
        integrand (Ch.Meaning.Space.Comparison.ofAtomic result outcome)) :
    _root_.RePPL.Inference.Exact.Encoded.IntegralAnswer parameters environment block integrand encoding :=
  _root_.RePPL.Inference.Exact.Integral.Kernel.atLaw (e := environment) (o := result) (encode := encoding.encode)
    (measurable := encoding.measurable)
    ⟨certificate.integralValue testPure, law_view_of certificate.sourceMeaning
      ⟨fun parameter =>
          lintegral (certificate.sourceMeaning.kernel (encoding.encode parameter))
            (fun atom => integrand (Ch.Meaning.Space.Comparison.ofAtomic result atom)),
        fun _ => rfl, certificate.integral_law testPure _ reads⟩⟩
    measurable

/-- The mass: the table's integral of one.

From a `TableCertificate`, this constructs a pure scalar program and proof
that its value is the source block's total mass at every encoded parameter.
The certificate supplies source meaning and equality with the computed table.
Its `IntegralForm` supplies an exact integration operation, here applied to
the constant-one function. The table is computed once per evaluation of the
delivered scalar, and its total can be zero. -/
@[trust_claim] def tableMass
    (certificate : TableCertificate environment result block encoding form := by assumption) :
    _root_.RePPL.Inference.Exact.Encoded.MassAnswer parameters environment block encoding where
  exhibit := Exact.Law.Continuous.Law.Scalar.ofChurchValue (environment := environment) <|
    certificate.integralValue TableCertificate.one_pure
  holds := (Exact.Integral.Kernel.massToLaw (e := environment) (o := result)
      (encode := encoding.encode) (measurable := encoding.measurable) ⟨_,
    law_view_of certificate.sourceMeaning
    ⟨fun parameter =>
        lintegral (certificate.sourceMeaning.kernel (encoding.encode parameter))
          (fun _ => ENNReal.one),
      fun _ => rfl,
      certificate.integral_law TableCertificate.one_pure _ fun _ _ => TableCertificate.one_eval _⟩⟩).holds

/-- The integral of a Church test that reads the runtime parameters as well as
the outcome, so the integrand can vary at run time. -/
@[trust_claim] def tableRetainedIntegral
    (certificate : TableCertificate environment result block encoding form)
    {test : Val (ty :: context) (.real .nonneg)} (testPure : Core.Pure test)
    (integrand : α × ty.denote base → ENNReal)
    (measurable : ENNRealMeasurable (Space.product parameters result.space) integrand)
    (reads : ∀ parameter outcome,
      ENNReal.finite (test.eval base testPure (outcome, encoding.encode parameter)) =
        integrand (parameter, outcome)) :
    ChurchRetainedIntegralAnswer parameters environment result block integrand encoding :=
  retainedIntegralAnswer certificate.sourceMeaning measurable
    (fun parameter => (certificate.retained_integral_law testPure integrand reads parameter).symm)
    ⟨certificate.integralValue testPure, fun _ => rfl⟩

end Integrals

section Reads

variable {form : DensityForm result}

/-- The density against a reference that counts at every parameter: the
table's weight at the point. Every measure is its point masses against such a
reference, and the block's law is the table's measure. -/
@[trust_claim] def tableDensity
    (certificate : TableCertificate environment result block encoding form.toIntegralForm)
    {reference : Kernel parameters result.space}
    (counts : ∀ parameter, Measure.Counts (reference parameter)) :
    Encoded.ChurchDensityAnswer parameters environment result grade block reference encoding where
  exhibit := certificate.densityValue
  holds := by
    refine law_view_of certificate.sourceMeaning
      ⟨fun parameter point =>
          ENNReal.finite (certificate.densityValue.eval (point, encoding.encode parameter)),
        ⟨?_, fun parameter => ?_⟩, fun _ _ => rfl⟩
    · exact ennreal_of_nnreal_measurable ((MeasurableMap.comp
        certificate.densityValue.evidence.measurable
        (stepInput_measurable result encoding.encode encoding.measurable)))
    · rw [Kernel.precomp_apply, certificate.tableLaw]
      have reads : (fun point =>
            ENNReal.finite (certificate.densityValue.eval (point, encoding.encode parameter))) =
          fun point =>
            form.measure (certificate.table.eval (encoding.encode parameter))
              (Set.singleton point) := funext fun point => certificate.densityCode_eval point _
      have counted :=
        counts parameter (form.measure (certificate.table.eval (encoding.encode parameter)))
      rw [← reads] at counted
      exact counted

/-- The density against the stock reference of a discrete type, which
counts. -/
@[trust_claim] def tableStockDensity
    (certificate : TableCertificate environment result block encoding form.toIntegralForm)
    (space : Enumerate.Discrete ty) :
    Encoded.ChurchDensityAnswer parameters environment result grade block
      (Carrier.Stock.stockReference parameters result space.stock_supported) encoding where
  exhibit := certificate.densityValue
  holds := (tableDensity certificate fun _ => space.stock_counts space.stock_supported).holds

end Reads

section Draws

variable {form : TableForm result}

/-- A block's law as a table that deterministic code computes at run time: at
every encoded parameter the block's kernel is the measure of the table the
code's law is the point mass at.

A `TableCertificate` is the case where the code returns a value. A table that
only code can compute, a fold whose state is a tensor, has this certificate
and no other. The sampler and the weighted block bind the table once and read
it, so they need no more than this. -/
structure CodeCertificate (environment : FirstOrderContext context) (result : FirstOrder ty)
    (block : Code context grade ty) (encoding : Encoding parameters environment)
    (form : IntegralForm result) where
  table : Deterministic.ChurchCode environment form.table
  sourceMeaning : FirstOrderInterpretation environment result block
  tableLaw : ∀ parameter, sourceMeaning.kernel (encoding.encode parameter) =
    form.measure (table.eval (encoding.encode parameter))

/-- A table computed by a value is computed by the code returning it. -/
noncomputable def TableCertificate.toCode {form : IntegralForm result}
    (certificate : TableCertificate environment result block encoding form) :
    CodeCertificate environment result block encoding form where
  table := certificate.table.toChurchCode
  sourceMeaning := certificate.sourceMeaning
  tableLaw := certificate.tableLaw

/-- Bind the table once beneath the normalizer and draw from it. -/
def codeSamplerCode
    (certificate : CodeCertificate environment result block encoding form.toIntegralForm) :
    Code ((.real .nonneg) :: context) .prob ty :=
  ch% weight ⊢ do
    let table ← certificate.table.code
    form.draw

theorem codeSamplerMeaning
    (certificate : CodeCertificate environment result block encoding form.toIntegralForm) :
    FirstOrderInterpretation (FirstOrderContext.cons (.real .nonneg) environment) result
      (codeSamplerCode certificate) :=
  (certificate.table.weaken (.real .nonneg)).meaning.bind
    (form.drawMeaning (FirstOrderContext.cons (.real .nonneg) environment))

/-- The normalized sampler over a table that code computes: the draw is the
normalized table wherever the block's law can be normalized. -/
@[trust_claim] def codeSampler
    (certificate : CodeCertificate environment result block encoding
      form.toIntegralForm := by assumption) :
    ExactBlock.Encoded.NormalizedAnswer parameters environment block encoding where
  exhibit := codeSamplerCode certificate
  holds := by
    refine (ExactBlock.Law.toLaw (result := result) (encoding := encoding) ⟨_, ?_⟩).holds
    let source := certificate.sourceMeaning.rename (Renaming.weaken (.real .nonneg))
      (FirstOrderContext.cons (.real .nonneg) environment)
    let delivered := codeSamplerMeaning certificate
    refine law_view_of
      (measurable := (Encoding.extend (.real .nonneg) (inner := encoding)).measurable) source
      ⟨delivered.kernel.precomp (Encoding.extend (.real .nonneg) (inner := encoding)).encode
          (Encoding.extend (.real .nonneg) (inner := encoding)).measurable,
        fun point _ defined => ?_, ⟨delivered, rfl⟩⟩
    obtain ⟨parameter, normalizer⟩ := point
    let input := encoding.encode parameter
    have sourceLaw : source.kernel (normalizer, input) =
        form.measure (certificate.table.eval input) := by
      rw [FirstOrderInterpretation.kernel_rename_apply source certificate.sourceMeaning,
        Renaming.eval_weaken, certificate.tableLaw]
    change Measure.IsNormalizable (source.kernel (normalizer, input)) at defined
    change delivered.kernel (normalizer, input) =
      Measure.normalize (source.kernel (normalizer, input)) defined
    have reads := FirstOrderInterpretation.kernel_bind_point form.table delivered
      (certificate.table.weaken (.real .nonneg)).meaning
      (form.drawMeaning (FirstOrderContext.cons (.real .nonneg) environment))
      ((certificate.table.weaken (.real .nonneg)).law (normalizer, input))
    refine reads.trans ?_
    change (form.drawMeaning (FirstOrderContext.cons (.real .nonneg) environment)).kernel
      (certificate.table.eval input, normalizer, input) = _
    have tableDefined : Measure.IsNormalizable (form.measure (certificate.table.eval input)) :=
      sourceLaw ▸ defined
    refine (Measure.normalize_eq_of_smul_eq _ tableDefined _
        (form.draw_kernel (FirstOrderContext.cons (.real .nonneg) environment)
          (certificate.table.eval input) (normalizer, input))).symm.trans
      ?_
    exact Measure.normalize_congr sourceLaw.symm _ _

/-- Bind the table once beneath the normalizer and draw from it. -/
def tableSamplerCode
    (certificate : TableCertificate environment result block encoding form.toIntegralForm) :
    Code ((.real .nonneg) :: context) .prob ty :=
  ch% normalizer ⊢ do
    let rows := certificate.table.value
    form.draw

/-- The normalized sampler: the draw is the normalized table wherever the
block's law can be normalized.

The certificate equates the block's measure with a table computed from the
input. `TableForm` supplies a probability sampler and a proof that multiplying
its law by the table's mass reconstructs that measure. The returned answer
has the extra candidate-normalizer input required by `NormalizedAnswer`.
Its contract identifies the draw with the normalized source law whenever
that candidate is the source's finite nonzero mass. Zero-mass contexts carry
no normalization equality. -/
@[trust_claim] def tableSampler
    (certificate : TableCertificate environment result block encoding
      form.toIntegralForm := by assumption) :
    ExactBlock.Encoded.NormalizedAnswer parameters environment block encoding where
  exhibit := tableSamplerCode certificate
  holds := (codeSampler certificate.toCode).holds

end Draws

section Law

/-- A supplied table certificate precedes computed finite reflection and sits
below a dedicated runtime table certificate. -/
def tableMassRank : Core.Rules.PolicyRank := { category := .exact, value := 1400 }

/-- A supplied table sampler certificate precedes computed finite samplers and
sits below a dedicated runtime table sampler certificate. -/
def tableSamplerRank : Core.Rules.PolicyRank := { category := .exactSampler, value := 1400 }

/-- A block's law as a table computed at run time in `form` at every
environment, stated directly on the general quasi-Borel law without a
`FirstOrderContext` premise. -/
structure TableCertificateAt {context : Ctx} {ty : Ty} (result : FirstOrder ty)
    {grade : Grade} (block : Code context grade ty) (form : IntegralForm result) where
  table : Val context form.Table
  tablePure : Core.Pure table
  sourceSafe : Meaning.Safe block Set.univ
  tableLaw : ∀ input,
    Meaning.FirstOrder.Values.lawMeasure grade result
        (Meaning.Safe.Meaning.meaning block sourceSafe input) =
      form.measure
        (Meaning.Space.Comparison.toAtomic form.table
          (Meaning.Safe.Meaning.meaning table (Meaning.Safe.of_pure tablePure _) input))

/-- Rename a closed one-table context into a table bound above any context. -/
def tableHeadRenaming {tableTy : Ty} {context : Ctx} : Renaming [tableTy] (tableTy :: context)
  | _, .head => .head

/-- Rename a closed table-and-point context into a table and point bound above
any context. -/
def tablePointRenaming {tableTy ty : Ty} {context : Ctx} :
    Renaming [tableTy, ty] (tableTy :: ty :: context)
  | _, .head => .head
  | _, .tail .head => .tail .head

namespace TableCertificateAt

/-- Specialize an every-environment table certificate to any first-order
encoding. -/
@[trust_claim] noncomputable def toTableCertificate {α : Type} {parameters : Space α}
    {context : Ctx} (environment : FirstOrderContext context) {ty : Ty} {result : FirstOrder ty}
    {grade : Grade} {block : Code context grade ty} {form : IntegralForm result}
    (encoding : Encoding parameters environment)
    (certificate : TableCertificateAt result block form) :
    TableCertificate environment result block encoding form where
  table :=
    ⟨certificate.table, certificate.tablePure,
      Meaning.Measurable.Evidence.valueMeasurable environment form.table _ certificate.tablePure⟩
  sourceMeaning := ⟨certificate.sourceSafe⟩
  tableLaw parameter := by
    rw [FirstOrderInterpretation.kernel_apply]
    exact (certificate.tableLaw _).trans
      (congrArg form.measure
        (Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic environment form.table certificate.table
          certificate.tablePure (Meaning.Safe.of_pure certificate.tablePure _)
          (encoding.encode parameter)))

/-- Lift a closed-encoding first-order table certificate to every environment. -/
@[trust_claim] noncomputable def ofTableCertificate {context : Ctx}
    {environment : FirstOrderContext context} {ty : Ty} {result : FirstOrder ty}
    {grade : Grade} {block : Code context grade ty} {form : IntegralForm result}
    (certificate : TableCertificate environment result block (Encoding.closed environment) form) :
    TableCertificateAt result block form where
  table := certificate.table.value
  tablePure := certificate.table.evidence.pure
  sourceSafe := certificate.sourceMeaning.safe
  tableLaw input := by
    have eq := certificate.tableLaw
      (Meaning.FirstOrder.Values.toAtomicEnvironment environment input)
    rw [FirstOrderInterpretation.kernel_apply] at eq
    change Meaning.FirstOrder.Values.lawMeasure grade result
        (Meaning.Safe.Meaning.meaning block certificate.sourceMeaning.safe
          (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment
            (Meaning.FirstOrder.Values.toAtomicEnvironment environment input))) = _ at eq
    rw [Meaning.FirstOrder.Values.ofAtomicEnvironment_toAtomicEnvironment] at eq
    exact eq.trans
      (congrArg form.measure
        (Meaning.Safe.FirstOrder.toAtomic_meaning environment form.table certificate.table.value
          certificate.table.evidence.pure
          (Meaning.Safe.of_pure certificate.table.evidence.pure _) input).symm)

section Integrals

variable {context : Ctx} {ty : Ty} {result : FirstOrder ty} {grade : Grade}
  {block : Code context grade ty} {form : IntegralForm result}
  (certificate : TableCertificateAt result block form)

/-- Integral of a closed nonnegative observable against the table, computed by
binding the table once in any context. -/
def expectClosedCode (test : Val [ty] (.real .nonneg)) : Val context (.real .nonneg) :=
  let expected := (form.expect (context := []) test).rename tableHeadRenaming
  ch%
    let table := certificate.table
    expected

theorem expectClosedCode_pure {test : Val [ty] (.real .nonneg)} (testPure : Core.Pure test) :
    Core.Pure (certificate.expectClosedCode test) := by
  have body : Core.Pure ((form.expect (context := []) test).rename
      (tableHeadRenaming (context := context))) :=
    (Phrase.admitted_rename _ _).trans (form.expect_pure testPure)
  have table := certificate.tablePure
  simp only [Core.Pure] at body table
  simp [expectClosedCode, Core.Pure, Phrase.admitted, Ty.total, body, table, form.table.total]

/-- Scalar delivering the exact integral of a closed observable against the
table in any context. -/
def expectClosedScalar {test : Val [ty] (.real .nonneg)} (testPure : Core.Pure test) :
    Exact.Law.Continuous.Law.Scalar context where
  value := certificate.expectClosedCode test
  executable := certificate.expectClosedCode_pure testPure

/-- Evaluating the closed-observable table integral at any environment gives
the exact integral of the observable against the block's law. -/
@[trust_claim] theorem expectClosedCode_meaning {test : Val [ty] (.real .nonneg)}
    (testPure : Core.Pure test) (input : (Meaning.Space.Types.environment context).Carrier) :
    ENNReal.finite ((certificate.expectClosedScalar testPure).eval input) =
      lintegral
        (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty)
          (Meaning.Safe.Meaning.meaning block certificate.sourceSafe input)).val
        (Exact.Encoded.Observable.lawIntegrand test testPure) := by
  let closedBody : Val [form.Table] (.real .nonneg) := form.expect (context := []) test
  have closedPure : Core.Pure closedBody := form.expect_pure testPure
  have renamedPure : Core.Pure (closedBody.rename (tableHeadRenaming (context := context))) :=
    (Phrase.admitted_rename _ _).trans closedPure
  have lamPure : Core.Pure
      (Phrase.lam (closedBody.rename (tableHeadRenaming (context := context)))) := by
    simp only [Core.Pure] at renamedPure
    simp [Core.Pure, Phrase.admitted, Ty.total, form.table.total, renamedPure]
  have tableSafe := Meaning.Safe.of_pure certificate.tablePure Set.univ
  have renamedSafe := Meaning.Safe.of_pure renamedPure Set.univ
  have lamSafe := Meaning.Safe.of_pure lamPure Set.univ
  have closedSafe := Meaning.Safe.of_pure closedPure Set.univ
  have step1 : (certificate.expectClosedScalar testPure).eval input =
      Meaning.Safe.Meaning.meaning closedBody closedSafe
        (Meaning.Safe.Meaning.meaning certificate.table tableSafe input, ()) := by
    rw [Exact.Law.Continuous.Law.Scalar.eval]
    change Meaning.Safe.Meaning.meaning
        (Phrase.app (.lam (closedBody.rename tableHeadRenaming)) certificate.table)
        (Meaning.Safe.app lamSafe tableSafe) input = _
    rw [Meaning.Safe.Values.app_apply _ _ _ lamSafe tableSafe input,
      Meaning.Safe.Values.lam_apply _ lamSafe renamedSafe input
        (Meaning.Safe.Meaning.meaning certificate.table tableSafe input)]
    exact Meaning.Safe.Meaning.rename_at closedBody closedSafe tableHeadRenaming renamedSafe
      (Meaning.Safe.Meaning.meaning certificate.table tableSafe input, input)
      (Meaning.Safe.Meaning.meaning certificate.table tableSafe input, ())
      fun boundVar => by
        cases boundVar with
        | head => rfl
        | tail empty => nomatch empty
  have tableEnv : FirstOrderContext [form.Table] := FirstOrderContext.cons form.table .nil
  have step2 : Meaning.Safe.Meaning.meaning closedBody closedSafe
        (Meaning.Safe.Meaning.meaning certificate.table tableSafe input, ()) =
      closedBody.eval base closedPure
        (Meaning.Space.Comparison.toAtomic form.table
          (Meaning.Safe.Meaning.meaning certificate.table tableSafe input), ()) :=
    Meaning.Safe.FirstOrder.toAtomic_meaning tableEnv (.real .nonneg) closedBody closedPure
      closedSafe (Meaning.Safe.Meaning.meaning certificate.table tableSafe input, ())
  rw [step1, step2, form.expect_eval (context := []) True.intro testPure,
    ← certificate.tableLaw input, ← Meaning.FirstOrder.Values.lawMeasure_embed,
    Meaning.FirstOrder.Values.lawMeasure_eq]
  refine (lintegral_map _ _ (Meaning.FirstOrder.Values.toAtomic_measurable result)
      (Exact.Integral.Kernel.churchIntegrand_measurable result test testPure)).trans ?_
  refine lintegral_congr _ fun value => ?_
  exact (Exact.Integral.Kernel.lawIntegrand_ofAtomic result test testPure
      (Meaning.Space.Comparison.toAtomic result value)).symm.trans
    (congrArg (Exact.Encoded.Observable.lawIntegrand test testPure)
      (Meaning.Space.Comparison.ofAtomic_toAtomic result value))

end Integrals

section Reads

variable {context : Ctx} {ty : Ty} {result : FirstOrder ty} {grade : Grade}
  {block : Code context grade ty} {form : DensityForm result}
  (certificate : TableCertificateAt result block form.toIntegralForm)

/-- Point-weight code reading the table's measure at the head point in any
context, binding the table once. -/
def densityCodeAt : Val (ty :: context) (.real .nonneg) :=
  let read := (form.read (context := [])).rename tablePointRenaming
  ch% point ⊢
    let table := certificate.table
    read

theorem densityCodeAt_pure : Core.Pure certificate.densityCodeAt := by
  have body : Core.Pure ((form.read (context := [])).rename
      (tablePointRenaming (context := context))) :=
    (Phrase.admitted_rename _ _).trans (form.read_pure (context := []))
  have table : Core.Pure (certificate.table.weaken ty) :=
    (Phrase.admitted_rename _ _).trans certificate.tablePure
  simp only [Core.Pure] at body table
  simp [densityCodeAt, Core.Pure, Phrase.admitted, Ty.total, body, table, form.table.total]

/-- Scalar delivering the table's point weight over `(ty :: context)` in any
context. -/
def densityScalarAt : Exact.Law.Continuous.Law.Scalar (ty :: context) where
  value := certificate.densityCodeAt
  executable := certificate.densityCodeAt_pure

/-- Evaluating the table point-weight scalar at any point and environment gives
the table measure's mass at the point's singleton. -/
@[trust_claim] theorem densityCodeAt_meaning (point : (Meaning.Space.Types.space ty).Carrier)
    (input : (Meaning.Space.Types.environment context).Carrier) :
    ENNReal.finite (certificate.densityScalarAt.eval (point, input)) =
      form.measure
        (Meaning.Space.Comparison.toAtomic form.table
          (Meaning.Safe.Meaning.meaning certificate.table
            (Meaning.Safe.of_pure certificate.tablePure _) input))
        (Set.singleton (Meaning.Space.Comparison.toAtomic result point)) := by
  let closedRead : Val [form.Table, ty] (.real .nonneg) := form.read (context := [])
  have closedPure : Core.Pure closedRead := form.read_pure (context := [])
  have renamedPure : Core.Pure (closedRead.rename (tablePointRenaming (context := context))) :=
    (Phrase.admitted_rename _ _).trans closedPure
  have lamPure : Core.Pure
      (Phrase.lam (closedRead.rename (tablePointRenaming (context := context)))) := by
    simp only [Core.Pure] at renamedPure
    simp [Core.Pure, Phrase.admitted, Ty.total, form.table.total, renamedPure]
  have tableWeakPure : Core.Pure (certificate.table.weaken ty) :=
    (Phrase.admitted_rename _ _).trans certificate.tablePure
  have tableSafe := Meaning.Safe.of_pure certificate.tablePure Set.univ
  have tableWeakSafe := Meaning.Safe.of_pure tableWeakPure Set.univ
  have renamedSafe := Meaning.Safe.of_pure renamedPure Set.univ
  have lamSafe := Meaning.Safe.of_pure lamPure Set.univ
  have closedSafe := Meaning.Safe.of_pure closedPure Set.univ
  have step1 : certificate.densityScalarAt.eval (point, input) =
      Meaning.Safe.Meaning.meaning closedRead closedSafe
        (Meaning.Safe.Meaning.meaning certificate.table tableSafe input, point, ()) := by
    rw [Exact.Law.Continuous.Law.Scalar.eval]
    change Meaning.Safe.Meaning.meaning
        (Phrase.app (.lam (closedRead.rename tablePointRenaming)) (certificate.table.weaken ty))
        (Meaning.Safe.app lamSafe tableWeakSafe) (point, input) = _
    rw [Meaning.Safe.Values.app_apply _ _ _ lamSafe tableWeakSafe (point, input),
      Meaning.Safe.Values.lam_apply _ lamSafe renamedSafe (point, input),
      Meaning.Safe.Meaning.weaken certificate.table tableSafe tableWeakSafe point input]
    exact Meaning.Safe.Meaning.rename_at closedRead closedSafe tablePointRenaming renamedSafe
      (Meaning.Safe.Meaning.meaning certificate.table tableSafe input, point, input)
      (Meaning.Safe.Meaning.meaning certificate.table tableSafe input, point, ())
      fun boundVar => by
        cases boundVar with
        | head => rfl
        | tail rest =>
            cases rest with
            | head => rfl
            | tail empty => nomatch empty
  have readEnv : FirstOrderContext [form.Table, ty] :=
    FirstOrderContext.cons form.table (FirstOrderContext.cons result .nil)
  have step2 : Meaning.Safe.Meaning.meaning closedRead closedSafe
        (Meaning.Safe.Meaning.meaning certificate.table tableSafe input, point, ()) =
      closedRead.eval base closedPure
        (Meaning.Space.Comparison.toAtomic form.table
          (Meaning.Safe.Meaning.meaning certificate.table tableSafe input),
          Meaning.Space.Comparison.toAtomic result point, ()) :=
    Meaning.Safe.FirstOrder.toAtomic_meaning readEnv (.real .nonneg) closedRead closedPure
      closedSafe (Meaning.Safe.Meaning.meaning certificate.table tableSafe input, point, ())
  rw [step1, step2]
  exact form.read_eval (context := []) _ _ ()

end Reads

section Draws

variable {context : Ctx} {ty : Ty} {result : FirstOrder ty} {grade : Grade}
  {block : Code context grade ty} {form : TableForm result}
  (certificate : TableCertificateAt result block form.toIntegralForm)

/-- Bind the table once beneath the candidate normalizer and draw from it in
any context. -/
def samplerCodeAt : Code ((.real .nonneg) :: context) .prob ty :=
  let draw := (form.draw (context := [])).rename tableHeadRenaming
  ch% weight ⊢ do
    let table ← pure certificate.table
    draw

/-- The law-level table sampler is safe at every environment. -/
theorem samplerCodeAt_safe : Meaning.Safe certificate.samplerCodeAt Set.univ :=
  Meaning.Safe.Meaning.bind_safe _ _
    (Meaning.Safe.ret
      (Meaning.Safe.of_pure ((Phrase.admitted_rename _ _).trans certificate.tablePure) _))
    (Meaning.Safe.safe_restrict _ (fun _ _ => trivial)
      (Meaning.Safe.rename _ tableHeadRenaming
        (form.drawMeaning (context := []) True.intro).safe))

end Draws

end TableCertificateAt

/-- Law-level exact nonnegative observable integral rule (`Integral block test`)
from a `TableCertificateAt` at any parameter encoding, without requiring a
first-order context. -/
@[api rules, algorithm tableMassRank, trust_claim] def tableObservableIntegralAt
    {X : Core.Law.QSpace} {context : Ctx}
    {encode : Probability.QuasiBorel.Hom X (Meaning.Space.Types.environment context)}
    {ty : Ty} {result : FirstOrder ty} {grade : Grade} {block : Code context grade ty}
    {form : IntegralForm result}
    (test : Val [ty] (.real .nonneg)) (testPure : Core.Pure test := by rfl)
    (certificate : TableCertificateAt result block form := by assumption) :
    Exact.Law.Continuous.Law.IntegralAnswer encode block
      (Exact.Encoded.Observable.lawIntegrand test testPure) :=
  Exact.Law.Continuous.Law.integralAnswer block certificate.sourceSafe
    (fun parameter => (certificate.expectClosedCode_meaning testPure (encode parameter)).symm)
    ⟨certificate.expectClosedScalar testPure, fun _ => rfl⟩

/-- Law-level exact total-mass rule (`Mass block`) from a `TableCertificateAt`
at any parameter encoding, without requiring a first-order context. -/
@[api rules, algorithm tableMassRank, trust_claim] def tableMassAt
    {X : Core.Law.QSpace} {context : Ctx}
    {encode : Probability.QuasiBorel.Hom X (Meaning.Space.Types.environment context)}
    {ty : Ty} {result : FirstOrder ty} {grade : Grade} {block : Code context grade ty}
    {form : IntegralForm result}
    (certificate : TableCertificateAt result block form := by assumption) :
    Exact.Law.Continuous.Law.IntegralAnswer encode block fun _ => ENNReal.one :=
  Exact.Integral.Law.reintegrand
    (tableObservableIntegralAt (encode := encode)
      (TableCertificate.one (context := []) (ty := ty)) TableCertificate.one_pure certificate)
    fun outcome => by
      have eq := Exact.Integral.Kernel.lawIntegrand_ofAtomic result
        (TableCertificate.one (context := []) (ty := ty)) TableCertificate.one_pure
        (Meaning.Space.Comparison.toAtomic result outcome)
      rw [Meaning.Space.Comparison.ofAtomic_toAtomic] at eq
      exact eq.trans (TableCertificate.one_eval (context := []) _)

/-- Law-level exact conditional normalized-sampler rule (`NormalizedSampler
block`) from a `TableCertificateAt` for a `TableForm`, at any parameter encoding
without requiring a first-order context. -/
@[api rules, algorithm tableSamplerRank, trust_claim] def tableSamplerAt
    {X : Core.Law.QSpace} {context : Ctx}
    {encode : Probability.QuasiBorel.Hom X (Meaning.Space.Types.environment context)}
    {ty : Ty} {result : FirstOrder ty} {grade : Grade} {block : Code context grade ty}
    {form : TableForm result}
    (certificate : TableCertificateAt result block form.toIntegralForm := by assumption) :
    Core.Law.LawAnswer (Exact.Normalized.Law.normalizedAt encode ty)
      (block.weaken (.real .nonneg)) where
  exhibit := certificate.samplerCodeAt
  holds := by
    have sourceSafe := Meaning.Safe.rename block (Renaming.weaken (.real .nonneg))
      certificate.sourceSafe
    have samplerSafe := certificate.samplerCodeAt_safe
    refine ⟨_, _, Core.Law.lawDenotation _ sourceSafe, fun point guard => ?_, ⟨samplerSafe, rfl⟩⟩
    obtain ⟨normalizer, parameter⟩ := point
    obtain ⟨_, ready⟩ := guard
    show Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space ty)
        (Meaning.Safe.Meaning.meaning certificate.samplerCodeAt samplerSafe
          (normalizer, encode parameter)) =
      Probability.QuasiBorel.SFinite.rescale (Meaning.Space.Types.space ty)
        (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty)
          (Meaning.Safe.Meaning.meaning (block.weaken (.real .nonneg)) sourceSafe
            (normalizer, encode parameter)))
    apply Meaning.FirstOrder.Values.lawMeasure_injective .sfin result
    have viewed : (Meaning.FirstOrder.Values.lawMeasure .sfin result
        (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty)
          (Meaning.Safe.Meaning.meaning (block.weaken (.real .nonneg)) sourceSafe
            (normalizer, encode parameter)))).IsNormalizable :=
      (Exact.Normalized.Kernel.normalizable_iff result _).mpr ready
    rw [Exact.Normalized.Kernel.lawMeasure_rescale result _ viewed]
    have tableSafe := Meaning.Safe.of_pure certificate.tablePure Set.univ
    have tableWeakPure : Core.Pure (certificate.table.weaken (.real .nonneg)) :=
      (Phrase.admitted_rename _ _).trans certificate.tablePure
    have tableWeakSafe := Meaning.Safe.of_pure tableWeakPure Set.univ
    have tableRetSafe : Meaning.Safe (.ret (certificate.table.weaken (.real .nonneg)))
        Set.univ :=
      Meaning.Safe.ret tableWeakSafe
    have closedDrawSafe := (form.drawMeaning (context := []) True.intro).safe
    have renamedDrawSafe := Meaning.Safe.rename (form.draw (context := []))
      (tableHeadRenaming (context := (.real .nonneg) :: context)) closedDrawSafe
    let tableSem := Meaning.Safe.Meaning.meaning certificate.table tableSafe (encode parameter)
    let tableAtom := Meaning.Space.Comparison.toAtomic form.table tableSem
    have sourceEq :
        Meaning.FirstOrder.Values.lawMeasure .sfin result
            (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty)
              (Meaning.Safe.Meaning.meaning (block.weaken (.real .nonneg)) sourceSafe
                (normalizer, encode parameter))) =
          form.measure tableAtom := by
      rw [Meaning.FirstOrder.Values.lawMeasure_embed,
        Meaning.Safe.Meaning.weaken block certificate.sourceSafe sourceSafe normalizer
          (encode parameter)]
      exact certificate.tableLaw (encode parameter)
    have bindEq :
        Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space ty)
            (Meaning.Safe.Meaning.meaning certificate.samplerCodeAt samplerSafe
              (normalizer, encode parameter)) =
          Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space ty)
            (Meaning.Safe.Meaning.meaning (form.draw (context := [])) closedDrawSafe
              (tableSem, ())) := by
      have bindSafe : Meaning.Safe
          (.bind (.ret (certificate.table.weaken (.real .nonneg)))
            ((form.draw (context := [])).rename tableHeadRenaming)) Set.univ :=
        Meaning.Safe.Meaning.bind_safe _ _ tableRetSafe
          (Meaning.Safe.safe_restrict _ (fun _ _ => trivial) renamedDrawSafe)
      change Meaning.Space.Monad.Laws.embed (Grade.prob.join Grade.prob) (Meaning.Space.Types.space ty)
          (Meaning.Safe.Meaning.meaning
            (.bind (.ret (certificate.table.weaken (.real .nonneg)))
              ((form.draw (context := [])).rename tableHeadRenaming))
            bindSafe (normalizer, encode parameter)) = _
      rw [Meaning.Safe.Meaning.bind_embed_everywhere _ _ bindSafe tableRetSafe renamedDrawSafe,
        Meaning.Safe.Rules.ret_everywhere_of _ tableRetSafe tableWeakSafe,
        Meaning.Space.Laws.embed_unit, Probability.QuasiBorel.SFinite.pure_bind]
      change Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space ty)
          (Meaning.Safe.Meaning.meaning ((form.draw (context := [])).rename tableHeadRenaming)
            renamedDrawSafe
            (Meaning.Safe.Meaning.meaning (certificate.table.weaken (.real .nonneg))
              tableWeakSafe (normalizer, encode parameter), normalizer, encode parameter)) = _
      rw [Meaning.Safe.Meaning.weaken certificate.table tableSafe tableWeakSafe normalizer
          (encode parameter)]
      exact congrArg (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space ty))
        (Meaning.Safe.Meaning.rename_at (form.draw (context := [])) closedDrawSafe tableHeadRenaming
          renamedDrawSafe (tableSem, normalizer, encode parameter) (tableSem, ())
          fun boundVar => by
            cases boundVar with
            | head => rfl
            | tail empty => nomatch empty)
    rw [bindEq, Meaning.FirstOrder.Values.lawMeasure_embed]
    have drawRead :
        Meaning.FirstOrder.Values.lawMeasure .prob result
            (Meaning.Safe.Meaning.meaning (form.draw (context := [])) closedDrawSafe
              (tableSem, ())) =
          (form.drawMeaning (context := []) True.intro).kernel (tableAtom, ()) := by
      rw [FirstOrderInterpretation.kernel_apply]
      change _ = Meaning.FirstOrder.Values.lawMeasure .prob result
        (Meaning.Safe.Meaning.meaning (form.draw (context := [])) closedDrawSafe
          (Meaning.Space.Comparison.ofAtomic form.table tableAtom, ()))
      rw [Meaning.Space.Comparison.ofAtomic_toAtomic]
    rw [drawRead]
    have tableDefined : Measure.IsNormalizable (form.measure tableAtom) := sourceEq ▸ viewed
    exact (Measure.normalize_eq_of_smul_eq _ tableDefined _
        (form.draw_kernel (context := []) True.intro tableAtom ())).symm.trans
      (Measure.normalize_congr sourceEq.symm _ _)

end Law

end RePPL.Inference.Exact.Blocks.TableBlock

namespace RePPL.Inference.Enumerate.Rows

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Exact.Presentation Exact.Encoded.Retained Exact.Plan Exact.Requests Exact.Encoded Probability.Measure
open Exact.Blocks.TableBlock (TableCertificate)

variable {α : Type} {parameters : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {ty : Ty} {grade : Grade} {block : Code context grade ty}
  {code : Val context (Exact.Enumerate.Walk.Accum Exact.Enumerate.ListOps.listCarrier ty)}
  {encoding : Encoding parameters environment}

/-- An emission over row lists certifies the program's block, in the list form,
at every parameter encoding and every first-order reading of the result. Its
table is the emission's rows at weight one and no rows so far.

`emits` supplies pure code and a proof that its generated rows represent
the source measure with multiplicity. `result` supplies a first-order
measurable carrier, and `total` ensures that the result type is admitted by
the pure table operations. The constructed `TableCertificate` contains code
to produce the rows, a safe source interpretation, and their measure equality
at every environment selected by `encoding`. Its list form supports exact
integration, and evaluating the table remains a runtime operation. -/
@[trust_claim] noncomputable def _root_.RePPL.Inference.Exact.Enumerate.Walk.Emits.certificate
    (result : FirstOrder ty) (total : ty.total = true)
    (emits : Exact.Enumerate.Walk.Emits Exact.Enumerate.ListOps.listCarrier block code) :
    TableCertificate environment result block encoding
      (Exact.Enumerate.Discrete.listIntegrals result total) where
  table :=
    ⟨Exact.Enumerate.Walk.startCode Exact.Enumerate.ListOps.listCarrier code,
      Exact.Enumerate.Walk.startCode_pure Exact.Enumerate.ListOps.listCarrier total emits.pure,
      Meaning.Measurable.Evidence.valueMeasurable _ _ _
        (Exact.Enumerate.Walk.startCode_pure Exact.Enumerate.ListOps.listCarrier total emits.pure)⟩
  sourceMeaning := ⟨(emits.sound environment result).elim fun meaning _ => meaning.safe⟩
  tableLaw parameter := by
    obtain ⟨_, law⟩ := emits.sound environment result
    exact (Exact.Enumerate.Walk.measure_start Exact.Enumerate.ListOps.listCarrier total emits.pure _
        (law _)).symm.trans
      (congrArg (Exact.RuntimeTable.measure result.space) (Exact.Enumerate.ListOps.listRead_eq _))

/-- Lift a proved row-list emission over a first-order context to an
every-environment table certificate. -/
@[trust_claim] noncomputable def _root_.RePPL.Inference.Exact.Enumerate.Walk.Emits.certificateAt
    {context : Ctx} {ty : Ty} {grade : Grade} {block : Code context grade ty}
    {code : Val context (Exact.Enumerate.Walk.Accum Exact.Enumerate.ListOps.listCarrier ty)}
    (result : FirstOrder ty) (total : ty.total = true)
    (emits : Exact.Enumerate.Walk.Emits Exact.Enumerate.ListOps.listCarrier block code)
    (inputs : FirstOrderContext context := by first_order_context) :
    Exact.Blocks.TableBlock.TableCertificateAt result block
      (Exact.Enumerate.Discrete.listIntegrals result total) :=
  Exact.Blocks.TableBlock.TableCertificateAt.ofTableCertificate
    (emits.certificate (environment := inputs) (encoding := Encoding.closed inputs) result total)

end RePPL.Inference.Enumerate.Rows

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
