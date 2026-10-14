import RePPL.Ag.Sampling.Boolean
import RePPL.Ch.Choice
import RePPL.Ag.Continuous.Church
import Problib.Inference.FiniteBlock
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ag

open Problib.Probability

/-- Drop the rows of weight zero. -/
def Table.positive {α : Type} : Table α → Table α
  | .nil => .nil
  | .cons value weight rest =>
      if weight = 0 then Table.positive rest else .cons value weight (Table.positive rest)

/-- Removing zero-weight rows preserves every nonnegative rational integral. -/
@[trust_claim] theorem Table.positive_equivalent {α : Type} (table : Table α) :
    (Table.positive table).toMeasure ≈ₘ table.toMeasure := by
  intro integrand
  rw [← Table.integral_toMeasure, ← Table.integral_toMeasure]
  induction table with
  | nil => rfl
  | cons value weight rest induction =>
      by_cases zero : weight = 0
      · simp only [Table.positive, zero, ite_true, Table.integral, NNRat.zero_mul,
          NNRat.zero_add, induction]
      · simp only [Table.positive, zero, ite_false, Table.integral, induction]

end RePPL.Ag

namespace RePPL.Ag.Weighted

open Ch Ch.Semantics Problib.Measure Problib.Probability Problib.Real
open Problib.Inference

/-- A decoder realizes normalized represented rows at every nonzero mass.
Its finite evaluation is checked independently of the original source. -/
structure RowSampler {ty : Ty} (table : Table (ty.denote Finite.base)) where
  code : ⊢ Prob ty
  runnable : Runnable code
  measure : FiniteMeasure (ty.denote Finite.base)
  evaluation : Finite.RationalOut code () measure
  normalized : ∀ nonzero : table.toMeasure.total ≠ 0,
    measure ≈ₘ (FinitePMF.normalize table.toMeasure nonzero).measure

/-- Compile represented rows to one Uniform decoder. At zero mass the explicit
fallback is drawn with probability one, and the weighted delivery gives it zero
weight. No evaluation of the original source occurs here. -/
def compileRows {ty : Ty} (data : Data ty) (table : Table (ty.denote Finite.base))
    (fallback : ty.denote Finite.base) : Except String (RowSampler table) := do
  let target := if nonzero : table.toMeasure.total ≠ 0 then
      (FinitePMF.normalize table.toMeasure nonzero).measure
    else FiniteMeasure.dirac fallback
  let rows := Table.positive (Table.ofRows target.weights)
  have equivalent : rows.toMeasure ≈ₘ target := by
    have law := Table.positive_equivalent (Table.ofRows target.weights)
    rwa [Table.toMeasure_ofRows] at law
  let decoder ← Decoder.ofRows (context := []) data rows.toMeasure.weights
  if runnable : Runnable decoder.code then
    letI := data.finiteDecEq
    match equation : (Finite.rationalTable? decoder.code () : Option _) with
    | none => throw "finite block decoder has no finite evaluation"
    | some actual =>
      if equal : actual.weights = rows.toMeasure.weights then
        return {
          code := decoder.code
          runnable
          measure := rows.toMeasure
          evaluation := Finite.RationalOut.of_rationalTable?
            (equation.trans (congrArg some (congrArg FiniteMeasure.mk equal)))
          normalized := fun nonzero => by
            simpa only [target, dite_eq_left nonzero] using equivalent
        }
      else throw "finite block decoder does not realize its represented rows"
  else throw "finite block decoder is not runnable"

/-- Pair any finite decoder's draw with its original table mass. -/
def RowSampler.weightedCode {ty : Ty} {table : Table (ty.denote Finite.base)}
    (sampler : RowSampler table) : ⊢ Prob (ty × ℝ≥0) :=
  Code.bind sampler.code (Code.ret (Val.pair (Val.var .head) (Val.nnrat table.mass)))

private theorem rowPairMeasurable {ty : Ty} (result : FirstOrder ty) (mass : NNRat) :
    ValueMeasurable (FirstOrderContext.cons result FirstOrderContext.nil)
      (.product result .nnreal) (Val.pair (Val.var .head) (Val.nnrat mass))
        (Bool.and_eq_true_iff.mpr ⟨result.total, rfl⟩) :=
  ValueMeasurable.pair (ValueMeasurable.var _ .head) (ValueMeasurable.nnrat _ mass)

/-- The decoder interpretation is a local child, not a proper weighting premise.
-/
noncomputable def RowSampler.interpretation {ty : Ty}
    {table : Table (ty.denote Finite.base)} (sampler : RowSampler table)
    (result : FirstOrder ty)
    (decoder : Interpretation FirstOrderContext.nil result sampler.code) :
    Interpretation FirstOrderContext.nil (.product result .nnreal) sampler.weightedCode :=
  decoder.bind (Interpretation.ret _ (rowPairMeasurable result table.mass))

/-- The weighted decoder is runnable whenever the finite result is first order. -/
theorem RowSampler.weightedRunnable {ty : Ty} {table : Table (ty.denote Finite.base)}
    (sampler : RowSampler table) (result : FirstOrder ty) : Runnable sampler.weightedCode :=
  Runnable.bind _ _ sampler.runnable (Runnable.ret _ (Bool.and_eq_true_iff.mpr ⟨result.total, rfl⟩))

/-- Any certified represented table produces a properly weighted program.
This result includes products and preserves their latent values. -/
@[trust_claim] theorem RowSampler.properlyWeighted {ty : Ty} {table : Table (ty.denote Finite.base)}
    (sampler : RowSampler table) (result : FirstOrder ty)
    (decoder : Interpretation FirstOrderContext.nil result sampler.code)
    {target : Measure result.space} (law : target = Finite.embedMeasure result table.toMeasure) :
    Problib.Inference.ProperlyWeighted target
      ((sampler.interpretation result decoder).meaning.kernel ()) := by
  have total : target Set.univ = ENNReal.finite (base.nnrealLiteral table.mass) := by
    rw [law, Finite.embedMeasure, FiniteMeasure.toMeasure_univ,
      FiniteMeasure.total_map]
    exact congrArg NNRat.toENNReal (Table.mass_toMeasure table).symm
  have conditional : ∀ nonzero : base.nnrealLiteral table.mass ≠ NNReal.zero,
      decoder.meaning.kernel () =
        Measure.normalize target (Measure.IsNormalizable.of_finite_mass total nonzero) := by
    intro nonzero
    have massNonzero : table.toMeasure.total ≠ 0 := by
      intro zero
      apply nonzero
      apply ENNReal.finite_injective
      change table.mass.toENNReal = ENNReal.zero
      rw [Table.mass_toMeasure, zero, NNRat.toENNReal_zero]
    have measures := FiniteMeasure.toMeasure_eq_of_equivalent result.space
      ((sampler.normalized massNonzero).map (Finite.embed result))
    change Finite.embedMeasure result sampler.measure =
      Finite.embedMeasure result (FinitePMF.normalize table.toMeasure massNonzero).measure at measures
    have samplerLaw : decoder.meaning.kernel () = Finite.embedMeasure result sampler.measure :=
      Finite.rationalSound decoder sampler.evaluation
    rw [samplerLaw, measures]
    exact (Finite.embedMeasure_normalize _ _ massNonzero).trans
      (Measure.normalize_congr law.symm _ _)
  have properlyWeighted := normalized_properlyWeighted (decoder.probability ())
    (base.nnrealLiteral table.mass) total conditional
  rw [RowSampler.interpretation, Interpretation.bind_ret_apply]
  · exact properlyWeighted
  · exact rowPairMeasurable result table.mass

/-- The established Boolean threshold compiler is a represented-row decoder.
Its normalization law feeds the same proper weighting theorem as product
decoders. -/
def boolSampler (table : Table Bool) : RowSampler (ty := .bool) table where
  code := Table.flipCode table
  runnable := Table.flipCode_runnable table
  measure := (Table.bernoulli (Table.boolThreshold table)).toMeasure
  evaluation := Finite.RationalOut.uniform_threshold (context := []) (Table.boolThreshold table) ()
  normalized nonzero := by
    have positive : Table.PositiveMass table := by
      apply Rat.lt_of_le_of_ne (Table.boolMass table).nonnegative
      intro equality
      exact nonzero ((Table.mass_toMeasure table).symm.trans
        ((Table.boolMass_correct table).symm.trans (NNRat.ext equality.symm)))
    exact (Table.normalize_bernoulli table positive).symm

/-- The Boolean instance draws one value and returns its original block mass. -/
def code (table : Table Bool) : ⊢ Prob (𝔹 × ℝ≥0) :=
  (boolSampler table).weightedCode

theorem runnable (table : Table Bool) : Runnable (code table) :=
  (boolSampler table).weightedRunnable .bool

noncomputable def samplerInterpretation (table : Table Bool) :
    Interpretation FirstOrderContext.nil .bool (boolSampler table).code :=
  Interpretation.ofBuildable _ _ _

/-- The interpretation is constructed from the shared weighted decoder. -/
noncomputable def interpretation (table : Table Bool) :
    Interpretation FirstOrderContext.nil (.product .bool .nnreal) (code table) :=
  (boolSampler table).interpretation .bool (samplerInterpretation table)

/-- The Boolean provider uses exactly the general represented-row theorem. -/
@[trust_claim] theorem represented_properlyWeighted (table : Table Bool) {target : Measure FirstOrder.bool.space}
    (law : target = Finite.embedMeasure .bool table.toMeasure) :
    Problib.Inference.ProperlyWeighted target ((interpretation table).meaning.kernel ()) :=
  (boolSampler table).properlyWeighted .bool (samplerInterpretation table) law

/-- Proper weighting for an unnormalized target with independently chosen
delivery. The relation retains the target mass, including zero. -/
@[implicit_reducible] def weightedSamplerRequest {α β : Type} {input : Space α} {output : Space β}
    (delivery : Interface (Kernel input (Space.product output weightSpace))) :
    Request (Kernel input output) :=
  request delivery Continuous.WeightedSampleLaw

/-- The general row decoder's source-indexed answer, preserving its full finite
result type. Both interpretation children are proof-only source semantics. -/
@[trust_claim] def rowsAnswer {grade : Grade} {ty : Ty} (source : Code [] grade ty)
    (result : FirstOrder ty) (table : Table (ty.denote Finite.base))
    (sampler : RowSampler table)
    (sourceLaw : ∃ sourceInterpretation : Interpretation FirstOrderContext.nil result source,
      sourceInterpretation.meaning.kernel () = Finite.embedMeasure result table.toMeasure)
    (decoderLaw : Nonempty (Interpretation FirstOrderContext.nil result sampler.code)) :
    Answer (churchLawSubject [] grade ty)
      ((weightedSamplerRequest (Continuous.churchFamily (Space.discrete Unit) FirstOrderContext.nil
        (.product result .nnreal) .prob closedInput closedInput_measurable)).pullback
        (Continuous.familyView (Space.discrete Unit) FirstOrderContext.nil result closedInput
          closedInput_measurable)) source where
  exhibit := sampler.weightedCode
  ledger := .nil
  holds := by
    obtain ⟨sourceInterpretation, law⟩ := sourceLaw
    obtain ⟨decoder⟩ := decoderLaw
    refine Continuous.law_holds_of sourceInterpretation
      ⟨(sampler.interpretation result decoder).meaning.kernel.precomp closedInput
        closedInput_measurable, ?_, ⟨sampler.interpretation result decoder, rfl⟩⟩
    intro parameter
    exact sampler.properlyWeighted result decoder law

/-! ### Closed programs over exact tables -/

/-- Closed weighted Church delivery at a first-order result, through the
ordinary family interface. -/
@[implicit_reducible] noncomputable def closedRequest {ty : Ty} (resultType : FirstOrder ty) :
    Request (Kernel (Space.discrete Unit) resultType.space) :=
  weightedSamplerRequest (Continuous.churchFamily (Space.discrete Unit) FirstOrderContext.nil
    (.product resultType .nnreal) .prob closedInput closedInput_measurable)

/-- A draw from a closed program's exact table, and the program's mass as
Church code. Where the mass is positive, the draw cuts one Uniform draw at the
running totals of the normalized table. Where the mass is zero, every draw is
properly weighted, and the draw returns a value the table lists. -/
structure ExactSampler {grade : Grade} {ty : Ty} (source : Code [] grade ty) where
  table : Finite.Table (ty.denote Finite.base)
  out : Finite.Out source () table
  code : ⊢ Prob ty
  runnable : Runnable code
  mass : Val [ty] .nnreal
  massPure : Pure mass
  massEval : ∀ value, mass.eval base massPure (value, ()) = table.total.denote
  law : ∀ (resultType : FirstOrder ty)
    (decoder : Interpretation FirstOrderContext.nil resultType code),
    table.total.denote ≠ NNReal.zero →
      ∃ normalized, table.normalize? = some normalized ∧
        decoder.meaning.kernel () = Finite.embedTable resultType normalized

private theorem eq_zero_of_not_positive {value : Finite.NNTerm}
    (decided : value.positive? = some false) : value.denote = NNReal.zero :=
  Classical.byContradiction fun nonzero =>
    Bool.false_ne_true ((Finite.NNTerm.positive?_sound decided).mpr
      ((NNReal.zero_lt_iff_ne_zero _).mpr nonzero))

/-- The draw and the mass of a closed program's exact table. A mass the term
evaluator cannot sign, or one with no quotation, refuses in one line. -/
@[trust_claim] def exactSampler? {grade : Grade} {ty : Ty} (data : Data ty) {source : Code [] grade ty}
    (table : ExactTable source) : Except String (ExactSampler source) :=
  match massFound : (Finite.quoteNN? (context := [ty]) table.val.total.val) with
  | none => .error s!"the mass {Finite.Term.render table.val.total.val} has no quotation as Church code"
  | some mass =>
    match decided : table.val.total.positive? with
    | some true =>
        match found : table.val.normalize? with
        | none => .error "the sampler needs a total the evaluator decides positive"
        | some normalized => do
            let decoder ← cutDecoder? data normalized
            return {
              table := table.val
              out := table.property
              code := decoder.chain.code
              runnable := decoder.runnable
              mass
              massPure := (Finite.quoteNN?_denote _ massFound).1
              massEval := fun value => (Finite.quoteNN?_denote _ massFound).2 (value, ())
              law := fun resultType meaning _ => ⟨normalized, found,
                (Finite.sound meaning decoder.actual).trans
                  (decoder.embedTable_witness found resultType)⟩ }
    | some false =>
        match table.val.weights with
        | [] => .error "a program whose table has no rows has no value to draw"
        | row :: _ =>
            match data.quoteFinite? (context := []) row.1 with
            | none => .error "the program's first value has no quotation as Church code"
            | some value =>
                if runnable : Runnable (Code.ret value) then
                  return {
                    table := table.val
                    out := table.property
                    code := Code.ret value
                    runnable
                    mass
                    massPure := (Finite.quoteNN?_denote _ massFound).1
                    massEval := fun value => (Finite.quoteNN?_denote _ massFound).2 (value, ())
                    law := fun _ _ nonzero => absurd (eq_zero_of_not_positive decided) nonzero }
                else .error "the program's first value is not runnable code"
    | none => .error s!"the term evaluator cannot decide whether the mass {Finite.Term.render table.val.total.val} is positive at precision 2^-{Finite.Term.precision}"

namespace ExactSampler

variable {grade : Grade} {ty : Ty} {source : Code [] grade ty}

/-- Draw, and return the draw with the program's mass. -/
def weightedCode (sampler : ExactSampler source) : ⊢ Prob (ty × ℝ≥0) :=
  Code.bind sampler.code (Code.ret (Val.pair (Val.var .head) sampler.mass))

theorem pairPure (sampler : ExactSampler source) (resultType : FirstOrder ty) :
    Pure (Val.pair (Val.var .head) sampler.mass : Val [ty] (.product ty .nnreal)) :=
  Bool.and_eq_true_iff.mpr ⟨resultType.total, sampler.massPure⟩

private theorem massMeasurable (sampler : ExactSampler source) (resultType : FirstOrder ty) :
    ValueMeasurable (FirstOrderContext.cons resultType FirstOrderContext.nil) .nnreal
      sampler.mass sampler.massPure := by
  show MeasurableMap _ _ _
  rw [show sampler.mass.eval base sampler.massPure = fun _ => sampler.table.total.denote from
    funext fun input => sampler.massEval input.1]
  exact MeasurableMap.constant _ _ _

private theorem pairMeasurable (sampler : ExactSampler source) (resultType : FirstOrder ty) :
    ValueMeasurable (FirstOrderContext.cons resultType FirstOrderContext.nil)
      (.product resultType .nnreal) (Val.pair (Val.var .head) sampler.mass)
        (sampler.pairPure resultType) :=
  ValueMeasurable.pair (ValueMeasurable.var _ .head) (sampler.massMeasurable resultType)

/-- The weighted program's interpretation, from any interpretation of the draw. -/
noncomputable def interpretation (sampler : ExactSampler source) (resultType : FirstOrder ty)
    (decoder : Interpretation FirstOrderContext.nil resultType sampler.code) :
    Interpretation FirstOrderContext.nil (.product resultType .nnreal) sampler.weightedCode :=
  decoder.bind (Interpretation.ret _ (sampler.pairMeasurable resultType))

theorem weightedRunnable (sampler : ExactSampler source) (resultType : FirstOrder ty) :
    Runnable sampler.weightedCode :=
  Runnable.bind _ _ sampler.runnable (Runnable.ret _ (sampler.pairPure resultType))

/-- The weighted program is properly weighted for the measure the exact table
represents: its draw is the normalized table wherever the mass is positive, and
its weight is the mass. -/
@[trust_claim] theorem properlyWeighted (sampler : ExactSampler source) (resultType : FirstOrder ty)
    (decoder : Interpretation FirstOrderContext.nil resultType sampler.code)
    {target : Measure resultType.space}
    (law : target = Finite.embedTable resultType sampler.table) :
    Problib.Inference.ProperlyWeighted target
      ((sampler.interpretation resultType decoder).meaning.kernel ()) := by
  have total : target Set.univ = ENNReal.finite sampler.table.total.denote := by
    rw [law, Finite.embedTable, Finite.Table.toMeasure_univ, Finite.Table.total_map]
  have conditional : ∀ nonzero : sampler.table.total.denote ≠ NNReal.zero,
      decoder.meaning.kernel () =
        Measure.normalize target (Measure.IsNormalizable.of_finite_mass total nonzero) := by
    intro nonzero
    obtain ⟨normalized, found, kernel⟩ := sampler.law resultType decoder nonzero
    rw [kernel, Finite.embedTable_normalize? resultType found]
    subst law
    rfl
  have properlyWeighted := normalized_properlyWeighted (decoder.probability ()) _ total conditional
  rw [ExactSampler.interpretation, Interpretation.bind_ret_apply]
  refine (congrArg (Problib.Inference.ProperlyWeighted target) ?_).mpr properlyWeighted
  exact Measure.map_congr_function _ _ _
    (funext fun value => Prod.ext rfl (sampler.massEval value))

end ExactSampler

/-- A closed program's properly weighted sampler, read from its exact table.
Both interpretations are proof-only source semantics. -/
@[trust_claim] def finiteAnswer {grade : Grade} {ty : Ty} (source : Code [] grade ty)
    (sampler : ExactSampler source) (resultType : FirstOrder ty := by first_order)
    (interpreted : Nonempty (Interpretation FirstOrderContext.nil resultType source) := by
      exact ⟨RePPL.Ch.Semantics.Interpretation.ofBuildable _ _ _⟩)
    (decoderInterpreted : Nonempty (Interpretation FirstOrderContext.nil resultType
      sampler.code) := by
      exact ⟨RePPL.Ch.Semantics.Interpretation.ofBuildable _ _ _ (by decide +kernel)⟩) :
    Answer (churchLawSubject [] grade ty)
      ((closedRequest resultType).pullback
        (Continuous.familyView (Space.discrete Unit) FirstOrderContext.nil resultType closedInput
          closedInput_measurable)) source where
  exhibit := sampler.weightedCode
  ledger := .nil
  holds := by
    obtain ⟨sourceInterpretation⟩ := interpreted
    obtain ⟨decoder⟩ := decoderInterpreted
    refine Continuous.law_holds_of sourceInterpretation
      ⟨(sampler.interpretation resultType decoder).meaning.kernel.precomp closedInput
        closedInput_measurable, ?_, ⟨sampler.interpretation resultType decoder, rfl⟩⟩
    intro parameter
    exact sampler.properlyWeighted resultType decoder (Finite.sound sourceInterpretation sampler.out)

end RePPL.Ag.Weighted
