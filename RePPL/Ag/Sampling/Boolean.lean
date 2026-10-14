import RePPL.Ag.Sampling.Categorical
import RePPL.Ag.Normalization.Laws
import RePPL.Ag.Elimination
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! Symbolic Boolean sampling from a source's term table.
The construction uses one Uniform threshold and the proved normalization law,
so parameters need not be concrete values during elaboration. It is selected
explicitly, since its Uniform coupling differs from the categorical decoder.
-/

set_option autoImplicit false

namespace RePPL.Ag

open Ch Ch.Semantics Problib.Measure Problib.Probability

/-- A positive Boolean table of rational literal weights has a
proof-independent one-threshold sampler. The rationals are the program's
literals, read from the term table. The evaluator tables the threshold code as
the threshold's Bernoulli law, and the normalization law makes that law the
source's normalized kernel. -/
@[trust_claim] def finiteBoolSampler {grade : Grade} (source : Code [] grade (ty% 𝔹))
    (table : FiniteTable source) {measure : FiniteMeasure Bool}
    (rational : table.val.rational? = some measure) (nonzero : measure.total ≠ 0)
    (resultType : FirstOrder (ty% 𝔹) := by first_order)
    (buildable : Semantics.Buildable source := by rfl) :
    SamplerAnswer source resultType := by
  let rows : Table Bool := Table.ofRows measure.weights
  have rowsMeasure : rows.toMeasure = measure := Table.toMeasure_ofRows _
  have positive : Table.PositiveMass rows := by
    apply Rat.lt_of_le_of_ne (Table.boolMass rows).nonnegative
    intro equality
    have total := (Table.boolMass_correct rows).trans (Table.mass_toMeasure rows)
    rw [rowsMeasure] at total
    exact nonzero (total.symm.trans (NNRat.ext equality.symm))
  have out : Finite.RationalOut source () measure := by
    unfold Finite.RationalOut
    rw [← Finite.Table.rational?_spec rational]
    exact table.property
  have normalized : Finite.RationalOut (normalizeCode source) ()
      (FinitePMF.normalize measure nonzero).measure := by
    cases grade with
    | prob => exact Finite.RationalOut.normalize (Finite.RationalOut.lift out) nonzero
    | sfin => exact Finite.RationalOut.normalize out nonzero
  have interpreted : Nonempty (Interpretation FirstOrderContext.nil resultType
      (normalizeCode source)) := by
    let interpretation := Interpretation.ofBuildable FirstOrderContext.nil resultType source
      buildable
    cases grade with
    | prob =>
        exact ⟨interpretation.lift.normalize fun _ =>
          Finite.rationalNormalizable interpretation.lift (Finite.RationalOut.lift out) nonzero⟩
    | sfin =>
        exact ⟨interpretation.normalize fun _ =>
          Finite.rationalNormalizable interpretation out nonzero⟩
  refine {
    exhibit := ⟨Table.flipCode rows, Table.flipCode_runnable rows⟩
    ledger := .nil
    holds := interpreted.elim fun interpretation =>
      Continuous.law_holds_of interpretation ⟨
        Finite.Table.ofFinite (Finite.thresholdMeasure (Table.boolThreshold rows)), ?_, rfl⟩ }
  show ⟦interpretation⟧ () = _
  refine (Finite.rationalSound interpretation normalized).trans ?_
  rw [Finite.embedTable_ofFinite]
  unfold Finite.embedMeasure
  have law : ∀ (target : FiniteMeasure Bool) (same : rows.toMeasure = target)
      (nonzero : target.total ≠ 0), (FinitePMF.normalize target nonzero).measure ≈ₘ
        (Table.bernoulli (Table.boolThreshold rows)).toMeasure := by
    intro target same _
    subst same
    exact Table.normalize_bernoulli rows positive
  exact FiniteMeasure.toMeasure_eq_of_equivalent resultType.space
    ((law measure rowsMeasure nonzero).map _)

end RePPL.Ag
