module

public import RePPL.Execution.UniformUse
public import RePPL.Execution.Error.DrawThresholds
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Error.UniformInputRelations

open RePPL.Ch RePPL.Ch.Carrier.Domain RePPL.Choir.Binary64
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind

def UniformInputRel (profile : Identity.ProfileKey) {owner : Identity.ArtifactInstance}
    {key : Identity.RunKey owner} {trace : RawTrace.Trace key} (use : UniformUse trace)
    (ideal : DomainReal) (error : Rat) : Prop :=
  key.observedProfile = some profile ∧
    use.WellFormed ∧
    ∃ primitive bits,
      use.primitive? = some primitive ∧
        use.returnedBits? = some bits ∧
        FloatInstructionLaws.UniformDecodeLaw primitive bits ∧
        ValueRelations.ScalarError error (.scalar bits) ideal ∧
        le zero ideal ∧
        lt ideal one

@[trust_claim] theorem UniformInputRel.value_error {profile : Identity.ProfileKey}
    {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner} {trace : RawTrace.Trace key}
    {use : UniformUse trace} {ideal : DomainReal} {error : Rat}
    (related : UniformInputRel profile use ideal error) :
    ∃ bits,
      use.returnedBits? = some bits ∧ ValueRelations.ScalarError error (.scalar bits) ideal := by
  obtain ⟨_, _, primitive, bits, _read, returned, _numeric, bounded, _⟩ := related
  exact ⟨bits, returned, bounded⟩

theorem UniformInputRel.at_return {profile : Identity.ProfileKey}
    {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner} {trace : RawTrace.Trace key}
    {use : UniformUse trace} {ideal : DomainReal} {error : Rat} {bits : UInt64}
    (related : UniformInputRel profile use ideal error) (returned : use.returnedBits? = some bits) :
    ValueRelations.ScalarError error (.scalar bits) ideal := by
  obtain ⟨found, observed, bounded⟩ := related.value_error
  have same := Option.some.inj (observed.symm.trans returned)
  subst found
  exact bounded

@[trust_claim] theorem UniformInputRel.of_local_laws (profile : Identity.ProfileKey)
    {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner} {trace : RawTrace.Trace key}
    (use : UniformUse trace) (observed : key.observedProfile = some profile)
    (formed : use.WellFormed) (primitive : Primitive.PrimitiveEvent key)
    {converted scale bits : UInt64} (read : use.primitive? = some primitive)
    (returned : use.returnedBits? = some bits)
    (conversion : FloatInstructionLaws.LiteralDecodeLaw (Word.uniformCount primitive.word : Rat)
      converted)
    (scaleLiteral : FloatInstructionLaws.LiteralDecodeLaw (Polar.power (-53)) scale)
    (multiply : FloatInstructionLaws.StrictF64Law .mul converted scale bits) :
    UniformInputRel profile use
      (selection.ofRat ((Word.uniformCount primitive.word : Rat) / 2 ^ 53)) 0 := by
  have numeric :=
    FloatInstructionLaws.uniform_of_local_laws primitive conversion scaleLiteral multiply
  refine ⟨observed, formed, primitive, bits, read, returned, numeric,
    ValueRelations.ScalarError.exact numeric, ?_, ?_⟩
  · rw [← ofRat_zero]
    apply (ofRat_le_iff _ _).mpr
    apply (Probability.Analysis.Enclosure.le_div_iff_mul_le
      (Rat.pow_pos (by decide : (0 : Rat) < 2))).mpr
    simp only [Rat.zero_mul]
    exact Rat.natCast_nonneg
  · rw [← ofRat_one]
    apply (ofRat_lt_iff _ _).mpr
    apply (Rat.div_lt_iff (Rat.pow_pos (by decide : (0 : Rat) < 2))).mpr
    rw [Rat.one_mul]
    exact_mod_cast Word.uniformCount_lt primitive.word

@[trust_claim] theorem uniform_threshold_true {profile : Identity.ProfileKey}
    {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner} {trace : RawTrace.Trace key}
    {use : UniformUse trace} {idealUniform idealTotal idealPrefix : DomainReal}
    {uniformError totalError prefixError rounding totalBound : Rat} {bits : UInt64}
    {total threshold prefixValue : ProfileSemantics.RealWords} {u z : Rat} {choice : Bool}
    (inputs : UniformInputRel profile use idealUniform uniformError)
    (returned : use.returnedBits? = some bits)
    (totalRelated : ValueRelations.ScalarError totalError total idealTotal)
    (prefixRelated : ValueRelations.ScalarError prefixError prefixValue idealPrefix)
    (totalRead : total.meaning = .finite z) (uniformRead : Word.meaning bits = .finite u)
    (totalNonnegative : 0 ≤ totalBound)
    (totalMagnitude : le (Probability.Analysis.Real.abs idealTotal) (selection.ofRat totalBound))
    (uniformMagnitude : le (Probability.Analysis.Real.abs idealUniform) one)
    (multiply : ValueRelations.ScalarError rounding threshold (selection.ofRat (z * u)))
    (comparison : DrawThresholds.ProfileLessLaw threshold prefixValue choice)
    (margin : lt
      (add (mul idealTotal idealUniform)
        (selection.ofRat
          (rounding + (totalError * (uniformError + 1) + totalBound * uniformError))))
      (sub idealPrefix (selection.ofRat prefixError))) : choice = true := by
  have product := ValueRelations.ScalarError.combine_mul (left := total) (right := .scalar bits)
    (output := threshold) totalRead uniformRead totalRelated (inputs.at_return returned)
    totalNonnegative (by decide : (0 : Rat) ≤ 1) totalMagnitude
    (by simpa only [ofRat_one] using uniformMagnitude) multiply
  exact comparison.margin_true product prefixRelated margin

end RePPL.Execution.Error.UniformInputRelations
