module

public import RePPL.Execution.Error.ValueRelations
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Error.LocalRefinement

open RePPL.Ch RePPL.Ch.Carrier.Domain
open RePPL.Choir.Binary64
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind

theorem _root_.RePPL.Execution.Error.FloatInstructionLaws.StrictF64Law.error
    {operation : FloatInstructionLaws.F64Binary} {left right output : UInt64}
    (law : FloatInstructionLaws.StrictF64Law operation left right output) {a b : Rat}
    (leftDecoded : Word.meaning left = .finite a) (rightDecoded : Word.meaning right = .finite b)
    {lower upper : Rat} (lowerFinite : Polar.FiniteValue lower)
    (upperFinite : Polar.FiniteValue upper) (lowerBound : lower ≤ operation.exact a b)
    (upperBound : operation.exact a b ≤ upper) :
    ValueRelations.ScalarError (upper - lower) (.scalar output)
      (selection.ofRat (operation.exact a b)) := by
  obtain ⟨first, second, leftRead, rightRead, rounding, _⟩ := law
  have firstSame := Polar.Value.finite.inj (leftRead.symm.trans leftDecoded)
  have secondSame := Polar.Value.finite.inj (rightRead.symm.trans rightDecoded)
  subst first
  subst second
  exact rounding.error lowerFinite upperFinite ((ofRat_le_iff _ _).mpr lowerBound)
    ((ofRat_le_iff _ _).mpr upperBound)

theorem _root_.RePPL.Execution.Error.ValueRelations.ScalarError.at_decoded {radius : Rat}
    {bits : UInt64} {ideal : DomainReal} {decoded : Rat}
    (related : ValueRelations.ScalarError radius (.scalar bits) ideal)
    (read : Word.meaning bits = .finite decoded) :
    ValueRelations.RealClose radius (selection.ofRat decoded) ideal := by
  obtain ⟨found, encoded, close⟩ := related
  have same := Polar.Value.finite.inj (encoded.symm.trans read)
  subst found
  exact close

@[trust_claim] theorem _root_.RePPL.Execution.Error.ValueRelations.ScalarError.add
    {aBits bBits output : UInt64} {a b first second rounding : Rat} {x y : DomainReal}
    (leftDecoded : Word.meaning aBits = .finite a) (rightDecoded : Word.meaning bBits = .finite b)
    (left : ValueRelations.ScalarError first (.scalar aBits) x)
    (right : ValueRelations.ScalarError second (.scalar bBits) y)
    (rounded : ValueRelations.ScalarError rounding (.scalar output) (selection.ofRat (a + b))) :
    ValueRelations.ScalarError (rounding + (first + second)) (.scalar output)
      (Dedekind.add x y) := by
  obtain ⟨value, decoded, roundClose⟩ := rounded
  have inputClose := (left.at_decoded leftDecoded).add (right.at_decoded rightDecoded)
  rw [ofRat_add] at roundClose
  exact ⟨value, decoded, roundClose.trans inputClose⟩

theorem _root_.RePPL.Execution.Error.ValueRelations.ScalarError.sub {aBits bBits output : UInt64}
    {a b first second rounding : Rat} {x y : DomainReal}
    (leftDecoded : Word.meaning aBits = .finite a) (rightDecoded : Word.meaning bBits = .finite b)
    (left : ValueRelations.ScalarError first (.scalar aBits) x)
    (right : ValueRelations.ScalarError second (.scalar bBits) y)
    (rounded : ValueRelations.ScalarError rounding (.scalar output) (selection.ofRat (a - b))) :
    ValueRelations.ScalarError (rounding + (first + second)) (.scalar output)
      (Dedekind.sub x y) := by
  obtain ⟨value, decoded, roundClose⟩ := rounded
  have inputClose := (left.at_decoded leftDecoded).sub (right.at_decoded rightDecoded)
  rw [ofRat_sub] at roundClose
  exact ⟨value, decoded, roundClose.trans inputClose⟩

@[trust_claim] theorem _root_.RePPL.Execution.Error.ValueRelations.ScalarError.mul
    {aBits bBits output : UInt64} {a b first second rounding aBound bBound : Rat} {x y : DomainReal}
    (leftDecoded : Word.meaning aBits = .finite a) (rightDecoded : Word.meaning bBits = .finite b)
    (left : ValueRelations.ScalarError first (.scalar aBits) x)
    (right : ValueRelations.ScalarError second (.scalar bBits) y) (aNonnegative : 0 ≤ aBound)
    (bNonnegative : 0 ≤ bBound)
    (xBound : le (Probability.Analysis.Real.abs x) (selection.ofRat aBound))
    (yBound : le (Probability.Analysis.Real.abs y) (selection.ofRat bBound))
    (rounded : ValueRelations.ScalarError rounding (.scalar output) (selection.ofRat (a * b))) :
    ValueRelations.ScalarError (rounding + (first * (second + bBound) + aBound * second))
      (.scalar output) (Dedekind.mul x y) := by
  obtain ⟨value, decoded, roundClose⟩ := rounded
  have inputClose := (left.at_decoded leftDecoded).mul (right.at_decoded rightDecoded) aNonnegative
    bNonnegative xBound yBound
  rw [ofRat_mul] at roundClose
  exact ⟨value, decoded, roundClose.trans inputClose⟩

@[trust_claim] theorem affine_exact (profile : Identity.ProfileKey)
    {input scale bias product output : UInt64} {x s b : Rat}
    (inputDecoded : Word.meaning input = .finite x) (scaleDecoded : Word.meaning scale = .finite s)
    (biasDecoded : Word.meaning bias = .finite b)
    (multiply : FloatInstructionLaws.StrictF64Law .mul input scale product)
    (addition : FloatInstructionLaws.StrictF64Law .add product bias output)
    (productFinite : Polar.FiniteValue (x * s)) (outputFinite : Polar.FiniteValue (x * s + b)) :
    ValueRelations.ValueRel profile (ty := .real .all) .exact (.scalar output)
      ⟨selection.ofRat (x * s + b), trivial⟩ := by
  have productDecoded := multiply.exact inputDecoded scaleDecoded productFinite
  have outputDecoded := addition.exact productDecoded biasDecoded outputFinite
  exact ValueRelations.ExactValueRel.real outputDecoded rfl rfl

theorem _root_.RePPL.Execution.Error.ValueRelations.ScalarError.valueRelation
    (profile : Identity.ProfileKey) {bits : UInt64} {radius : Rat} {ideal : DomainReal}
    (related : ValueRelations.ScalarError radius (.scalar bits) ideal) :
    ValueRelations.ValueRel profile (ty := .real .all) (.bounded (.real .all radius)) (.scalar bits)
      ⟨ideal, trivial⟩ := by
  obtain ⟨decoded, represented, close⟩ := related
  exact ValueRelations.BoundedValueRel.real represented rfl close

theorem _root_.RePPL.Execution.Error.FloatInstructionLaws.F64CompareLaw.exact_less
    {left right : UInt64} {output : Bool} {a b : Rat}
    (law : FloatInstructionLaws.F64CompareLaw .less left right output)
    (leftDecoded : Word.meaning left = .finite a) (rightDecoded : Word.meaning right = .finite b) :
    output = true ↔ lt (selection.ofRat a) (selection.ofRat b) := by
  rw [law.correct leftDecoded rightDecoded]
  exact (ofRat_lt_iff _ _).symm

@[trust_claim] theorem _root_.RePPL.Execution.Error.FloatInstructionLaws.F64CompareLaw.margin_less
    {left right : UInt64} {output : Bool} {a b first second : Rat} {x y : DomainReal}
    (law : FloatInstructionLaws.F64CompareLaw .less left right output)
    (leftDecoded : Word.meaning left = .finite a) (rightDecoded : Word.meaning right = .finite b)
    (leftRelated : ValueRelations.ScalarError first (.scalar left) x)
    (rightRelated : ValueRelations.ScalarError second (.scalar right) y)
    (margin : lt (Dedekind.add x (selection.ofRat first))
      (Dedekind.sub y (selection.ofRat second))) : output = true := by
  apply (law.exact_less leftDecoded rightDecoded).mpr
  exact (leftRelated.at_decoded leftDecoded).separated_less (rightRelated.at_decoded rightDecoded)
    margin

theorem _root_.RePPL.Execution.Error.FloatInstructionLaws.F64CompareLaw.margin_not_less
    {left right : UInt64} {output : Bool} {a b first second : Rat} {x y : DomainReal}
    (law : FloatInstructionLaws.F64CompareLaw .less left right output)
    (leftDecoded : Word.meaning left = .finite a) (rightDecoded : Word.meaning right = .finite b)
    (leftRelated : ValueRelations.ScalarError first (.scalar left) x)
    (rightRelated : ValueRelations.ScalarError second (.scalar right) y)
    (margin : le (Dedekind.add y (selection.ofRat second))
      (Dedekind.sub x (selection.ofRat first))) : output = false := by
  have impossible := (leftRelated.at_decoded leftDecoded).separated_not_less
    (rightRelated.at_decoded rightDecoded) margin
  cases output with
  | false => rfl
  | true => exact False.elim (impossible ((law.exact_less leftDecoded rightDecoded).mp rfl))

theorem _root_.RePPL.Execution.Error.ValueRelations.ScalarRatioError.at_decoded {lo hi : Rat}
    {bits : UInt64} {ideal : DomainReal} {decoded : Rat}
    (related : ValueRelations.ScalarRatioError lo hi (.scalar bits) ideal)
    (read : Word.meaning bits = .finite decoded) :
    ValueRelations.RatioClose lo hi (selection.ofRat decoded) ideal :=
  related.decoded read

theorem _root_.RePPL.Execution.Error.ValueRelations.ScalarLogError.at_decoded {radius : Rat}
    {bits : UInt64} {ideal : DomainReal} {decoded : Rat}
    (related : ValueRelations.ScalarLogError radius (.scalar bits) ideal)
    (read : Word.meaning bits = .finite decoded) :
    ValueRelations.LogClose radius (selection.ofRat decoded) ideal :=
  related.decoded read

@[trust_claim] theorem _root_.RePPL.Execution.Error.ValueRelations.ScalarRatioError.valueRelation_nonneg
    (profile : Identity.ProfileKey) {actual : ProfileSemantics.RealWords} {lo hi : Rat}
    {ideal : (Syntax.Type.Ty.real .nonneg).denote Carrier.Base.base}
    (related : ValueRelations.ScalarRatioError lo hi actual ideal.val) :
    ValueRelations.ValueRel profile (ty := .real .nonneg)
      (.bounded (.ratio .nonneg lo hi)) actual ideal := by
  obtain ⟨decoded, represented, close⟩ := related
  have decodedNonneg : (0 : Rat) ≤ decoded := by
    have h := close.actual_nonneg
    rw [← ofRat_zero] at h
    exact (ofRat_le_iff _ _).mp h
  exact ValueRelations.BoundedValueRel.ratio represented
    (by simp only [Syntax.Type.Domain.HoldsRat, decide_eq_true_eq]; exact decodedNonneg) close

@[trust_claim] theorem _root_.RePPL.Execution.Error.ValueRelations.ScalarRatioError.valueRelation_positive
    (profile : Identity.ProfileKey) {actual : ProfileSemantics.RealWords} {lo hi : Rat}
    {ideal : (Syntax.Type.Ty.real .positive).denote Carrier.Base.base}
    (related : ValueRelations.ScalarRatioError lo hi actual ideal.val) :
    ValueRelations.ValueRel profile (ty := .real .positive)
      (.bounded (.ratio .positive lo hi)) actual ideal := by
  obtain ⟨decoded, represented, close⟩ := related
  have decodedPos : (0 : Rat) < decoded := by
    have h := close.pos_iff.mpr ideal.property
    rw [← ofRat_zero] at h
    exact (ofRat_lt_iff _ _).mp h
  exact ValueRelations.BoundedValueRel.ratio represented
    (by simp only [Syntax.Type.Domain.HoldsRat, decide_eq_true_eq]; exact decodedPos) close

@[trust_claim] theorem _root_.RePPL.Execution.Error.ValueRelations.ScalarLogError.valueRelation_nonneg
    (profile : Identity.ProfileKey) {actual : ProfileSemantics.RealWords} {radius : Rat}
    {ideal : (Syntax.Type.Ty.real .nonneg).denote Carrier.Base.base}
    (related : ValueRelations.ScalarLogError radius actual ideal.val) :
    ValueRelations.ValueRel profile (ty := .real .nonneg)
      (.bounded (.log .nonneg radius)) actual ideal := by
  obtain ⟨decoded, represented, close⟩ := related
  have decodedNonneg : (0 : Rat) ≤ decoded := by
    have h := close.actual_nonneg
    rw [← ofRat_zero] at h
    exact (ofRat_le_iff _ _).mp h
  exact ValueRelations.BoundedValueRel.log represented
    (by simp only [Syntax.Type.Domain.HoldsRat, decide_eq_true_eq]; exact decodedNonneg) close

@[trust_claim] theorem _root_.RePPL.Execution.Error.ValueRelations.ScalarLogError.valueRelation_positive
    (profile : Identity.ProfileKey) {actual : ProfileSemantics.RealWords} {radius : Rat}
    {ideal : (Syntax.Type.Ty.real .positive).denote Carrier.Base.base}
    (related : ValueRelations.ScalarLogError radius actual ideal.val) :
    ValueRelations.ValueRel profile (ty := .real .positive)
      (.bounded (.log .positive radius)) actual ideal := by
  obtain ⟨decoded, represented, close⟩ := related
  have decodedPos : (0 : Rat) < decoded := by
    have h := close.pos_iff.mpr ideal.property
    rw [← ofRat_zero] at h
    exact (ofRat_lt_iff _ _).mp h
  exact ValueRelations.BoundedValueRel.log represented
    (by simp only [Syntax.Type.Domain.HoldsRat, decide_eq_true_eq]; exact decodedPos) close

@[trust_claim] theorem _root_.RePPL.Execution.Error.FloatInstructionLaws.OpUnaryRoundLaw.scalarError
    {ops : FloatInstructionLaws.OpULPSpec} {op : FloatInstructionLaws.FloatUnaryOp}
    {output : ProfileSemantics.RealWords} {decoded bound : Rat} {exactResult : DomainReal}
    (read : output.meaning = .finite decoded)
    (law : FloatInstructionLaws.OpUnaryRoundLaw ops op exactResult decoded)
    (noOverflow : lt (Probability.Analysis.Real.abs exactResult)
      (selection.ofRat ops.format.overflowThreshold))
    (boundNonneg : 0 ≤ bound)
    (exactBound : le (Probability.Analysis.Real.abs exactResult) (selection.ofRat bound)) :
    ValueRelations.ScalarError
      ((ops.unary op).relError ops.format * bound + (ops.unary op).absError ops.format)
      output exactResult :=
  ⟨decoded, read, law.toRealClose noOverflow boundNonneg exactBound⟩

@[trust_claim] theorem _root_.RePPL.Execution.Error.FloatInstructionLaws.OpBinaryRoundLaw.scalarError
    {ops : FloatInstructionLaws.OpULPSpec} {op : FloatInstructionLaws.FloatBinaryOp}
    {output : ProfileSemantics.RealWords} {decoded bound : Rat} {exactResult : DomainReal}
    (read : output.meaning = .finite decoded)
    (law : FloatInstructionLaws.OpBinaryRoundLaw ops op exactResult decoded)
    (noOverflow : lt (Probability.Analysis.Real.abs exactResult)
      (selection.ofRat ops.format.overflowThreshold))
    (boundNonneg : 0 ≤ bound)
    (exactBound : le (Probability.Analysis.Real.abs exactResult) (selection.ofRat bound)) :
    ValueRelations.ScalarError
      ((ops.binary op).relError ops.format * bound + (ops.binary op).absError ops.format)
      output exactResult :=
  ⟨decoded, read, law.toRealClose noOverflow boundNonneg exactBound⟩

end RePPL.Execution.Error.LocalRefinement
