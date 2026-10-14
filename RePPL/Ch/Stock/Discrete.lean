import RePPL.Ch.Semantics.Carrier
import Problib.Measure.Additive.Counting
import Trust.Claim

/-! Stock measures depend on the value carrier, not a program's support.
The measure and its s-finiteness travel together so products and sums can
construct their references without asking the source program for evidence. -/

set_option autoImplicit false

namespace RePPL.Ch.Stock

open Problib.Measure
open Semantics

/-- A reference measure together with the s-finiteness its consumers need. -/
structure MeasureData {α : Type} (space : Space α) where
  measure : Measure space
  finite : Measure.SFinite measure

/-- Whole-carrier counting, including carriers with finitely many values. -/
@[trust_claim] noncomputable def discrete {α : Type} (enumeration : Enumeration α) :
    MeasureData (Space.discrete α) :=
  ⟨Measure.countingOn enumeration.decode enumeration.encode enumeration.decode_encode
    enumeration.encode_decode,
    (Measure.countingOnSigmaFinite enumeration.decode enumeration.encode
      enumeration.decode_encode enumeration.encode_decode).toSFinite⟩

@[trust_claim] theorem discrete_singleton {α : Type} (enumeration : Enumeration α) (point : α) :
    (discrete enumeration).measure (fun value => value = point) = Problib.Real.ENNReal.one :=
  Measure.countingOn_singleton enumeration.decode enumeration.encode
    enumeration.decode_encode enumeration.encode_decode point

end RePPL.Ch.Stock
