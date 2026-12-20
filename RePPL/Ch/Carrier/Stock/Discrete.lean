module
public import RePPL.Ch.Syntax.Countable
import RePPL.Ch.Syntax.FirstOrderDecision

public import RePPL.Ch.Carrier.Space
public import Probability.Measure.Additive.Counting
meta import Trust.Claim

@[expose] public section

/-! Stock measures depend on the value carrier, not a program's support.
The measure and its s-finiteness travel together so products and sums can
construct their references without asking the source program for evidence. -/

set_option autoImplicit false

namespace RePPL.Ch.Carrier.Stock.Discrete

open Probability.Measure
open Carrier.Base Carrier.Space Syntax Syntax.FirstOrder Syntax.FirstOrderDecision

/-- A reference measure together with the s-finiteness its consumers need. -/
structure MeasureData {α : Type} (space : Space α) where
  measure : Measure space
  finite : Measure.SFinite measure

/-- Whole-carrier counting, including carriers with finitely many values. -/
@[trust_claim] noncomputable def discrete {α : Type} (enumeration : Countable.Enumeration α) :
    MeasureData (Space.discrete α) :=
  ⟨Measure.countingOn enumeration.decode enumeration.encode enumeration.decode_encode
      enumeration.encode_decode,
    (Measure.countingOnSigmaFinite enumeration.decode enumeration.encode enumeration.decode_encode
      enumeration.encode_decode).toSFinite⟩

@[trust_claim] theorem discrete_singleton {α : Type} (enumeration : Countable.Enumeration α)
    (point : α) :
    (discrete enumeration).measure (fun value => value = point) = Probability.Real.ENNReal.one :=
  Measure.countingOn_singleton enumeration.decode enumeration.encode enumeration.decode_encode
    enumeration.encode_decode point

end RePPL.Ch.Carrier.Stock.Discrete
