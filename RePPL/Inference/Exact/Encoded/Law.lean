module

public import RePPL.Inference.Exact.Encoded
public import RePPL.Ch.Meaning.FirstOrder.Values
public import RePPL.Ch.Carrier.SpaceDecision
meta import Trust.Claim

@[expose] public section

/-!
# An encoding's parameters at the law

A request at the law is asked at the environments a quasi-Borel map reaches.
An encoding of first-order parameters is such a map (`lawEncoding`): the
measurable encoding, read through the atomic environment. A request's class
form asks its law request there.
-/

set_option autoImplicit false

namespace RePPL.Inference.Exact.Encoded

open Probability Probability.QuasiBorel

variable {Γ : Ch.Syntax.Core.Ctx} {e : Ch.Carrier.Space.FirstOrderContext Γ} {α : Type}
  {source : Measure.Space α} {encode : α → Ch.Syntax.Core.Env Ch.Carrier.Base.base Γ}

/-- The environments an encoding of first-order parameters reaches, as a
quasi-Borel map: the measurable encoding read through the atomic environment. -/
noncomputable def lawEncoding (measurable : Measure.MeasurableMap source e.space encode) :
    Hom (Space.ofMeasurable Measure.Real.borel source) (Ch.Meaning.Space.Types.environment Γ) :=
  Hom.comp (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom e) (Hom.ofMeasurable measurable)

/-- The closed encoding's law reaches every environment, so a request asked
at it answers at any encoding into the same context: an environment is
reached at its own atomic reading. -/
@[trust_claim] theorem closed_covers {X : QuasiBorel.Space Probability.QuasiBorel.SFinite.realSource}
    (e : Ch.Carrier.Space.FirstOrderContext Γ) (encode : Hom X (Ch.Meaning.Space.Types.environment Γ)) :
    ∀ y, ∃ x, lawEncoding (Encoding.closed e).measurable x = encode y :=
  fun y => ⟨Ch.Meaning.FirstOrder.Values.toAtomicEnvironment e (encode y),
    Ch.Meaning.FirstOrder.Values.ofAtomicEnvironment_toAtomicEnvironment e (encode y)⟩

/-- A value beside a parameter, read at the measurable pair an encoded
extension takes: the parameter, then the value's atom. -/
noncomputable def atomicExtension {current : Ch.Syntax.Type.Ty}
    (carrier : Ch.Syntax.FirstOrder current) :
    Hom (Space.product (Ch.Meaning.Space.Types.space current)
        (Space.ofMeasurable Measure.Real.borel source))
      (Space.ofMeasurable Measure.Real.borel (Measure.Space.product source carrier.space)) where
  toFun := fun pair => (pair.2, Ch.Meaning.Space.Comparison.toAtomic carrier pair.1)
  map_random := fun accepted =>
    Measure.Space.pair_measurable accepted.2
      ((Ch.Meaning.Space.Comparison.toAtomic carrier).map_random accepted.1)

/-- An extended encoding at the law, read at a value's atom, is the value
beside the inner encoding's environment. -/
@[trust_claim] theorem lawEncoding_extend {current : Ch.Syntax.Type.Ty}
    (carrier : Ch.Syntax.FirstOrder current) (encoding : Encoding source e)
    (point : (Space.product (Ch.Meaning.Space.Types.space current)
      (Space.ofMeasurable Measure.Real.borel source)).Carrier) :
    lawEncoding (Encoding.extend carrier (inner := encoding)).measurable
        (atomicExtension carrier point) =
      (point.1, lawEncoding encoding.measurable point.2) :=
  congrArg (fun value => (value, lawEncoding encoding.measurable point.2))
    (Ch.Meaning.Space.Comparison.ofAtomic_toAtomic carrier point.1)

structure LawEncoding (source : Core.Law.QSpace) (context : Ch.Syntax.Core.Ctx) where
  encode : Hom source (Ch.Meaning.Space.Types.environment context)

namespace LawEncoding

noncomputable def ofEncoding (encoding : Encoding source e) :
    LawEncoding (Space.ofMeasurable Measure.Real.borel source) Γ :=
  ⟨lawEncoding encoding.measurable⟩

noncomputable def identity (context : Ch.Syntax.Core.Ctx) :
    LawEncoding (Ch.Meaning.Space.Types.environment context) context :=
  ⟨Hom.identity _⟩

noncomputable def extend {X : Core.Law.QSpace} {context : Ch.Syntax.Core.Ctx}
    (encoding : LawEncoding X context) (current : Ch.Syntax.Type.Ty) :
    LawEncoding (Space.product (Ch.Meaning.Space.Types.space current) X) (current :: context) :=
  ⟨Space.productMap (Hom.identity _) encoding.encode⟩

end LawEncoding

end RePPL.Inference.Exact.Encoded
