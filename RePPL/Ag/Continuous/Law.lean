import RePPL.Ag.Law
import RePPL.Ag.Continuous
import Problib.QuasiBorel.SFinite.Mass
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ag

open Problib Problib.QuasiBorel Problib.Real

/-- Read the existing nonnegative integral request through a law's kernel. -/
@[trust_claim] noncomputable def lawIntegralRequest {X Y : QSpace}
    (delivery : Interface (X.Carrier → ENNReal)) (f : Y.Carrier → ENNReal) :
    Request (LawFamily X Y) :=
  Request.pullback SFinite.toKernel (Continuous.integralRequest delivery f)

@[trust_claim] theorem lawIntegralRequest_sat {X Y : QSpace}
    (delivery : Interface (X.Carrier → ENNReal)) (f : Y.Carrier → ENNReal)
    (μ : LawFamily X Y) (value : X.Carrier → ENNReal) :
    Sat (lawIntegralRequest delivery f) μ value ↔
      ∀ x, Measure.lintegral (μ x).val f = value x := Iff.rfl

namespace Continuous.Law

@[trust_claim] theorem integral_one {X Y : QSpace} (μ : LawFamily X Y) (x : X.Carrier) :
    Measure.lintegral (μ x).val (fun _ => ENNReal.one) = SFinite.mass Y (μ x) := by
  rw [Measure.lintegral_const, ENNReal.one_mul]
  rfl

/-- A finite scalar delivered as pure Church code. ChurchValue requires a
first-order context, so it cannot deliver scalars in environments that retain
functions or thunks. Purity supplies executable value evidence here. -/
structure Scalar (Γ : Ch.Ctx) where
  value : Ch.Val Γ .nnreal
  executable : Ch.Pure value

@[trust_claim] noncomputable def Scalar.eval {Γ : Ch.Ctx} (v : Scalar Γ) :
    Hom (Ch.HigherOrder.environment Γ) (Ch.HigherOrder.space .nnreal) :=
  Ch.HigherOrder.interpret v.value (Ch.HigherOrder.Interpretable.of_pure v.executable)

/-- A scalar realizes its witness by its finite value at every encoded input. -/
noncomputable def scalarFamily {X : QSpace} {Γ : Ch.Ctx}
    (encode : Hom X (Ch.HigherOrder.environment Γ)) : Interface (X.Carrier → ENNReal) where
  Exhibit := Scalar Γ
  realizes exhibit witness := ∀ x, ENNReal.finite (exhibit.eval (encode x)) = witness x

noncomputable abbrev IntegralAnswer {X : QSpace} {Γ : Ch.Ctx} {g : Ch.Grade} {τ : Ch.Ty}
    (encode : Hom X (Ch.HigherOrder.environment Γ)) (p : Ch.Code Γ g τ)
    (f : (Ch.HigherOrder.space τ).Carrier → ENNReal) :=
  Answer (churchLawSubject Γ g τ)
    ((lawIntegralRequest (scalarFamily encode) f).pullback (fun μ => Hom.comp μ encode)) p

variable {X : QSpace} {Γ : Ch.Ctx} {g : Ch.Grade} {τ : Ch.Ty}
  {encode : Hom X (Ch.HigherOrder.environment Γ)} {p : Ch.Code Γ g τ}
  {f : (Ch.HigherOrder.space τ).Carrier → ENNReal}

/-- An exact law integral and a pure finite scalar produce a source-retaining
answer with the supplied consumed-premise ledger. -/
@[macro_inline, trust_claim] def integralAnswer (h : Ch.HigherOrder.Interpretable p)
    {value : X.Carrier → ENNReal}
    (law : ∀ x, Measure.lintegral
      (Ch.HigherOrder.Laws.embed g (Ch.HigherOrder.space τ)
        (Ch.HigherOrder.interpret p h (encode x))).val f = value x)
    (implementation : Realizer (scalarFamily encode) value) (ledger : Ledger := .nil) :
    IntegralAnswer encode p f where
  exhibit := implementation.exhibit
  ledger := ledger
  holds := ⟨_, value, lawDenotation p h, law, implementation.realization⟩

@[trust_claim] theorem IntegralAnswer.integral (answer : IntegralAnswer encode p f)
    (h : Ch.HigherOrder.Interpretable p) (x : X.Carrier) :
    ENNReal.finite (answer.exhibit.eval (encode x)) = Measure.lintegral
      (Ch.HigherOrder.Laws.embed g (Ch.HigherOrder.space τ)
        (Ch.HigherOrder.interpret p h (encode x))).val f := by
  have satisfied := answer.satisfaction x
  change Measure.lintegral (answer.target (encode x)).val f = answer.witness x at satisfied
  rw [answer.target_of (lawDenotation p h)] at satisfied
  exact (answer.realization x).trans satisfied.symm

@[trust_claim] theorem IntegralAnswer.mass
    (answer : IntegralAnswer encode p (fun _ => ENNReal.one))
    (h : Ch.HigherOrder.Interpretable p) (x : X.Carrier) :
    ENNReal.finite (answer.exhibit.eval (encode x)) = SFinite.mass (Ch.HigherOrder.space τ)
      (Ch.HigherOrder.Laws.embed g (Ch.HigherOrder.space τ)
        (Ch.HigherOrder.interpret p h (encode x))) :=
  (answer.integral h x).trans (integral_one
    (Hom.comp (Ch.HigherOrder.Laws.embed g (Ch.HigherOrder.space τ))
      (Ch.HigherOrder.interpret p h)) (encode x))

end Continuous.Law
end RePPL.Ag
