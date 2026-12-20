module

public import RePPL.Inference.Exact.Law
public import RePPL.Inference.Exact.Plan
public import RePPL.Ch.Meaning.Measurable.Pure
meta import Trust.Claim

@[expose] public section

/-!
# A scalar and a Church value

A law-level scalar (`Requests.Law.Continuous.Law.Scalar`) is pure code at any
context. A Church value (`Plan.ChurchValue`) is the same code with a
first-order context's measurability, which purity supplies. Each is the other
at a first-order context (`ofChurchValue`, `toChurchValue`), and the scalar's
meaning at a carried environment is the code's raw evaluation there
(`eval_ofAtomic`).
-/

set_option autoImplicit false

namespace RePPL.Inference.Exact.Law.Continuous.Law.Scalar

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Ch.Meaning.FirstOrder.Values

variable {context : Ctx} {environment : Ch.Carrier.Space.FirstOrderContext context}

/-- A scalar's meaning at a carried environment is its raw evaluation there. -/
@[trust_claim] theorem eval_ofAtomic (environment : Ch.Carrier.Space.FirstOrderContext context)
    (scalar : Scalar context) (raw : Env Ch.Carrier.Base.base context) :
    scalar.eval (ofAtomicEnvironmentHom environment raw) =
      scalar.value.eval Ch.Carrier.Base.base scalar.executable raw :=
  Ch.Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic environment (.real .nonneg) scalar.value
    scalar.executable scalar.safe raw

/-- A Church value's code as a scalar. -/
def ofChurchValue (delivered : Exact.Plan.ChurchValue environment (.real .nonneg)) :
    Scalar context :=
  ⟨delivered.value, delivered.evidence.pure⟩

/-- A scalar's code as a Church value at a first-order context. -/
def toChurchValue (environment : Ch.Carrier.Space.FirstOrderContext context)
    (scalar : Scalar context) : Exact.Plan.ChurchValue environment (.real .nonneg) :=
  ⟨scalar.value, scalar.executable,
    Ch.Meaning.Space.ValueMeasurable.of_pure environment (.real .nonneg) scalar.value
      scalar.executable⟩

/-- The scalar of a Church value means the value's evaluation. -/
@[trust_claim] theorem ofChurchValue_eval
    (delivered : Exact.Plan.ChurchValue environment (.real .nonneg))
    (raw : Env Ch.Carrier.Base.base context) :
    (ofChurchValue delivered).eval (ofAtomicEnvironmentHom environment raw) = delivered.eval raw :=
  eval_ofAtomic environment (ofChurchValue delivered) raw

/-- The Church value of a scalar evaluates to the scalar's meaning. -/
@[trust_claim] theorem toChurchValue_eval (environment : Ch.Carrier.Space.FirstOrderContext context)
    (scalar : Scalar context) (raw : Env Ch.Carrier.Base.base context) :
    (scalar.toChurchValue environment).eval raw =
      scalar.eval (ofAtomicEnvironmentHom environment raw) :=
  (eval_ofAtomic environment scalar raw).symm

end RePPL.Inference.Exact.Law.Continuous.Law.Scalar
