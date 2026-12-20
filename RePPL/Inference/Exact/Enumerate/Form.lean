module

public import RePPL.Ch.Meaning.Safe.FirstOrder
meta import Trust.Claim

@[expose] public section

/-! # Table forms

A table form is one way for a Church program to hold a finite measure over the
outcomes of a first-order type at run time. It gives the table's Church type and
the measure each table value stands for, and three capabilities in order of what
they ask of the outcome type: the integral of a nonnegative test
(`IntegralForm`) asks for a total row, the weight at a point (`DensityForm`) asks
for an equality, and a draw (`TableForm`) asks for a value to fall back on. Each
code reads the table bound in its context, so a producer binds the table once.

Mass is the integral of one, and the weight at a point is the table's density
against counting measure, so the producers for mass, expectation, density,
sampler and exact block are written once against these interfaces, each at the
weakest that serves. A dense table over a finite universe is one form; a list of
weighted rows is another.

The draw's law is stated without a case on the total: the table is its total
times the draw. At total zero the table is zero and the draw is any law, which
is what a properly weighted block needs. -/

set_option autoImplicit false

namespace RePPL.Inference.Exact.Enumerate.Form

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Probability.Measure Probability.Real

/-- A Church representation of finite measures over the outcomes of `result`,
with an integral lawful against the represented measure. It asks nothing of the
outcome type beyond a total row, so a table of whole paths has one. -/
structure IntegralForm {ty : Ty} (result : FirstOrder ty) where
  /-- The table's Church type. -/
  Table : Ty
  table : FirstOrder Table
  /-- The finite measure a table value stands for. -/
  measure : Table.denote base → Measure result.space
  /-- The integral of a nonnegative test against the table bound at the head. -/
  expect : {context : Ctx} → Val (ty :: context) (.real .nonneg) → Val (Table :: context) (.real .nonneg)
  expect_pure : ∀ {context : Ctx} {test : Val (ty :: context) (.real .nonneg)},
    Core.Pure test → Core.Pure (expect test)
  expect_eval : ∀ {context : Ctx} (_environment : FirstOrderContext context)
    {test : Val (ty :: context) (.real .nonneg)} (testPure : Core.Pure test)
    (rows : Table.denote base) (input : Env base context),
    ENNReal.finite ((expect test).eval base (expect_pure testPure) (rows, input)) =
      lintegral (measure rows) fun outcome => ENNReal.finite (test.eval base testPure (outcome, input))

/-- An integral form that can also read a point. Reading compares outcomes, so it
needs an equality the outcome type may not have. An empty carrier has one. -/
structure DensityForm {ty : Ty} (result : FirstOrder ty) extends IntegralForm result where
  /-- The weight of the table bound at the head at the point beneath it: the
  measure of that point, so a density against counting measure. -/
  read : {context : Ctx} → Val (Table :: ty :: context) (.real .nonneg)
  read_pure : ∀ {context : Ctx}, Core.Pure (read (context := context))
  read_eval : ∀ {context : Ctx} (rows : Table.denote base) (point : ty.denote base)
    (input : Env base context),
    ENNReal.finite (read.eval base read_pure (rows, point, input)) =
      measure rows (Set.singleton point)

structure TableForm {ty : Ty} (result : FirstOrder ty) extends IntegralForm result where
  /-- A draw from the table bound at the head. -/
  draw : {context : Ctx} → Code (Table :: context) .prob ty
  drawMeaning : ∀ {context : Ctx} (environment : FirstOrderContext context),
    Meaning.Safe.FirstOrder.FirstOrderInterpretation (FirstOrderContext.cons table environment) result draw
  /-- The table is its total times the draw. -/
  draw_kernel : ∀ {context : Ctx} (environment : FirstOrderContext context)
    (rows : Table.denote base) (input : Env base context),
    Measure.smul (measure rows Set.univ) ((drawMeaning environment).kernel (rows, input)) =
      measure rows

end RePPL.Inference.Exact.Enumerate.Form
