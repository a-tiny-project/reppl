import RePPL.Ag.Value
import RePPL.Ch.Finite.Table

/-! Parametric source evaluation.

A selected mathematical model supplies trace spaces and output measures. The
library does not identify continuous traces with finite table rows.

A finite table is the term evaluator's: values over its carriers, each weighted
by a nonnegative term. A model reads a table as an output measure exactly, and
compares two output measures by their laws, so two tables that name one law
but differ as lists stay two measures with one law.
-/

set_option autoImplicit false

namespace RePPL.Ag

open RePPL.Ch

/-- A mathematical model of Church code: trace spaces, output measures, the
pushforward along a return map, the joint relation that selects a trace law for
a source, the reading of a finite table as an output measure, and the law an
output measure has. -/
structure Semantics : Type 1 where
  Trace : Type
  Point : Trace → Type
  TraceMeasure : Trace → Type
  Value : Ty → Type
  Measure : Ty → Type
  push : (ty : Ty) → (trace : Trace) → TraceMeasure trace → (Point trace → Value ty) →
    Measure ty
  Joint : (context : Ctx) → (grade : Grade) → (ty : Ty) → Ch.Code context grade ty →
    Env Finite.base context → (trace : Trace) → TraceMeasure trace →
      (Point trace → Value ty) → Type
  table : (ty : Ty) → Finite.Table (ty.denote Finite.base) → Measure ty
  Law : Ty → Type
  law : (ty : Ty) → Measure ty → Law ty

/-- Source evaluation selects a trace, a trace law, and a return map whose joint
evidence holds and whose pushforward is the target. -/
structure Eval (semantics : Semantics) {context : Ctx} {grade : Grade} {ty : Ty}
    (source : Ch.Code context grade ty) (environment : Env Finite.base context)
    (target : semantics.Measure ty) : Type where
  trace : semantics.Trace
  traceMeasure : semantics.TraceMeasure trace
  returnMap : semantics.Point trace → semantics.Value ty
  joint : semantics.Joint context grade ty source environment trace traceMeasure returnMap
  pushforward : semantics.push ty trace traceMeasure returnMap = target

/-- A finite table at every environment, with source evaluation to it. -/
structure TableRep (semantics : Semantics) {context : Ctx} {grade : Grade} {ty : Ty}
    (source : Ch.Code context grade ty) : Type where
  table : Env Finite.base context → Finite.Table (ty.denote Finite.base)
  evaluation : ∀ environment,
    Eval semantics source environment (semantics.table ty (table environment))

/-- A checked equality may change the finite presentation without changing source
evaluation. -/
def TableRep.represent {semantics : Semantics} {context : Ctx} {grade : Grade} {ty : Ty}
    {source : Ch.Code context grade ty} (representation : TableRep semantics source)
    (rows : Env Finite.base context → Finite.Table (ty.denote Finite.base))
    (equal : ∀ environment, representation.table environment = rows environment) :
    TableRep semantics source where
  table := rows
  evaluation environment := equal environment ▸ representation.evaluation environment

end RePPL.Ag
