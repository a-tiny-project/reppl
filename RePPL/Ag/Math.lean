import RePPL.Ag.Evaluation
import RePPL.Ag.Ledger
import RePPL.Ag.Normalization
import RePPL.Ch.Finite.Phrase
import RePPL.Ch.TypeNotation

/-! The mathematical premises a semantics must supply to Agora producers.

Every field is a named mathematical assumption. A conditional client passes this
record. `finiteReturn`, `finiteScore`, `finiteCases`, and `finiteVmap` also take `Pure`
evidence for the value they read, because evaluation reads a value only under
`Pure`. `finiteSuperpose` takes the enumeration of its index and the proof that
it is the enumeration, because a semantics may not read the list it is given.

Each table a premise names is the one the term evaluator computes for the
construct. `normalization` evaluates a normalized source to its table divided
by its total, and `normalizedLaw` gives that table the law of the Bernoulli
table at its threshold, which is the table a `flip` evaluates to.
-/

set_option autoImplicit false

namespace RePPL.Ag

open RePPL.Ch

structure MathPremises (semantics : Semantics) : Type where
  finiteReturn : (context : Ctx) → (ty : Ty) → (value : context ⊢ ty) → (run : ValRun value) →
    Pure value → (environment : Env Finite.base context) →
    Eval semantics (Ch.Code.ret value) environment
      (semantics.table ty (Finite.Table.dirac (run.run environment)))
  finiteScore : (context : Ctx) → (value : context ⊢ ℝ≥0) → (run : ValRun value) →
    Pure value → (environment : Env Finite.base context) →
    Eval semantics (Ch.Code.score value) environment
      (semantics.table (ty% Unit) ((Finite.Table.dirac ()).scale (run.run environment)))
  finiteLift : (context : Ctx) → (ty : Ty) → (source : context ⊢ Prob ty) →
    (representation : TableRep semantics source) → (environment : Env Finite.base context) →
    Eval semantics (Ch.Code.lift source) environment
      (semantics.table ty (representation.table environment))
  finiteBind : (context : Ctx) → (first result : Ty) → (left right : Grade) →
    (source : Ch.Code context left first) →
    (body : Ch.Code (first :: context) right result) →
    (sourceRep : TableRep semantics source) → (bodyRep : TableRep semantics body) →
    (environment : Env Finite.base context) →
    Eval semantics (Ch.Code.bind source body) environment
      (semantics.table result
        ((sourceRep.table environment).bind fun value => bodyRep.table (value, environment)))
  finiteCases : (context : Ctx) → (left right result : Ty) → (grade : Grade) →
    (value : context ⊢ left ⊕ right) →
    (onLeft : Ch.Code (left :: context) grade result) →
    (onRight : Ch.Code (right :: context) grade result) →
    (run : ValRun value) → Pure value → (leftRep : TableRep semantics onLeft) →
    (rightRep : TableRep semantics onRight) → (environment : Env Finite.base context) →
    Eval semantics (Ch.Code.sumCases value onLeft onRight) environment
      (semantics.table result
        (Sum.elim (fun value => leftRep.table (value, environment))
          (fun value => rightRep.table (value, environment)) (run.run environment)))
  uniformThreshold : (context : Ctx) → (threshold : IntervalLiteral) →
    (environment : Env Finite.base context) →
    Eval semantics (Ch.Code.flip threshold) environment
      (semantics.table (ty% 𝔹) (bernoulli (Finite.base.intervalLiteral threshold)))
  normalization : (source : ⊢ Measure 𝔹) →
    (representation : TableRep semantics source) → PositiveMass (representation.table ()) →
    Eval semantics (Ch.Code.normalize source) ()
      (semantics.table (ty% 𝔹) (normalized (representation.table ())))
  normalizedLaw : (table : Finite.Table Bool) → PositiveMass table →
    semantics.law (ty% 𝔹) (semantics.table (ty% 𝔹) (normalized table)) =
      semantics.law (ty% 𝔹) (semantics.table (ty% 𝔹) (bernoulli (tableThreshold table)))
  functionality : (context : Ctx) → (grade : Grade) → (ty : Ty) →
    (source : Ch.Code context grade ty) → (environment : Env Finite.base context) →
    (left right : semantics.Measure ty) →
    Eval semantics source environment left → Eval semantics source environment right →
    left = right
  finiteBoolSuperpose : (context : Ctx) → (ty : Ty) →
    (body : (context, 𝔹) ⊢ Measure ty) →
    (representation : TableRep semantics body) → (environment : Env Finite.base context) →
    Eval semantics (Ch.Code.superpose .bool body) environment
      (semantics.table ty
        (representation.table (false, environment) + representation.table (true, environment)))
  finiteSuperpose : (context : Ctx) → (index result : Ty) → (countable : Countable index) →
    (body : (context, index) ⊢ Measure result) →
    (values : List (index.denote Finite.base)) →
    Finite.enumerate countable = some values →
    (representation : TableRep semantics body) → (environment : Env Finite.base context) →
    Eval semantics (Ch.Code.superpose countable body) environment
      (semantics.table result
        (Finite.superposeTable (fun value => representation.table (value, environment)) values))
  finiteVmap : (context : Ctx) → (shape : Shape) → (argument result : Ty) → (grade : Grade) →
    (values : context ⊢ argument^shape) →
    (body : Ch.Code (argument :: context) grade result) →
    (run : ValRun values) → Pure values → (bodyRep : TableRep semantics body) →
    (environment : Env Finite.base context) →
    Eval semantics (Ch.Code.vmap values body) environment
      (semantics.table (ty% result^shape)
        (Finite.productTable shape fun index =>
          bodyRep.table (run.run environment index, environment)))

/-- The ledger an answer records when it consumes the premise record. Every
premise is a proposition, so every entry is in the `prf` register. -/
def MathPremises.ledger : Ledger :=
  .cons .prf .finiteReturn <|
  .cons .prf .finiteScore <|
  .cons .prf .finiteLift <|
  .cons .prf .finiteBind <|
  .cons .prf .finiteCases <|
  .cons .prf .uniformThreshold <|
  .cons .prf .normalization <|
  .cons .prf .normalizedLaw <|
  .cons .prf .functionality <|
  .cons .prf .finiteBoolSuperpose <|
  .cons .prf .finiteSuperpose <|
  .cons .prf .finiteVmap .nil

end RePPL.Ag
