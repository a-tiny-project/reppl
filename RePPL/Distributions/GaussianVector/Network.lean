module
public import RePPL.Api
import RePPL.Ch.Carrier.Reduce
import RePPL.Ch.Surface

public import RePPL.Distributions.Functions.List
public import RePPL.Ch.Meaning.FirstOrder.Fold
public import RePPL.Distributions.Normal.Polar.Family.Kernel
public import Probability.Analysis.Gaussian.Network.Check
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # The Gaussian network block

`gaussianNetwork` reads a network as three runtime lists, the intercepts
`μ : List ℝ`, the coefficient rows `B : List (List ℝ)` and the innovation
variances `d : List ℝ>0`, and draws from it. Its answer is typed:

- `inl k`: the lists are not a network. Row `k < n = |B|` of `B` does not hold
  `k` coefficients, or `k = n` and `μ` or `d` does not hold `n` entries. No
  draw is made, so nothing reads a ragged row as some other network.
- `inr x`: `x` is a draw from the network, node by node.

The shape pass (`networkRows?`) is a pure value. On success it zips the three
lists into regression rows, each an intercept, its coefficients and its
variance (`RowTy`). The draw (`networkDraw`) is one `foldM` over the rows: node
`i` is drawn from `gaussian (μᵢ + ⟨Bᵢ, x⟩, dᵢ)` given the prefix `x` drawn so
far, and appended to it. `networkDraw` takes rows, not three lists, so the
field block and the Kalman blocks draw from the networks their own code builds.
Its contract holds at the rows of a `Network` only.

These laws describe the ideal block. Native compilation also checks the
entry layout and the Polar sampler's realizer certificate.
-/

set_option autoImplicit false

namespace RePPL.Distributions.GaussianVector.Network

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Kernel RePPL.Ch.Carrier.Lanes RePPL.Ch.Carrier.Law.Function RePPL.Ch.Carrier.Law.Giry RePPL.Ch.Carrier.PAP.Analytic RePPL.Ch.Carrier.Presentation RePPL.Ch.Carrier.Reduce RePPL.Ch.Carrier.Scalar RePPL.Ch.Carrier.Space RePPL.Ch.Carrier.Uniform RePPL.Ch.Meaning.FirstOrder.Buildable RePPL.Ch.Meaning.Measurable.Substitution RePPL.Ch.Meaning.Measurable RePPL.Ch.Meaning.Space.Keys RePPL.Ch.Meaning.Space.ValueMeasurable RePPL.Ch.Meaning.Space RePPL.Ch.Syntax RePPL.Ch.Syntax.FirstOrderDecision
open RePPL.Ch.Syntax.FirstOrder hiding index
open RePPL.Distributions.Functions.List
open Normal.Polar.Proposal (parameterType)

/-! ### Types -/

/-- One variable in a linear-Gaussian belief network, storing its baseline mean
(intercept), its linear dependence weights on earlier variables, and its
positive conditional noise variance `(intercept, coefficients, variance)`.

Type abbreviation `.product (.real .all) (.product (.list (.real .all)) (.real .positive))`. -/
abbrev RowTy : Ty := .product (.real .all) (.product (.list (.real .all)) (.real .positive))

/-- The block's answer: the first place the lists are not shaped, or a draw. -/
abbrev ResultTy : Ty := .sum .nat (.list (.real .all))

/-- The block's context: the variances, the coefficient rows, the intercepts. -/
abbrev NetworkCtx : Ctx := [.list (.real .positive), .list (.list (.real .all)), .list (.real .all)]

/-! ### The shape pass -/

section Shape

variable {c : Ctx}

/-- The first row of `B` whose coefficient count is not its position, as
`inr k`, or `inl ()` when every row is triangular. The fold carries the
position forward through a continuation. -/
ch def raggedFn over c ⊢ List (List ℝ) → (Unit ⊕ Nat) :=
  fun coefficients =>
    (foldr (fun row rest count =>
      if lengthFn row == count then rest (next count) else inr count)
      (fun count => inl ()) coefficients : Nat → Unit ⊕ Nat) 0

/-- `triangularFailure μ B d` as a value: `inr k` at the first failure, `inl ()`
on shaped lists. -/
ch def failureFn over c ⊢ List ℝ → List (List ℝ) → List ℝ>0 → (Unit ⊕ Nat) :=
  fun mean coefficients variances =>
    match raggedFn coefficients with
    | inl valid =>
        if lengthFn mean == lengthFn coefficients then
          if lengthFn variances == lengthFn coefficients then inl () else inr (lengthFn coefficients)
        else inr (lengthFn coefficients)
    | inr index => inr index

/-- The positive one, read where `d` has run out. Shaped lists never reach it. -/
ch def positiveOne over c ⊢ ℝ>0 := 1

/-- Zip `μ`, `B` and `d` into rows along `B`. The fold carries the unread
parts of `μ` and `d` forward through a continuation. -/
ch def zipRowsFn over c ⊢ List ℝ → List (List ℝ) → List ℝ>0 → List RowTy :=
  fun mean coefficients variances =>
    (foldr (fun row rest unread =>
      (headOf unread.1, (row, headOr positiveOne unread.2)) ::
        rest (tailOf unread.1, tailOf unread.2))
      (fun unread => []) coefficients : (List ℝ × List ℝ>0) → List RowTy) (mean, variances)

end Shape

/-- The shape pass over the block's own lists: `inl k` at a failure, the rows
otherwise. -/
ch def networkRows? (mean : List ℝ) (coefficients : List (List ℝ)) (variances : List ℝ>0) ⊢
    Nat ⊕ List RowTy :=
  match failureFn mean coefficients variances with
  | inl valid => inr (zipRowsFn mean coefficients variances)
  | inr index => inl index

/-! ### The draw -/

section Draw

variable {c : Ctx}

/-- `gaussian` reads its parameters at the head of the step's context. -/
def parameterPlace : Renaming [parameterType] (parameterType :: c)
  | _, .head => .head

/-- A node's Gaussian parameters given the prefix `x`: the mean
`μᵢ + ⟨Bᵢ, x⟩` and the variance `dᵢ`. Context: the row, then the prefix. -/
ch def stepParameters over c (before : List ℝ) (row : RowTy) ⊢ parameterType :=
  (row.1 + dotFn row.2.1 before, row.2.2)

/-- The prefix with the drawn node appended. Context: the node, the
parameters, the row, the prefix. -/
ch def appendDrawn over c (before : List ℝ) (row : RowTy) (parameters : parameterType) (node : ℝ) ⊢ List ℝ :=
  snocFn before node

/-- One node: draw `xᵢ ~ N(μᵢ + ⟨Bᵢ, x⟩, dᵢ)` given the prefix `x`, and append
it. Context: the row, then the prefix. -/
ch def drawStep over c (before : List ℝ) (row : RowTy) ⊢ Prob (List ℝ) := do
  let parameters ← pure stepParameters
  let node ← Normal.Polar.Family.Kernel.gaussian parameters
  return appendDrawn

/-- Simulates a full vector of correlated Gaussian variables sequentially from
a linear-Gaussian belief network `rows`, drawing each node from its conditional
Normal distribution given the earlier drawn values.

Implemented as a single `Code.foldM` over `rows` starting from the empty prefix
`[]`. -/
def networkDraw (rows : Val c (.list RowTy)) : Code c .prob (.list (.real .all)) :=
  ch% Code.foldM (pure ([] : List ℝ)) drawStep rows

end Draw

/-! ### The block -/

/-- Draws a correlated vector from a linear-Gaussian belief network (such as a
state-space trajectory or hierarchical Gaussian model) specified by each node's
intercept `mean`, linear weights `coefficients` on earlier nodes, and positive
conditional noise `variances`.

Checks triangular row-shape alignment before sequentially drawing the vector
(`Prob ResultTy`) via `networkDraw`.

**Obligations.** `mean`, `coefficients`, and `variances` must agree in length,
with row `i` holding `i` coefficients. Shape mismatches return `inl index`
rather than failing at runtime.

**Surface spelling.**
`let res ← RePPL.Distributions.GaussianVector.Network.gaussianNetwork mean coeffs vars`. -/
@[api distributions]
ch def gaussianNetwork (mean : List ℝ) (coefficients : List (List ℝ)) (variances : List ℝ>0) ⊢
    Prob ResultTy :=
  match networkRows? with
  | inl index => do return inl index
  | inr rows => do
      let drawn ← networkDraw rows
      return inr drawn

end RePPL.Distributions.GaussianVector.Network

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
