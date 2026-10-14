import RePPL.Functions.List
import RePPL.Ch.HigherOrder.Fold
import RePPL.Distributions.Normal.Density
import Problib.Analysis.Gaussian.Network.Check
import Trust.Claim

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

Natively, Choir refuses the block: `gaussian` is the polar sampler, a
rejection loop, and the lowering admits a `foldM` only when its step holds no
loop. A loop-free Gaussian sampler lifts that refusal, and the draw then
lowers to one forward fold, which native conversion does not carry yet.
-/

set_option autoImplicit false

namespace RePPL.Distributions.GaussianVector

open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Functions
open Normal.Polar (parameterType)

/-! ### Types -/

/-- A regression row: its intercept, its coefficients and its positive
innovation variance. -/
abbrev RowTy : Ty := .product .real (.product (.list .real) .positive)

/-- The block's answer: the first place the lists are not shaped, or a draw. -/
abbrev ResultTy : Ty := .sum .nat (.list .real)

/-- The block's context: the variances, the coefficient rows, the intercepts. -/
abbrev NetworkCtx : Ctx := [.list .positive, .list (.list .real), .list .real]

/-! ### The shape pass -/

section Shape

variable {c : Ctx}

/-- The first row of `B` whose coefficient count is not its position, as
`inr k`, or `inl ()` when every row is triangular. The fold carries the
position forward through a continuation. -/
def raggedFn : Val c (.arrow (.list (.list .real)) (.sum .unit .nat)) :=
  .lam (.app (.listFold
    (.lam (.lam (.lam
      -- context: count, rest, row, B
      (.ite (.natEq (.app lengthFn (.var (.tail (.tail .head)))) (.var .head))
        (.app (.var (.tail .head)) (next (.var .head)))
        (.inr (.var .head))))))
    (.lam (.inl .unit)) (.var .head)) (.nat 0))

/-- `triangularFailure μ B d` as a value: `inr k` at the first failure, `inl ()`
on shaped lists. -/
def failureFn :
    Val c (.arrow (.list .real) (.arrow (.list (.list .real)) (.arrow (.list .positive)
      (.sum .unit .nat)))) :=
  .lam (.lam (.lam
    -- context: d, B, μ
    (.valueSumCases (.app raggedFn (.var (.tail .head)))
      -- context: (), d, B, μ
      (.ite (.natEq (.app lengthFn (.var (.tail (.tail (.tail .head)))))
          (.app lengthFn (.var (.tail (.tail .head)))))
        (.ite (.natEq (.app lengthFn (.var (.tail .head))) (.app lengthFn (.var (.tail (.tail .head)))))
          (.inl .unit) (.inr (.app lengthFn (.var (.tail (.tail .head))))))
        (.inr (.app lengthFn (.var (.tail (.tail .head))))))
      (.inr (.var .head)))))

/-- The positive one, read where `d` has run out. Shaped lists never reach it. -/
def positiveOne : Val c .positive := .positive (Surface.positiveRat 1 (by decide))

/-- Zip `μ`, `B` and `d` into rows along `B`. The fold carries the unread
parts of `μ` and `d` forward through a continuation. -/
def zipRowsFn :
    Val c (.arrow (.list .real) (.arrow (.list (.list .real)) (.arrow (.list .positive)
      (.list RowTy)))) :=
  .lam (.lam (.lam
    -- context: d, B, μ
    (.app (.listFold
      (.lam (.lam (.lam
        -- context: unread, rest, row, d, B, μ
        (.listCons
          (.pair (headOf (.projectFirst (.var .head)))
            (.pair (.var (.tail (.tail .head))) (headOr positiveOne (.projectSecond (.var .head)))))
          (.app (.var (.tail .head))
            (.pair (tailOf (.projectFirst (.var .head))) (tailOf (.projectSecond (.var .head)))))))))
      (.lam .listNil) (.var (.tail .head)))
      (.pair (.var (.tail (.tail .head))) (.var .head)))))

end Shape

/-- The shape pass over the block's own lists: `inl k` at a failure, the rows
otherwise. -/
def networkRows? : Val NetworkCtx (.sum .nat (.list RowTy)) :=
  .valueSumCases
    (.app (.app (.app failureFn (.var (.tail (.tail .head)))) (.var (.tail .head))) (.var .head))
    (.inr (.app (.app (.app zipRowsFn (.var (.tail (.tail (.tail .head)))))
      (.var (.tail (.tail .head)))) (.var (.tail .head))))
    (.inl (.var .head))

/-! ### The draw -/

section Draw

variable {c : Ctx}

/-- `gaussian` reads its parameters at the head of the step's context. -/
def parameterPlace : Renaming [parameterType] (parameterType :: c)
  | _, .head => .head

/-- A node's Gaussian parameters given the prefix `x`: the mean
`μᵢ + ⟨Bᵢ, x⟩` and the variance `dᵢ`. Context: the row, then the prefix. -/
def stepParameters : Val (RowTy :: .list .real :: c) parameterType :=
  .pair
    (.realAdd (.projectFirst (.var .head))
      (.app (.app dotFn (.projectFirst (.projectSecond (.var .head)))) (.var (.tail .head))))
    (.projectSecond (.projectSecond (.var .head)))

/-- The prefix with the drawn node appended. Context: the node, the
parameters, the row, the prefix. -/
def appendDrawn : Val (.real :: parameterType :: RowTy :: .list .real :: c) (.list .real) :=
  .app (.app snocFn (.var (.tail (.tail (.tail .head))))) (.var .head)

/-- One node: draw `xᵢ ~ N(μᵢ + ⟨Bᵢ, x⟩, dᵢ)` given the prefix `x`, and append
it. Context: the row, then the prefix. -/
def drawStep : Code (RowTy :: .list .real :: c) .prob (.list .real) :=
  .bind (.ret stepParameters)
    (.bind (Normal.Polar.Family.gaussian.rename parameterPlace) (.ret appendDrawn))

/-- Draw a network given as its rows: one `foldM` over the rows from the empty
prefix. -/
def networkDraw (rows : Val c (.list RowTy)) : Code c .prob (.list .real) :=
  HigherOrder.foldM (.ret .listNil) drawStep rows

end Draw

/-! ### The block -/

/-- The Gaussian network block: the shape pass, then the draw. -/
def gaussianNetwork : Code NetworkCtx .prob ResultTy :=
  .sumCases networkRows? (.ret (.inl (.var .head)))
    (.bind (networkDraw (.var .head)) (.ret (.inr (.var .head))))

end RePPL.Distributions.GaussianVector
