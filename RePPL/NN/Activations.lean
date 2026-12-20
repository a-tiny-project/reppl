module

import RePPL.Ch.Syntax.EvalSimp
public import RePPL.Ch.Syntax.Binding.Substitution
public import RePPL.Ch.Syntax.Walk.AdmittedTotal
public import RePPL.Ch.Surface.Notation
meta import RePPL.Ch.Surface.Notation
meta import Trust.Claim

@[expose] public section

/-! # Tensorized `λCh` neural activations and softmax combinators

Provides pure, typed `λCh` elementwise tensor activations (`relu`, `tanh`,
`logistic`, `gelu`, `silu`) together with smooth `ADEV`-differentiable
equivalents (`smoothLogistic`, `smoothGelu`, `smoothSilu`) and numerically
stable max-shifted plus smooth row-wise `softmax` / `logSoftmax` builders. -/

set_option autoImplicit false

namespace RePPL.NN.Activations

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding

/-- Pure `let`-binding combinator matching reverse-mode `Unzip`'s shared
`ValueSplit.letIn` pattern. -/
def letVal {context : Ctx} {bound result : Ty}
    (value : Val context bound) (body : Val (bound :: context) result) : Val context result :=
  ch%
    let x := value
    body x

/-- Purity of `letVal` from purity of the bound value and body. -/
@[trust_claim] theorem letVal_pure {context : Ctx} {bound result : Ty}
    {value : Val context bound} {body : Val (bound :: context) result}
    (valuePure : Pure value) (bodyPure : Pure body) :
    Pure (letVal value body) := by
  have boundTotal : bound.total = true := Phrase.admitted_total value valuePure
  have resultTotal : result.total = true := Phrase.admitted_total body bodyPure
  simp only [letVal, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, boundTotal, resultTotal, valuePure,
    bodyPure, Bool.and_true]

/-- Map a scalar unary `λCh` expression elementwise across any tensor shape. -/
def mapTensor {context : Ctx} {shape : Shape} {elemIn elemOut : Ty}
    (fn : Val (.index shape :: context) elemIn → Val (.index shape :: context) elemOut)
    (x : Val context (.tensor shape elemIn)) : Val context (.tensor shape elemOut) :=
  ch% ⟨i ↦ fn x[i]⟩

/-- Map a binary `λCh` expression elementwise across two same-shape tensors. -/
def zipTensor {context : Ctx} {shape : Shape} {elemA elemB elemOut : Ty}
    (fn : Val (.index shape :: context) elemA → Val (.index shape :: context) elemB →
      Val (.index shape :: context) elemOut)
    (a : Val context (.tensor shape elemA)) (b : Val context (.tensor shape elemB)) :
    Val context (.tensor shape elemOut) :=
  ch% ⟨i ↦ fn a[i] b[i]⟩

/-- Scalar ReLU returning a nonnegative real via `toNNReal`. -/
def scalarReluNonneg {context : Ctx} (x : Val context (.real .all)) : Val context (.real .nonneg) :=
  ch% toNNReal x

/-- Scalar ReLU `max(0, x)` widened to `ℝ`. -/
def scalarRelu {context : Ctx} (x : Val context (.real .all)) : Val context (.real .all) :=
  ch% toReal (toNNReal x)

/-- Scalar piecewise-linear ReLU `if 0 < x then x else 0` recognized directly by
`Unzip.unzipVal?` via `ValueSplit.ite`. -/
def scalarReluIte {context : Ctx} (x : Val context (.real .all)) : Val context (.real .all) :=
  ch%
    let v := x
    if 0 < v then v else 0

/-- Scalar hyperbolic tangent `tanh(x)`. -/
def scalarTanh {context : Ctx} (x : Val context (.real .all)) : Val context (.real .all) :=
  ch% tanh x

/-- Scalar logistic sigmoid `σ(x) ∈ [0, 1]`. -/
def scalarLogisticUnit {context : Ctx} (x : Val context (.real .all)) :
    Val context (.real .unitInterval) :=
  ch% logistic x

/-- Scalar logistic sigmoid widened to `ℝ`. -/
def scalarLogistic {context : Ctx} (x : Val context (.real .all)) : Val context (.real .all) :=
  ch% toReal (logistic x)

/-- Smooth `ADEV`-differentiable scalar sigmoid `1 / (1 + exp(-x))` over `ℝ`. -/
def scalarSmoothLogistic {context : Ctx} (x : Val context (.real .all)) :
    Val context (.real .all) :=
  ch% (1 : ℝ) / ((1 : ℝ>0) + (exp (-x) : ℝ>0))

/-- Exact scalar GELU `x * toReal(normalCdf(x))`. -/
def scalarGelu {context : Ctx} (x : Val context (.real .all)) : Val context (.real .all) :=
  ch%
    let v := x
    v * toReal (normalCdf v)

/-- Exact smooth `ADEV`-differentiable scalar GELU `x * exp(logNormalCdf(x))`. -/
def scalarSmoothGelu {context : Ctx} (x : Val context (.real .all)) : Val context (.real .all) :=
  ch%
    let v := x
    v * toReal (exp (logNormalCdf v) : ℝ>0)

/-- Scalar SiLU / Swish `x * toReal(logistic(x))`. -/
def scalarSilu {context : Ctx} (x : Val context (.real .all)) : Val context (.real .all) :=
  ch%
    let v := x
    v * toReal (logistic v)

/-- Smooth `ADEV`-differentiable scalar SiLU `x / (1 + exp(-x))`. -/
def scalarSmoothSilu {context : Ctx} (x : Val context (.real .all)) : Val context (.real .all) :=
  ch%
    let v := x
    v * scalarSmoothLogistic v

/-- Tensorized ReLU `max(0, x)`. -/
def relu {context : Ctx} {shape : Shape} (x : Val context (.tensor shape (.real .all))) :
    Val context (.tensor shape (.real .all)) :=
  mapTensor scalarRelu x

/-- Tensorized piecewise-linear ReLU `if 0 < x then x else 0` compatible with `unzipVal?`. -/
def reluIte {context : Ctx} {shape : Shape} (x : Val context (.tensor shape (.real .all))) :
    Val context (.tensor shape (.real .all)) :=
  mapTensor scalarReluIte x

/-- Tensorized hyperbolic tangent `tanh(x)`. -/
def tanh {context : Ctx} {shape : Shape} (x : Val context (.tensor shape (.real .all))) :
    Val context (.tensor shape (.real .all)) :=
  mapTensor scalarTanh x

/-- Tensorized logistic sigmoid returning unit-interval values `𝕀^shape`. -/
def logisticUnit {context : Ctx} {shape : Shape} (x : Val context (.tensor shape (.real .all))) :
    Val context (.tensor shape (.real .unitInterval)) :=
  mapTensor scalarLogisticUnit x

/-- Tensorized logistic sigmoid widened to `ℝ^shape`. -/
def logistic {context : Ctx} {shape : Shape} (x : Val context (.tensor shape (.real .all))) :
    Val context (.tensor shape (.real .all)) :=
  mapTensor scalarLogistic x

/-- Tensorized smooth `ADEV`-differentiable sigmoid `1 / (1 + exp(-x))`. -/
def smoothLogistic {context : Ctx} {shape : Shape} (x : Val context (.tensor shape (.real .all))) :
    Val context (.tensor shape (.real .all)) :=
  mapTensor scalarSmoothLogistic x

/-- Tensorized exact GELU `x * toReal(normalCdf(x))`. -/
def gelu {context : Ctx} {shape : Shape} (x : Val context (.tensor shape (.real .all))) :
    Val context (.tensor shape (.real .all)) :=
  mapTensor scalarGelu x

/-- Tensorized exact smooth `ADEV`-differentiable GELU `x * exp(logNormalCdf(x))`. -/
def smoothGelu {context : Ctx} {shape : Shape} (x : Val context (.tensor shape (.real .all))) :
    Val context (.tensor shape (.real .all)) :=
  mapTensor scalarSmoothGelu x

/-- Tensorized SiLU `x * toReal(logistic(x))`. -/
def silu {context : Ctx} {shape : Shape} (x : Val context (.tensor shape (.real .all))) :
    Val context (.tensor shape (.real .all)) :=
  mapTensor scalarSilu x

/-- Tensorized smooth `ADEV`-differentiable SiLU `x * smoothLogistic(x)`. -/
def smoothSilu {context : Ctx} {shape : Shape} (x : Val context (.tensor shape (.real .all))) :
    Val context (.tensor shape (.real .all)) :=
  mapTensor scalarSmoothSilu x

/-- Elementwise tensor addition over `ℝ^shape`. -/
def tensorAdd {context : Ctx} {shape : Shape}
    (a b : Val context (.tensor shape (.real .all))) :
    Val context (.tensor shape (.real .all)) :=
  ch% a + b

/-- Elementwise tensor subtraction over `ℝ^shape`. -/
def tensorSub {context : Ctx} {shape : Shape}
    (a b : Val context (.tensor shape (.real .all))) :
    Val context (.tensor shape (.real .all)) :=
  ch% a - b

/-- Elementwise tensor product over `ℝ^shape`. -/
def tensorMul {context : Ctx} {shape : Shape}
    (a b : Val context (.tensor shape (.real .all))) :
    Val context (.tensor shape (.real .all)) :=
  ch% a * b

/-- Scale every entry of a tensor by a scalar value `c : ℝ`. -/
def tensorScale {context : Ctx} {shape : Shape}
    (scale : Val context (.real .all))
    (x : Val context (.tensor shape (.real .all))) :
    Val context (.tensor shape (.real .all)) :=
  ch% scale * x

/-- Constant tensor filled with a rational value in domain `d`. -/
def tensorConst {context : Ctx} (shape : Shape) (d : Domain) (q : Domain.RatIn d) :
    Val context (.tensor shape (.real d)) :=
  ch% ⟨_ ↦ q⟩

/-- Max-shifted numerically stable `softmax` over any tensor shape `shape`.
Uses `maximum` so arbitrary logits cannot overflow `exp`, and adds a positive
`eps` guard to guarantee strictly positive denominator typing without runtime
casts. -/
def softmax {context : Ctx} {shape : Shape}
    (logits : Val context (.tensor shape (.real .all)))
    (eps : Domain.RatIn .positive := ⟨1 / 1000000000, by decide +kernel⟩) :
    Val context (.tensor shape (.real .all)) :=
  ch%
    let x := logits
    let m := maximum x
    let exps : ℝ≥0^shape := ⟨i ↦ toNNReal (exp (x[i] - m) : ℝ>0)⟩
    let denom : ℝ>0 := eps + sum exps
    ⟨i ↦ toReal exps[i] / denom⟩

/-- Max-shifted numerically stable `logSoftmax` over any tensor shape `shape`:
`logSoftmax(x)_i = (x_i - m) - log(eps + ∑_j exp(x_j - m))`. -/
def logSoftmax {context : Ctx} {shape : Shape}
    (logits : Val context (.tensor shape (.real .all)))
    (eps : Domain.RatIn .positive := ⟨1 / 1000000000, by decide +kernel⟩) :
    Val context (.tensor shape (.real .all)) :=
  ch%
    let x := logits
    let m := maximum x
    let shifted : ℝ^shape := ⟨i ↦ x[i] - m⟩
    let logZ := log (eps + sum (⟨i ↦ toNNReal (exp shifted[i] : ℝ>0)⟩ : ℝ≥0^shape))
    ⟨i ↦ shifted[i] - logZ⟩

/-- Smooth `ADEV`-differentiable `softmax` without `maximum`, recognized
directly by `Unzip.unzipVal?` with strictly positive denominator `eps + ∑ exp(x)`. -/
def softmaxSmooth {context : Ctx} {shape : Shape}
    (logits : Val context (.tensor shape (.real .all)))
    (eps : Domain.RatIn .positive := ⟨1 / 1000000000, by decide +kernel⟩) :
    Val context (.tensor shape (.real .all)) :=
  ch%
    let exps : ℝ≥0^shape := ⟨i ↦ toNNReal (exp logits[i] : ℝ>0)⟩
    let denom : ℝ>0 := eps + sum exps
    ⟨i ↦ toReal exps[i] / denom⟩

/-- Smooth `ADEV`-differentiable `logSoftmax` without `maximum`, recognized
directly by `Unzip.unzipVal?`: `x_i - log(eps + ∑_j exp(x_j))`. -/
def logSoftmaxSmooth {context : Ctx} {shape : Shape}
    (logits : Val context (.tensor shape (.real .all)))
    (eps : Domain.RatIn .positive := ⟨1 / 1000000000, by decide +kernel⟩) :
    Val context (.tensor shape (.real .all)) :=
  ch%
    let x := logits
    let logZ := log (eps + sum (⟨i ↦ toNNReal (exp x[i] : ℝ>0)⟩ : ℝ≥0^shape))
    ⟨i ↦ x[i] - logZ⟩

/-- Row-sum contraction spec for 2D `[rows, cols] × [cols, cols] → [rows, cols]`. -/
def rowSum2DSpec : DotGeneralSpec :=
  { lhsBatch := [], rhsBatch := [], lhsContract := [1], rhsContract := [0] }

/-- Shape validity proof for `rowSum2DSpec` on any `[rows, cols]`. -/
@[trust_claim] theorem rowSum2DSpec_outputShape? (rows cols : Nat) :
    rowSum2DSpec.outputShape? [rows, cols] [cols, cols] = some [rows, cols] := by
  simp only [rowSum2DSpec, DotGeneralSpec.outputShape?, DotGeneralSpec.validShapes,
    DotGeneralSpec.outputShape, DotGeneralSpec.matchingExtents,
    List.getElem?_cons_zero, List.getElem?_cons_succ, beq_self_eq_true, Bool.and_true]
  rfl

/-- Smooth row-wise 2D `softmax` on `[rows, cols]` using `dotGeneral` row-sum
contraction so every intermediate stays bulk-tensorized and `unzipVal?`-ready. -/
def rowSoftmax2DSmooth {context : Ctx} {rows cols : Nat}
    (logits : Val context (.tensor [rows, cols] (.real .all)))
    (eps : Domain.RatIn .positive := ⟨1 / 1000000000, by decide +kernel⟩) :
    Val context (.tensor [rows, cols] (.real .all)) :=
  ch%
    let exps : ℝ≥0^([rows, cols]) := ⟨i ↦ toNNReal (exp logits[i] : ℝ>0)⟩
    let rowSums := dotGeneral rowSum2DSpec exps (⟨_ ↦ (1 : ℝ≥0)⟩ : ℝ≥0^([cols, cols]))
    ⟨i ↦ toReal exps[i] / (eps + rowSums[i])⟩

/-- Smooth row-wise 2D `logSoftmax` on `[rows, cols]` using `dotGeneral` row-sum
contraction: `logits[r, c] - log(eps + ∑_k exp(logits[r, k]))`. -/
def rowLogSoftmax2DSmooth {context : Ctx} {rows cols : Nat}
    (logits : Val context (.tensor [rows, cols] (.real .all)))
    (eps : Domain.RatIn .positive := ⟨1 / 1000000000, by decide +kernel⟩) :
    Val context (.tensor [rows, cols] (.real .all)) :=
  ch%
    let x := logits
    let rowSums := dotGeneral rowSum2DSpec
      (⟨i ↦ toNNReal (exp x[i] : ℝ>0)⟩ : ℝ≥0^([rows, cols]))
      (⟨_ ↦ (1 : ℝ≥0)⟩ : ℝ≥0^([cols, cols]))
    ⟨i ↦ x[i] - log (eps + rowSums[i])⟩

/-! ### Purity theorems -/

@[trust_claim] theorem relu_pure {context : Ctx} {shape : Shape}
    {x : Val context (.tensor shape (.real .all))} (hx : Pure x) : Pure (relu x) := by
  simpa only [relu, mapTensor, scalarRelu, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken,
    Phrase.admitted_rename, Ty.total, Bool.and_true] using hx

@[trust_claim] theorem reluIte_pure {context : Ctx} {shape : Shape}
    {x : Val context (.tensor shape (.real .all))} (hx : Pure x) : Pure (reluIte x) := by
  simpa only [reluIte, mapTensor, scalarReluIte, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted,
    Phrase.weaken, Phrase.admitted_rename, Ty.total, Bool.and_true, Bool.true_and] using hx

@[trust_claim] theorem tanh_pure {context : Ctx} {shape : Shape}
    {x : Val context (.tensor shape (.real .all))} (hx : Pure x) : Pure (tanh x) := by
  simpa only [tanh, mapTensor, scalarTanh, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken,
    Phrase.admitted_rename, Ty.total, Bool.and_true] using hx

@[trust_claim] theorem logisticUnit_pure {context : Ctx} {shape : Shape}
    {x : Val context (.tensor shape (.real .all))} (hx : Pure x) : Pure (logisticUnit x) := by
  simpa only [logisticUnit, mapTensor, scalarLogisticUnit, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted,
    Phrase.weaken, Phrase.admitted_rename, Ty.total, Bool.and_true] using hx

@[trust_claim] theorem logistic_pure {context : Ctx} {shape : Shape}
    {x : Val context (.tensor shape (.real .all))} (hx : Pure x) : Pure (logistic x) := by
  simpa only [logistic, mapTensor, scalarLogistic, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted,
    Phrase.weaken, Phrase.admitted_rename, Ty.total, Bool.and_true] using hx

@[trust_claim] theorem smoothLogistic_pure {context : Ctx} {shape : Shape}
    {x : Val context (.tensor shape (.real .all))} (hx : Pure x) : Pure (smoothLogistic x) := by
  simpa only [smoothLogistic, mapTensor, scalarSmoothLogistic, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted,
    Phrase.weaken, Phrase.admitted_rename, Ty.total, Bool.and_true, Bool.true_and] using hx

@[trust_claim] theorem gelu_pure {context : Ctx} {shape : Shape}
    {x : Val context (.tensor shape (.real .all))} (hx : Pure x) : Pure (gelu x) := by
  simpa only [gelu, mapTensor, scalarGelu, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted,
    Phrase.weaken, Phrase.admitted_rename, Ty.total, Bool.and_true, Bool.true_and] using hx

@[trust_claim] theorem smoothGelu_pure {context : Ctx} {shape : Shape}
    {x : Val context (.tensor shape (.real .all))} (hx : Pure x) : Pure (smoothGelu x) := by
  simpa only [smoothGelu, mapTensor, scalarSmoothGelu, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted,
    Phrase.weaken, Phrase.admitted_rename, Ty.total, Bool.and_true, Bool.true_and] using hx

@[trust_claim] theorem silu_pure {context : Ctx} {shape : Shape}
    {x : Val context (.tensor shape (.real .all))} (hx : Pure x) : Pure (silu x) := by
  simpa only [silu, mapTensor, scalarSilu, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted,
    Phrase.weaken, Phrase.admitted_rename, Ty.total, Bool.and_true, Bool.true_and] using hx

@[trust_claim] theorem smoothSilu_pure {context : Ctx} {shape : Shape}
    {x : Val context (.tensor shape (.real .all))} (hx : Pure x) : Pure (smoothSilu x) := by
  simpa only [smoothSilu, mapTensor, scalarSmoothSilu, scalarSmoothLogistic,
    RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename, Ty.total,
    Bool.and_true, Bool.true_and] using hx

@[trust_claim] theorem tensorAdd_pure {context : Ctx} {shape : Shape}
    {a b : Val context (.tensor shape (.real .all))} (ha : Pure a) (hb : Pure b) :
    Pure (tensorAdd a b) := by
  simp only [tensorAdd, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken,
    Phrase.admitted_rename, Ty.total, ha, hb, Bool.and_true]

@[trust_claim] theorem tensorSub_pure {context : Ctx} {shape : Shape}
    {a b : Val context (.tensor shape (.real .all))} (ha : Pure a) (hb : Pure b) :
    Pure (tensorSub a b) := by
  simp only [tensorSub, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken,
    Phrase.admitted_rename, Ty.total, ha, hb, Bool.and_true]

@[trust_claim] theorem tensorMul_pure {context : Ctx} {shape : Shape}
    {a b : Val context (.tensor shape (.real .all))} (ha : Pure a) (hb : Pure b) :
    Pure (tensorMul a b) := by
  simp only [tensorMul, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken,
    Phrase.admitted_rename, Ty.total, ha, hb, Bool.and_true]

@[trust_claim] theorem tensorScale_pure {context : Ctx} {shape : Shape}
    {scale : Val context (.real .all)} {x : Val context (.tensor shape (.real .all))}
    (hs : Pure scale) (hx : Pure x) : Pure (tensorScale scale x) := by
  simp only [tensorScale, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken,
    Phrase.admitted_rename, Ty.total, hs, hx, Bool.and_true]

@[trust_claim] theorem softmax_pure {context : Ctx} {shape : Shape}
    {logits : Val context (.tensor shape (.real .all))} (eps : Domain.RatIn .positive)
    (hl : Pure logits) : Pure (softmax logits eps) := by
  simpa only [softmax, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Ty.total, Bool.and_true,
    Bool.true_and] using hl

@[trust_claim] theorem logSoftmax_pure {context : Ctx} {shape : Shape}
    {logits : Val context (.tensor shape (.real .all))} (eps : Domain.RatIn .positive)
    (hl : Pure logits) : Pure (logSoftmax logits eps) := by
  simpa only [logSoftmax, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Ty.total, Bool.and_true,
    Bool.true_and] using hl

@[trust_claim] theorem softmaxSmooth_pure {context : Ctx} {shape : Shape}
    {logits : Val context (.tensor shape (.real .all))} (eps : Domain.RatIn .positive)
    (hl : Pure logits) : Pure (softmaxSmooth logits eps) := by
  simpa only [softmaxSmooth, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken,
    Phrase.admitted_rename, Ty.total, Bool.and_true, Bool.true_and] using hl

@[trust_claim] theorem logSoftmaxSmooth_pure {context : Ctx} {shape : Shape}
    {logits : Val context (.tensor shape (.real .all))} (eps : Domain.RatIn .positive)
    (hl : Pure logits) : Pure (logSoftmaxSmooth logits eps) := by
  simpa only [logSoftmaxSmooth, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Ty.total,
    Bool.and_true, Bool.true_and] using hl

@[trust_claim] theorem rowSoftmax2DSmooth_pure {context : Ctx} {rows cols : Nat}
    {logits : Val context (.tensor [rows, cols] (.real .all))} (eps : Domain.RatIn .positive)
    (hl : Pure logits) : Pure (rowSoftmax2DSmooth logits eps) := by
  simpa only [rowSoftmax2DSmooth, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted,
    Phrase.weaken, Phrase.admitted_rename, Ty.total, Bool.and_true, Bool.true_and] using hl

@[trust_claim] theorem rowLogSoftmax2DSmooth_pure {context : Ctx} {rows cols : Nat}
    {logits : Val context (.tensor [rows, cols] (.real .all))} (eps : Domain.RatIn .positive)
    (hl : Pure logits) : Pure (rowLogSoftmax2DSmooth logits eps) := by
  simpa only [rowLogSoftmax2DSmooth, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted,
    Ty.total, Bool.and_true, Bool.true_and] using hl

end RePPL.NN.Activations
