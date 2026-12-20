module

public import RePPL.NN.Activations
public import RePPL.Inference.ADEV.Requests.Directional
meta import RePPL.Ch.Surface.Notation
meta import Trust.Claim

@[expose] public section

/-! # Typed `λCh` linear layers (`dotGeneral` + bias)

Defines `LinearParams inDim outDim` and `BatchedLinearParams inDim outDim` with
`Euclidean` parameter-space instances, exact `DotGeneralSpec` shape proofs for
arbitrary dimensions, and pure `linear` / `batchedLinear` forward combinators
that compile directly to bulk `Accy` contractions without literal index tables. -/

set_option autoImplicit false

namespace RePPL.NN.Linear

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Inference.ADEV.Requests.Directional
open RePPL.NN.Activations

/-- Standard 2D matrix multiplication specification `[m, k] × [k, n] → [m, n]`. -/
def matmulSpec : DotGeneralSpec :=
  { lhsBatch := [], rhsBatch := [], lhsContract := [1], rhsContract := [0] }

/-- Vector-matrix contraction `[inDim] × [inDim, outDim] → [outDim]`. -/
def vecMatSpec : DotGeneralSpec :=
  { lhsBatch := [], rhsBatch := [], lhsContract := [0], rhsContract := [0] }

/-- Matrix-vector contraction `[outDim, inDim] × [inDim] → [outDim]`. -/
def matVecSpec : DotGeneralSpec :=
  { lhsBatch := [], rhsBatch := [], lhsContract := [1], rhsContract := [0] }

/-- Batched 3D matrix multiplication `[b, m, k] × [b, k, n] → [b, m, n]`. -/
def batchedMatmulSpec : DotGeneralSpec :=
  { lhsBatch := [0], rhsBatch := [0], lhsContract := [2], rhsContract := [1] }

/-- Broadcast contraction `[batch, 1] × [1, outDim] → [batch, outDim]` for bias
expansion without literal index tables. -/
def biasBroadcastSpec : DotGeneralSpec :=
  matmulSpec

/-- Universal shape validity for `matmulSpec` across arbitrary `m k n`. -/
@[trust_claim] theorem matmulSpec_outputShape? (m k n : Nat) :
    matmulSpec.outputShape? [m, k] [k, n] = some [m, n] := by
  simp only [matmulSpec, DotGeneralSpec.outputShape?, DotGeneralSpec.validShapes,
    DotGeneralSpec.outputShape, DotGeneralSpec.matchingExtents,
    List.getElem?_cons_zero, List.getElem?_cons_succ, beq_self_eq_true, Bool.and_true]
  rfl

/-- Universal shape validity for `vecMatSpec` across arbitrary `inDim outDim`. -/
@[trust_claim] theorem vecMatSpec_outputShape? (inDim outDim : Nat) :
    vecMatSpec.outputShape? [inDim] [inDim, outDim] = some [outDim] := by
  simp only [vecMatSpec, DotGeneralSpec.outputShape?, DotGeneralSpec.validShapes,
    DotGeneralSpec.outputShape, DotGeneralSpec.matchingExtents,
    List.getElem?_cons_zero, beq_self_eq_true, Bool.and_true]
  rfl

/-- Universal shape validity for `matVecSpec` across arbitrary `outDim inDim`. -/
@[trust_claim] theorem matVecSpec_outputShape? (outDim inDim : Nat) :
    matVecSpec.outputShape? [outDim, inDim] [inDim] = some [outDim] := by
  simp only [matVecSpec, DotGeneralSpec.outputShape?, DotGeneralSpec.validShapes,
    DotGeneralSpec.outputShape, DotGeneralSpec.matchingExtents,
    List.getElem?_cons_zero, List.getElem?_cons_succ, beq_self_eq_true, Bool.and_true]
  rfl

/-- Universal shape validity for `batchedMatmulSpec` across arbitrary `b m k n`. -/
@[trust_claim] theorem batchedMatmulSpec_outputShape? (b m k n : Nat) :
    batchedMatmulSpec.outputShape? [b, m, k] [b, k, n] = some [b, m, n] := by
  simp only [batchedMatmulSpec, DotGeneralSpec.outputShape?, DotGeneralSpec.validShapes,
    DotGeneralSpec.outputShape, DotGeneralSpec.matchingExtents,
    List.getElem?_cons_zero, List.getElem?_cons_succ, beq_self_eq_true, Bool.and_true]
  rfl

/-- Parameter type `(W : ℝ^([inDim, outDim]), b : ℝ^([outDim]))` for a 1D affine
linear layer. -/
abbrev LinearParams (inDim outDim : Nat) : Ty :=
  .product (.tensor [inDim, outDim] (.real .all)) (.tensor [outDim] (.real .all))

/-- Parameter type `(W : ℝ^([inDim, outDim]), b : ℝ^([1, outDim]))` for a batched
2D affine linear layer `[batch, inDim] → [batch, outDim]`. -/
abbrev BatchedLinearParams (inDim outDim : Nat) : Ty :=
  .product (.tensor [inDim, outDim] (.real .all)) (.tensor [1, outDim] (.real .all))

/-- Euclidean coordinate space on `LinearParams inDim outDim`. -/
def LinearParams.euclidean (inDim outDim : Nat) : Euclidean (LinearParams inDim outDim) :=
  .product (.tensor [inDim, outDim] .real) (.tensor [outDim] .real)

/-- Euclidean coordinate space on `BatchedLinearParams inDim outDim`. -/
def BatchedLinearParams.euclidean (inDim outDim : Nat) :
    Euclidean (BatchedLinearParams inDim outDim) :=
  .product (.tensor [inDim, outDim] .real) (.tensor [1, outDim] .real)

/-- Zero-initialized `LinearParams inDim outDim` value in any context. -/
def LinearParams.zeros {context : Ctx} (inDim outDim : Nat) :
    Val context (LinearParams inDim outDim) :=
  ch% (⟨_ ↦ 0⟩, ⟨_ ↦ 0⟩)

/-- Zero-initialized `BatchedLinearParams inDim outDim` value in any context. -/
def BatchedLinearParams.zeros {context : Ctx} (inDim outDim : Nat) :
    Val context (BatchedLinearParams inDim outDim) :=
  ch% (⟨_ ↦ 0⟩, ⟨_ ↦ 0⟩)

/-- Apply a 1D affine linear layer `x @ W + b` to `x : ℝ^([inDim])` using
`dotGeneral` and elementwise bias addition. -/
def linear {context : Ctx} {inDim outDim : Nat}
    (params : Val context (LinearParams inDim outDim))
    (x : Val context (.tensor [inDim] (.real .all))) :
    Val context (.tensor [outDim] (.real .all)) :=
  ch%
    let p := params
    tensorAdd (dotGeneral vecMatSpec x p.1) p.2

/-- Apply a bias-free 2D batched matrix projection `x @ W : ℝ^([batch, outDim])`
via `dotGeneral`. -/
def batchedLinearNoBias {context : Ctx} {batch inDim outDim : Nat}
    (weight : Val context (.tensor [inDim, outDim] (.real .all)))
    (x : Val context (.tensor [batch, inDim] (.real .all))) :
    Val context (.tensor [batch, outDim] (.real .all)) :=
  ch% dotGeneral matmulSpec x weight

/-- Apply a batched 2D affine linear layer `x @ W + ones @ b` to
`x : ℝ^([batch, inDim])`. Bias broadcast uses `dotGeneral` on `[batch, 1] ×
[1, outDim]`, emitting zero index literal tables and unzipping cleanly to bulk
contraction adjoints. -/
def batchedLinear {context : Ctx} {batch inDim outDim : Nat}
    (params : Val context (BatchedLinearParams inDim outDim))
    (x : Val context (.tensor [batch, inDim] (.real .all))) :
    Val context (.tensor [batch, outDim] (.real .all)) :=
  ch%
    let p := params
    tensorAdd
      (dotGeneral matmulSpec x p.1)
      (dotGeneral biasBroadcastSpec (⟨_ ↦ (1 : ℝ)⟩ : ℝ^([batch, 1])) p.2)

/-- Purity of `linear`. -/
@[trust_claim] theorem linear_pure {context : Ctx} {inDim outDim : Nat}
    {params : Val context (LinearParams inDim outDim)}
    {x : Val context (.tensor [inDim] (.real .all))}
    (hp : Pure params) (hx : Pure x) : Pure (linear params x) := by
  refine letVal_pure hp (tensorAdd_pure ?_ ?_)
  · simp only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename, hx,
      Ty.total, Bool.and_true]
  · rfl

/-- Purity of `batchedLinearNoBias`. -/
@[trust_claim] theorem batchedLinearNoBias_pure {context : Ctx} {batch inDim outDim : Nat}
    {weight : Val context (.tensor [inDim, outDim] (.real .all))}
    {x : Val context (.tensor [batch, inDim] (.real .all))}
    (hw : Pure weight) (hx : Pure x) : Pure (batchedLinearNoBias weight x) := by
  simp only [batchedLinearNoBias, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, hw, hx, Bool.and_true]

/-- Purity of `batchedLinear`. -/
@[trust_claim] theorem batchedLinear_pure {context : Ctx} {batch inDim outDim : Nat}
    {params : Val context (BatchedLinearParams inDim outDim)}
    {x : Val context (.tensor [batch, inDim] (.real .all))}
    (hp : Pure params) (hx : Pure x) : Pure (batchedLinear params x) := by
  refine letVal_pure hp (tensorAdd_pure ?_ ?_)
  · simp only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename, hx,
      Ty.total, Bool.and_true]
  · simp only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Ty.total, Bool.and_true]

end RePPL.NN.Linear
