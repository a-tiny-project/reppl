module

import RePPL.Ch.Syntax.EvalSimp
public import RePPL.NN.Norm
public import RePPL.Ch.Surface.Derived.Recompute
meta import RePPL.Ch.Surface.Notation
meta import Trust.Claim

@[expose] public section

/-! # Scaled dot-product attention, causal self-attention, and multi-head `TransformerBlock`

Builds scaled dot-product `attention` (`dotGeneral Q K^T -> scale -> softmax ->
dotGeneral P V`) and autoregressive `causalAttention` wrapped in `recompute` so
`[B, H, S, S]` attention matrices stay off the forward `Unzip` primal tape with
single use `1` on both `scores` and `P` (preserving `Accy` `flash.zig` forward
FlashAttention fusion), together with bidirectional and causal pre-norm
multi-head `TransformerBlock` combinators, exact zero-future-leakage causality,
and compositional zero-`sorry` `ValueSplit` witnesses. -/

set_option autoImplicit false

namespace RePPL.NN.Attention

open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Space
open RePPL.Ch.Surface.Derived.Recompute
open RePPL.Inference.ADEV.Requests.Directional
open RePPL.Inference.ADEV.Reverse.Interface
open RePPL.Inference.ADEV.Reverse.Staging
open RePPL.Inference.ADEV.Reverse.Unzip
open RePPL.NN.Activations RePPL.NN.Linear RePPL.NN.Norm

/-- Batched `Q @ K^T`: `[B, H, S, D] × [B, H, S, D] → [B, H, S, S]`. -/
def qk4DSpec : DotGeneralSpec :=
  { lhsBatch := [0, 1], rhsBatch := [0, 1], lhsContract := [3], rhsContract := [3] }

/-- Batched row-sum broadcast `[B, H, S, S] × [B, H, S, S] → [B, H, S, S]`. -/
def rowSum4DSpec : DotGeneralSpec :=
  { lhsBatch := [0, 1], rhsBatch := [0, 1], lhsContract := [3], rhsContract := [2] }

/-- Batched `P @ V`: `[B, H, S, S] × [B, H, S, D] → [B, H, S, D]`. -/
def pv4DSpec : DotGeneralSpec :=
  { lhsBatch := [0, 1], rhsBatch := [0, 1], lhsContract := [3], rhsContract := [2] }

/-- Outer-product broadcast `[B, H] × [S, S] → [B, H, S, S]` for causal attention masks. -/
def broadcastMask4DSpec : DotGeneralSpec :=
  { lhsBatch := [], rhsBatch := [], lhsContract := [], rhsContract := [] }

/-- Sequence-to-multihead projection `[B, S, D_model] × [D_model, H, D_head] → [B, S, H, D_head]`. -/
def qkvProjSpec : DotGeneralSpec :=
  { lhsBatch := [], rhsBatch := [], lhsContract := [2], rhsContract := [0] }

/-- Multi-head `Q @ K^T` from `[B, S, H, D] × [B, S, H, D] → [B, H, S, S]`. -/
def qkBshdSpec : DotGeneralSpec :=
  { lhsBatch := [0, 2], rhsBatch := [0, 2], lhsContract := [3], rhsContract := [3] }

/-- Multi-head `P @ V` from `[B, H, S, S] × [B, S, H, D] → [B, H, S, D]`. -/
def pvBshdSpec : DotGeneralSpec :=
  { lhsBatch := [0, 1], rhsBatch := [0, 2], lhsContract := [3], rhsContract := [1] }

/-- Multi-head output projection `[B, H, S, D] × [H, D, D_model] → [B, S, D_model]`. -/
def outProjSpec : DotGeneralSpec :=
  { lhsBatch := [], rhsBatch := [], lhsContract := [1, 3], rhsContract := [0, 1] }

/-- 3D sequence linear projection `[B, S, inDim] × [inDim, outDim] → [B, S, outDim]`. -/
def seqLinearSpec : DotGeneralSpec :=
  { lhsBatch := [], rhsBatch := [], lhsContract := [2], rhsContract := [0] }

@[trust_claim] theorem qk4DSpec_outputShape? (b h s d : Nat) :
    qk4DSpec.outputShape? [b, h, s, d] [b, h, s, d] = some [b, h, s, s] := by
  simp only [qk4DSpec, DotGeneralSpec.outputShape?, DotGeneralSpec.validShapes,
    DotGeneralSpec.outputShape, DotGeneralSpec.matchingExtents,
    List.getElem?_cons_zero, List.getElem?_cons_succ, beq_self_eq_true, Bool.and_true]
  rfl

@[trust_claim] theorem rowSum4DSpec_outputShape? (b h s : Nat) :
    rowSum4DSpec.outputShape? [b, h, s, s] [b, h, s, s] = some [b, h, s, s] := by
  simp only [rowSum4DSpec, DotGeneralSpec.outputShape?, DotGeneralSpec.validShapes,
    DotGeneralSpec.outputShape, DotGeneralSpec.matchingExtents,
    List.getElem?_cons_zero, List.getElem?_cons_succ, beq_self_eq_true, Bool.and_true]
  rfl

@[trust_claim] theorem pv4DSpec_outputShape? (b h s d : Nat) :
    pv4DSpec.outputShape? [b, h, s, s] [b, h, s, d] = some [b, h, s, d] := by
  simp only [pv4DSpec, DotGeneralSpec.outputShape?, DotGeneralSpec.validShapes,
    DotGeneralSpec.outputShape, DotGeneralSpec.matchingExtents,
    List.getElem?_cons_zero, List.getElem?_cons_succ, beq_self_eq_true, Bool.and_true]
  rfl

@[trust_claim] theorem broadcastMask4DSpec_outputShape? (b h s : Nat) :
    broadcastMask4DSpec.outputShape? [b, h] [s, s] = some [b, h, s, s] := by
  simp only [broadcastMask4DSpec, DotGeneralSpec.outputShape?, DotGeneralSpec.validShapes,
    DotGeneralSpec.outputShape, DotGeneralSpec.matchingExtents, Bool.and_true]
  rfl

@[trust_claim] theorem qkvProjSpec_outputShape? (b s dModel h dHead : Nat) :
    qkvProjSpec.outputShape? [b, s, dModel] [dModel, h, dHead] = some [b, s, h, dHead] := by
  simp only [qkvProjSpec, DotGeneralSpec.outputShape?, DotGeneralSpec.validShapes,
    DotGeneralSpec.outputShape, DotGeneralSpec.matchingExtents,
    List.getElem?_cons_zero, List.getElem?_cons_succ, beq_self_eq_true, Bool.and_true]
  rfl

@[trust_claim] theorem qkBshdSpec_outputShape? (b s h d : Nat) :
    qkBshdSpec.outputShape? [b, s, h, d] [b, s, h, d] = some [b, h, s, s] := by
  simp only [qkBshdSpec, DotGeneralSpec.outputShape?, DotGeneralSpec.validShapes,
    DotGeneralSpec.outputShape, DotGeneralSpec.matchingExtents,
    List.getElem?_cons_zero, List.getElem?_cons_succ, beq_self_eq_true, Bool.and_true]
  rfl

@[trust_claim] theorem pvBshdSpec_outputShape? (b s h d : Nat) :
    pvBshdSpec.outputShape? [b, h, s, s] [b, s, h, d] = some [b, h, s, d] := by
  simp only [pvBshdSpec, DotGeneralSpec.outputShape?, DotGeneralSpec.validShapes,
    DotGeneralSpec.outputShape, DotGeneralSpec.matchingExtents,
    List.getElem?_cons_zero, List.getElem?_cons_succ, beq_self_eq_true, Bool.and_true]
  rfl

@[trust_claim] theorem outProjSpec_outputShape? (b h s d dModel : Nat) :
    outProjSpec.outputShape? [b, h, s, d] [h, d, dModel] = some [b, s, dModel] := by
  simp only [outProjSpec, DotGeneralSpec.outputShape?, DotGeneralSpec.validShapes,
    DotGeneralSpec.outputShape, DotGeneralSpec.matchingExtents,
    List.getElem?_cons_zero, List.getElem?_cons_succ, beq_self_eq_true, Bool.and_true]
  rfl

@[trust_claim] theorem seqLinearSpec_outputShape? (b s inDim outDim : Nat) :
    seqLinearSpec.outputShape? [b, s, inDim] [inDim, outDim] = some [b, s, outDim] := by
  simp only [seqLinearSpec, DotGeneralSpec.outputShape?, DotGeneralSpec.validShapes,
    DotGeneralSpec.outputShape, DotGeneralSpec.matchingExtents,
    List.getElem?_cons_zero, List.getElem?_cons_succ, beq_self_eq_true, Bool.and_true]
  rfl

/-- Lower-triangular nonnegative causal mask data `M[q, k] = 1` when `k ≤ q` and
`0` when `k > q`. -/
def causalMask2DData (s : Nat) : Shape.Curried [s, s] (Domain.RatIn .nonneg) :=
  fun q k => if k.val ≤ q.val then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- Lower-triangular causal mask literal `ℝ≥0^([s, s])` for static sequence length `s`.
For large sequence lengths (`s ≥ 27`), pass a runtime `mask : ℝ≥0^([s, s])`
input tensor to `causalAttention` / `causalTransformerBlock` to keep literal
table counts at zero. -/
def causalMask2D {context : Ctx} (s : Nat) : Val context (.tensor [s, s] (.real .nonneg)) :=
  ch% (causalMask2DData s : ℝ≥0^([s, s]))

/-- Exact positive scalar `1 / sqrt(max(headDim, 1)) : ℝ` in `λCh`. -/
def invSqrtHeadDim {context : Ctx} (headDim : Nat) : Val context (.real .all) :=
  let dRat : Domain.RatIn .positive :=
    ⟨if headDim = 0 then 1 else (headDim : Rat), by
      show decide (0 < if headDim = 0 then (1 : Rat) else (headDim : Rat)) = true
      apply decide_eq_true
      split
      · decide
      · next hNe => exact Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hNe)⟩
  ch% (1 : ℝ) / sqrt dRat

/-- Row-wise 4D softmax reading `scores : [B, H, S, S]` exactly once, emitting
exp -> `dotGeneral` row-sum -> positive-guarded division. -/
def attnRowSoftmax4D {context : Ctx} {b h s : Nat}
    (scores : Val context (.tensor [b, h, s, s] (.real .all)))
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩) :
    Val context (.tensor [b, h, s, s] (.real .all)) :=
  ch%
    let exps : ℝ≥0^([b, h, s, s]) := ⟨i ↦ toNNReal (exp scores[i] : ℝ>0)⟩
    let rowSums := dotGeneral rowSum4DSpec exps (⟨_ ↦ (1 : ℝ≥0)⟩ : ℝ≥0^([b, h, s, s]))
    ⟨i ↦ toReal exps[i] / (eps + rowSums[i])⟩

/-- Row-wise causal 4D softmax masking future positions `k > q` to exact `0`
before and after `exp` so neither forward weights nor reverse-mode gradients
leak from future tokens and `scores` remains single-use (`1`). -/
def causalAttnRowSoftmax4D {context : Ctx} {b h s : Nat}
    (scores : Val context (.tensor [b, h, s, s] (.real .all)))
    (mask : Val context (.tensor [s, s] (.real .nonneg)) := causalMask2D s)
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩) :
    Val context (.tensor [b, h, s, s] (.real .all)) :=
  ch%
    let mask4D := dotGeneral broadcastMask4DSpec (⟨_ ↦ (1 : ℝ≥0)⟩ : ℝ≥0^([b, h])) mask
    let exps : ℝ≥0^([b, h, s, s]) :=
      ⟨i ↦ mask4D[i] * toNNReal (exp (toReal mask4D[i] * scores[i]) : ℝ>0)⟩
    let rowSums := dotGeneral rowSum4DSpec exps (⟨_ ↦ (1 : ℝ≥0)⟩ : ℝ≥0^([b, h, s, s]))
    ⟨i ↦ toReal exps[i] / (eps + rowSums[i])⟩

/-- Inner body under `let P := softmax(scores)` consuming `P` exactly once in
`dotGeneral P V`. -/
def attn4DPBody {context : Ctx} {b h s d : Nat}
    (v : Val context (.tensor [b, h, s, d] (.real .all))) :
    Val (.tensor [b, h, s, s] (.real .all) :: .tensor [b, h, s, s] (.real .all) :: context)
      (.tensor [b, h, s, d] (.real .all)) :=
  ch% _, p ⊢ dotGeneral pv4DSpec p v

/-- Inner body under `let scores := scale * (Q @ K^T)` consuming `scores`
exactly once in `attnRowSoftmax4D` and `P` exactly once in `attn4DPBody`. -/
def attn4DScoresBody {context : Ctx} {b h s d : Nat}
    (v : Val context (.tensor [b, h, s, d] (.real .all)))
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩) :
    Val (.tensor [b, h, s, s] (.real .all) :: context) (.tensor [b, h, s, d] (.real .all)) :=
  ch% scores ⊢
    let p := attnRowSoftmax4D scores eps
    dotGeneral pv4DSpec p v

/-- Unwrapped scaled dot-product attention over `[B, H, S, D]` inputs `Q, K, V`:
`let scores := (1/sqrt D) * (Q @ K^T); let P := softmax(scores); P @ V`. -/
def attentionCore {context : Ctx} {b h s d : Nat}
    (q k v : Val context (.tensor [b, h, s, d] (.real .all)))
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩) :
    Val context (.tensor [b, h, s, d] (.real .all)) :=
  ch%
    let scores := tensorScale (invSqrtHeadDim d) (dotGeneral qk4DSpec q k)
    let p := attnRowSoftmax4D scores eps
    dotGeneral pv4DSpec p v

/-- Checkpointed scaled dot-product attention `recompute (attentionCore Q K V)`
keeping `[B, H, S, S]` attention matrices off the forward `Unzip` primal tape
while keeping both `scores` and `P` single-use (`1`) for FlashAttention fusion. -/
def attention {context : Ctx} {b h s d : Nat}
    (q k v : Val context (.tensor [b, h, s, d] (.real .all)))
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩) :
    Val context (.tensor [b, h, s, d] (.real .all)) :=
  ch% recompute (attentionCore q k v eps)

/-- Inner causal scores body under `let scores := scale * (Q @ K^T)` consuming
`scores` and `P` each exactly once. -/
def causalAttn4DScoresBody {context : Ctx} {b h s d : Nat}
    (v : Val context (.tensor [b, h, s, d] (.real .all)))
    (mask : Val context (.tensor [s, s] (.real .nonneg)) := causalMask2D s)
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩) :
    Val (.tensor [b, h, s, s] (.real .all) :: context) (.tensor [b, h, s, d] (.real .all)) :=
  ch% scores ⊢
    let p := causalAttnRowSoftmax4D scores mask eps
    dotGeneral pv4DSpec p v

/-- Unwrapped causal scaled dot-product attention over `[B, H, S, D]` inputs `Q, K, V`. -/
def causalAttentionCore {context : Ctx} {b h s d : Nat}
    (q k v : Val context (.tensor [b, h, s, d] (.real .all)))
    (mask : Val context (.tensor [s, s] (.real .nonneg)) := causalMask2D s)
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩) :
    Val context (.tensor [b, h, s, d] (.real .all)) :=
  ch%
    let scores := tensorScale (invSqrtHeadDim d) (dotGeneral qk4DSpec q k)
    let p := causalAttnRowSoftmax4D scores mask eps
    dotGeneral pv4DSpec p v

/-- Checkpointed autoregressive causal scaled dot-product attention over
`[B, H, S, D]` inputs `Q, K, V` with zero future leakage and `[B, H, S, S]` kept
off the forward primal tape. -/
def causalAttention {context : Ctx} {b h s d : Nat}
    (q k v : Val context (.tensor [b, h, s, d] (.real .all)))
    (mask : Val context (.tensor [s, s] (.real .nonneg)) := causalMask2D s)
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩) :
    Val context (.tensor [b, h, s, d] (.real .all)) :=
  ch% recompute (causalAttentionCore q k v mask eps)

/-- Inner body under `let P := softmax(scores)` for `[B, S, H, D]` QKV inputs. -/
def attentionBshdPBody {context : Ctx} {b s h d : Nat}
    (v : Val context (.tensor [b, s, h, d] (.real .all))) :
    Val (.tensor [b, h, s, s] (.real .all) :: .tensor [b, h, s, s] (.real .all) :: context)
      (.tensor [b, h, s, d] (.real .all)) :=
  ch% _, p ⊢ dotGeneral pvBshdSpec p v

/-- Inner scores body for `[B, S, H, D]` multi-head attention (single-use `scores` and `P`). -/
def attentionBshdScoresBody {context : Ctx} {b s h d : Nat}
    (v : Val context (.tensor [b, s, h, d] (.real .all)))
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩) :
    Val (.tensor [b, h, s, s] (.real .all) :: context) (.tensor [b, h, s, d] (.real .all)) :=
  ch% scores ⊢
    let p := attnRowSoftmax4D scores eps
    dotGeneral pvBshdSpec p v

/-- Unwrapped `[B, S, H, D]` multi-head scaled dot-product attention core. -/
def attentionBshdCore {context : Ctx} {b s h d : Nat}
    (q k v : Val context (.tensor [b, s, h, d] (.real .all)))
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩) :
    Val context (.tensor [b, h, s, d] (.real .all)) :=
  ch%
    let scores := tensorScale (invSqrtHeadDim d) (dotGeneral qkBshdSpec q k)
    let p := attnRowSoftmax4D scores eps
    dotGeneral pvBshdSpec p v

/-- Checkpointed `[B, S, H, D]` multi-head scaled dot-product attention. -/
def attentionBshd {context : Ctx} {b s h d : Nat}
    (q k v : Val context (.tensor [b, s, h, d] (.real .all)))
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩) :
    Val context (.tensor [b, h, s, d] (.real .all)) :=
  ch% recompute (attentionBshdCore q k v eps)

/-- Inner causal scores body for `[B, S, H, D]` multi-head attention. -/
def causalAttentionBshdScoresBody {context : Ctx} {b s h d : Nat}
    (v : Val context (.tensor [b, s, h, d] (.real .all)))
    (mask : Val context (.tensor [s, s] (.real .nonneg)) := causalMask2D s)
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩) :
    Val (.tensor [b, h, s, s] (.real .all) :: context) (.tensor [b, h, s, d] (.real .all)) :=
  ch% scores ⊢
    let p := causalAttnRowSoftmax4D scores mask eps
    dotGeneral pvBshdSpec p v

/-- Unwrapped `[B, S, H, D]` multi-head causal scaled dot-product attention core. -/
def causalAttentionBshdCore {context : Ctx} {b s h d : Nat}
    (q k v : Val context (.tensor [b, s, h, d] (.real .all)))
    (mask : Val context (.tensor [s, s] (.real .nonneg)) := causalMask2D s)
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩) :
    Val context (.tensor [b, h, s, d] (.real .all)) :=
  ch%
    let scores := tensorScale (invSqrtHeadDim d) (dotGeneral qkBshdSpec q k)
    let p := causalAttnRowSoftmax4D scores mask eps
    dotGeneral pvBshdSpec p v

/-- Checkpointed `[B, S, H, D]` multi-head causal scaled dot-product attention. -/
def causalAttentionBshd {context : Ctx} {b s h d : Nat}
    (q k v : Val context (.tensor [b, s, h, d] (.real .all)))
    (mask : Val context (.tensor [s, s] (.real .nonneg)) := causalMask2D s)
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩) :
    Val context (.tensor [b, h, s, d] (.real .all)) :=
  ch% recompute (causalAttentionBshdCore q k v mask eps)

/-- Parameter type for the QKV + output projections of a multi-head attention
sublayer: `(Wq, (Wk, (Wv, Wo)))`. -/
abbrev MultiHeadProjParams (dModel numHeads headDim : Nat) : Ty :=
  .product (.tensor [dModel, numHeads, headDim] (.real .all))
    (.product (.tensor [dModel, numHeads, headDim] (.real .all))
      (.product (.tensor [dModel, numHeads, headDim] (.real .all))
        (.tensor [numHeads, headDim, dModel] (.real .all))))

/-- Euclidean structure on `MultiHeadProjParams`. -/
def MultiHeadProjParams.euclidean (dModel numHeads headDim : Nat) :
    Euclidean (MultiHeadProjParams dModel numHeads headDim) :=
  .product (.tensor [dModel, numHeads, headDim] .real)
    (.product (.tensor [dModel, numHeads, headDim] .real)
      (.product (.tensor [dModel, numHeads, headDim] .real)
        (.tensor [numHeads, headDim, dModel] .real)))

/-- Parameter type for the 3D sequence MLP sublayer `(W1, b1), (W2, b2)`. -/
abbrev SeqMLPParams (dModel mlpHidden : Nat) : Ty :=
  .product (BatchedLinearParams dModel mlpHidden) (BatchedLinearParams mlpHidden dModel)

/-- Euclidean structure on `SeqMLPParams`. -/
def SeqMLPParams.euclidean (dModel mlpHidden : Nat) :
    Euclidean (SeqMLPParams dModel mlpHidden) :=
  .product (BatchedLinearParams.euclidean dModel mlpHidden)
    (BatchedLinearParams.euclidean mlpHidden dModel)

/-- Full parameter type for a pre-norm multi-head `TransformerBlock`:
`((norm1, attnProj), (norm2, mlp))`. -/
abbrev TransformerBlockParams (dModel numHeads headDim mlpHidden : Nat) : Ty :=
  .product
    (.product (BatchedRMSNormParams dModel) (MultiHeadProjParams dModel numHeads headDim))
    (.product (BatchedRMSNormParams dModel) (SeqMLPParams dModel mlpHidden))

/-- Euclidean structure on `TransformerBlockParams`. -/
def TransformerBlockParams.euclidean (dModel numHeads headDim mlpHidden : Nat) :
    Euclidean (TransformerBlockParams dModel numHeads headDim mlpHidden) :=
  .product
    (.product (BatchedRMSNormParams.euclidean dModel)
      (MultiHeadProjParams.euclidean dModel numHeads headDim))
    (.product (BatchedRMSNormParams.euclidean dModel)
      (SeqMLPParams.euclidean dModel mlpHidden))

/-- 3D sequence affine linear layer `[B, S, inDim] → [B, S, outDim]` via
`dotGeneral` without index literal tables. -/
def seqLinear3D {context : Ctx} {b s inDim outDim : Nat}
    (params : Val context (BatchedLinearParams inDim outDim))
    (x : Val context (.tensor [b, s, inDim] (.real .all))) :
    Val context (.tensor [b, s, outDim] (.real .all)) :=
  ch%
    let p := params
    tensorAdd
      (dotGeneral seqLinearSpec x p.1)
      (dotGeneral broadcast3DSpec (⟨_ ↦ (1 : ℝ)⟩ : ℝ^([b, s, 1])) p.2)

/-- 3D sequence 2-layer MLP sublayer `W2(tanh(W1(x)))` over `[B, S, D_model]`. -/
def seqMlp3D {context : Ctx} {b s dModel mlpHidden : Nat}
    (params : Val context (SeqMLPParams dModel mlpHidden))
    (x : Val context (.tensor [b, s, dModel] (.real .all))) :
    Val context (.tensor [b, s, dModel] (.real .all)) :=
  ch%
    let p := params
    let hidden := Activations.tanh (seqLinear3D p.1 x)
    seqLinear3D p.2 hidden

/-- Pre-norm multi-head attention sublayer body given `xNorm : [B, S, D_model]`
and `proj : MultiHeadProjParams`. Wraps scaled dot-product attention in
`recompute` so `[B, H, S, S]` attention matrices stay off the forward primal tape. -/
def multiHeadAttentionSublayer {context : Ctx} {b s dModel numHeads headDim : Nat}
    (proj : Val context (MultiHeadProjParams dModel numHeads headDim))
    (xNorm : Val context (.tensor [b, s, dModel] (.real .all)))
    (attnEps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩) :
    Val context (.tensor [b, s, dModel] (.real .all)) :=
  ch%
    let p := proj
    let xn := xNorm
    let q := dotGeneral qkvProjSpec xn p.1
    let k := dotGeneral qkvProjSpec xn p.2.1
    let v := dotGeneral qkvProjSpec xn p.2.2.1
    let attn := attentionBshd q k v attnEps
    dotGeneral outProjSpec attn p.2.2.2

/-- Pre-norm causal multi-head attention sublayer body given `xNorm : [B, S, D_model]`,
`proj : MultiHeadProjParams`, and lower-triangular `mask : ℝ≥0^([S, S])`. -/
def causalMultiHeadAttentionSublayer {context : Ctx} {b s dModel numHeads headDim : Nat}
    (proj : Val context (MultiHeadProjParams dModel numHeads headDim))
    (xNorm : Val context (.tensor [b, s, dModel] (.real .all)))
    (mask : Val context (.tensor [s, s] (.real .nonneg)) := causalMask2D s)
    (attnEps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩) :
    Val context (.tensor [b, s, dModel] (.real .all)) :=
  ch%
    let m := mask
    let p := proj
    let xn := xNorm
    let q := dotGeneral qkvProjSpec xn p.1
    let k := dotGeneral qkvProjSpec xn p.2.1
    let v := dotGeneral qkvProjSpec xn p.2.2.1
    let attn := causalAttentionBshd q k v m attnEps
    dotGeneral outProjSpec attn p.2.2.2

/-- Full pre-norm multi-head `TransformerBlock` over `[B, S, D_model]`:
`RMSNorm -> QKV Linear -> recompute(dotGeneral Q K^T -> scale -> softmax ->
dotGeneral P V) -> out Linear -> residual -> RMSNorm -> MLP -> residual`. -/
def transformerBlock {context : Ctx} {b s dModel numHeads headDim mlpHidden : Nat}
    (params : Val context (TransformerBlockParams dModel numHeads headDim mlpHidden))
    (x : Val context (.tensor [b, s, dModel] (.real .all)))
    (normEps : Domain.RatIn .positive := defaultEps)
    (attnEps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩) :
    Val context (.tensor [b, s, dModel] (.real .all)) :=
  ch%
    let p := params
    let xv := x
    let hNorm1 := rmsNorm3D p.1.1 xv normEps
    let h1 := tensorAdd xv (multiHeadAttentionSublayer p.1.2 hNorm1 attnEps)
    let hNorm2 := rmsNorm3D p.2.1 h1 normEps
    tensorAdd h1 (seqMlp3D p.2.2 hNorm2)

/-- Full pre-norm autoregressive causal multi-head `TransformerBlock` over `[B, S, D_model]`
accepting either the static `causalMask2D s` literal or a runtime `mask : ℝ≥0^([s, s])`
input tensor. -/
def causalTransformerBlock {context : Ctx} {b s dModel numHeads headDim mlpHidden : Nat}
    (params : Val context (TransformerBlockParams dModel numHeads headDim mlpHidden))
    (x : Val context (.tensor [b, s, dModel] (.real .all)))
    (mask : Val context (.tensor [s, s] (.real .nonneg)) := causalMask2D s)
    (normEps : Domain.RatIn .positive := defaultEps)
    (attnEps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩) :
    Val context (.tensor [b, s, dModel] (.real .all)) :=
  ch%
    let m := mask
    let p := params
    let xv := x
    let hNorm1 := rmsNorm3D p.1.1 xv normEps
    let h1 := tensorAdd xv (causalMultiHeadAttentionSublayer p.1.2 hNorm1 m attnEps)
    let hNorm2 := rmsNorm3D p.2.1 h1 normEps
    tensorAdd h1 (seqMlp3D p.2.2 hNorm2)

/-! ### Purity theorems -/

@[trust_claim] theorem causalMask2D_pure {context : Ctx} (s : Nat) :
    Pure (causalMask2D (context := context) s) :=
  rfl

@[trust_claim] theorem attnRowSoftmax4D_pure {context : Ctx} {b h s : Nat}
    {scores : Val context (.tensor [b, h, s, s] (.real .all))}
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩)
    (hs : Pure scores) : Pure (attnRowSoftmax4D scores eps) := by
  simpa only [attnRowSoftmax4D, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted,
    Phrase.weaken, Phrase.admitted_rename, Ty.total, Bool.and_true, Bool.true_and] using hs

@[trust_claim] theorem causalAttnRowSoftmax4D_pure {context : Ctx} {b h s : Nat}
    {scores : Val context (.tensor [b, h, s, s] (.real .all))}
    {mask : Val context (.tensor [s, s] (.real .nonneg))}
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩)
    (hs : Pure scores) (hm : Pure mask) :
    Pure (causalAttnRowSoftmax4D scores mask eps) := by
  simp only [causalAttnRowSoftmax4D, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted,
    Phrase.admitted_rename, Ty.total, hs, hm, Bool.and_true]

@[trust_claim] theorem attentionCore_pure {context : Ctx} {b h s d : Nat}
    {q k v : Val context (.tensor [b, h, s, d] (.real .all))}
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩)
    (hq : Pure q) (hk : Pure k) (hv : Pure v) :
    Pure (attentionCore q k v eps) := by
  have hvW : Pure (v.rename (Renaming.skip (.tensor [b, h, s, s] (.real .all))
      (Renaming.weaken (.tensor [b, h, s, s] (.real .all))))) := by
    simpa only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted_rename] using hv
  refine letVal_pure ?_ (letVal_pure (attnRowSoftmax4D_pure eps rfl) ?_)
  · simp only [tensorScale, invSqrtHeadDim, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted,
      Phrase.weaken, Phrase.admitted_rename, Ty.total, hq, hk, Bool.and_true]
  · simp only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Ty.total, hvW, Bool.and_true]

@[trust_claim] theorem attention_pure {context : Ctx} {b h s d : Nat}
    {q k v : Val context (.tensor [b, h, s, d] (.real .all))}
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩)
    (hq : Pure q) (hk : Pure k) (hv : Pure v) :
    Pure (attention q k v eps) :=
  recompute_pure (attentionCore_pure eps hq hk hv)

@[trust_claim] theorem causalAttentionCore_pure {context : Ctx} {b h s d : Nat}
    {q k v : Val context (.tensor [b, h, s, d] (.real .all))}
    {mask : Val context (.tensor [s, s] (.real .nonneg))}
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩)
    (hq : Pure q) (hk : Pure k) (hv : Pure v) (hm : Pure mask) :
    Pure (causalAttentionCore q k v mask eps) := by
  have hmW : Pure (mask.weaken (.tensor [b, h, s, s] (.real .all))) := by
    simpa only [RePPL.Ch.Syntax.Core.Pure, Phrase.weaken, Phrase.admitted_rename] using hm
  have hvW : Pure (v.rename (Renaming.skip (.tensor [b, h, s, s] (.real .all))
      (Renaming.weaken (.tensor [b, h, s, s] (.real .all))))) := by
    simpa only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted_rename] using hv
  refine letVal_pure ?_ (letVal_pure (causalAttnRowSoftmax4D_pure eps rfl hmW) ?_)
  · simp only [tensorScale, invSqrtHeadDim, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted,
      Phrase.weaken, Phrase.admitted_rename, Ty.total, hq, hk, Bool.and_true]
  · simp only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Ty.total, hvW, Bool.and_true]

@[trust_claim] theorem causalAttention_pure {context : Ctx} {b h s d : Nat}
    {q k v : Val context (.tensor [b, h, s, d] (.real .all))}
    {mask : Val context (.tensor [s, s] (.real .nonneg))}
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩)
    (hq : Pure q) (hk : Pure k) (hv : Pure v) (hm : Pure mask) :
    Pure (causalAttention q k v mask eps) :=
  recompute_pure (causalAttentionCore_pure eps hq hk hv hm)

@[trust_claim] theorem attentionBshdCore_pure {context : Ctx} {b s h d : Nat}
    {q k v : Val context (.tensor [b, s, h, d] (.real .all))}
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩)
    (hq : Pure q) (hk : Pure k) (hv : Pure v) :
    Pure (attentionBshdCore q k v eps) := by
  have hvW : Pure (v.rename (Renaming.skip (.tensor [b, h, s, s] (.real .all))
      (Renaming.weaken (.tensor [b, h, s, s] (.real .all))))) := by
    simpa only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted_rename] using hv
  refine letVal_pure ?_ (letVal_pure (attnRowSoftmax4D_pure eps rfl) ?_)
  · simp only [tensorScale, invSqrtHeadDim, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted,
      Phrase.weaken, Phrase.admitted_rename, Ty.total, hq, hk, Bool.and_true]
  · simp only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Ty.total, hvW, Bool.and_true]

@[trust_claim] theorem attentionBshd_pure {context : Ctx} {b s h d : Nat}
    {q k v : Val context (.tensor [b, s, h, d] (.real .all))}
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩)
    (hq : Pure q) (hk : Pure k) (hv : Pure v) :
    Pure (attentionBshd q k v eps) :=
  recompute_pure (attentionBshdCore_pure eps hq hk hv)

@[trust_claim] theorem causalAttentionBshdCore_pure {context : Ctx} {b s h d : Nat}
    {q k v : Val context (.tensor [b, s, h, d] (.real .all))}
    {mask : Val context (.tensor [s, s] (.real .nonneg))}
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩)
    (hq : Pure q) (hk : Pure k) (hv : Pure v) (hm : Pure mask) :
    Pure (causalAttentionBshdCore q k v mask eps) := by
  have hmW : Pure (mask.weaken (.tensor [b, h, s, s] (.real .all))) := by
    simpa only [RePPL.Ch.Syntax.Core.Pure, Phrase.weaken, Phrase.admitted_rename] using hm
  have hvW : Pure (v.rename (Renaming.skip (.tensor [b, h, s, s] (.real .all))
      (Renaming.weaken (.tensor [b, h, s, s] (.real .all))))) := by
    simpa only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted_rename] using hv
  refine letVal_pure ?_ (letVal_pure (causalAttnRowSoftmax4D_pure eps rfl hmW) ?_)
  · simp only [tensorScale, invSqrtHeadDim, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted,
      Phrase.weaken, Phrase.admitted_rename, Ty.total, hq, hk, Bool.and_true]
  · simp only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Ty.total, hvW, Bool.and_true]

@[trust_claim] theorem causalAttentionBshd_pure {context : Ctx} {b s h d : Nat}
    {q k v : Val context (.tensor [b, s, h, d] (.real .all))}
    {mask : Val context (.tensor [s, s] (.real .nonneg))}
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩)
    (hq : Pure q) (hk : Pure k) (hv : Pure v) (hm : Pure mask) :
    Pure (causalAttentionBshd q k v mask eps) :=
  recompute_pure (causalAttentionBshdCore_pure eps hq hk hv hm)

@[trust_claim] theorem seqLinear3D_pure {context : Ctx} {b s inDim outDim : Nat}
    {params : Val context (BatchedLinearParams inDim outDim)}
    {x : Val context (.tensor [b, s, inDim] (.real .all))}
    (hp : Pure params) (hx : Pure x) : Pure (seqLinear3D params x) := by
  refine letVal_pure hp (tensorAdd_pure ?_ ?_)
  · simp only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename, hx,
      Ty.total, Bool.and_true]
  · simp only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Ty.total, Bool.and_true]

@[trust_claim] theorem seqMlp3D_pure {context : Ctx} {b s dModel mlpHidden : Nat}
    {params : Val context (SeqMLPParams dModel mlpHidden)}
    {x : Val context (.tensor [b, s, dModel] (.real .all))}
    (hp : Pure params) (hx : Pure x) : Pure (seqMlp3D params x) := by
  have hxW : Pure (x.weaken (SeqMLPParams dModel mlpHidden)) := by
    simpa only [RePPL.Ch.Syntax.Core.Pure, Phrase.weaken, Phrase.admitted_rename] using hx
  refine letVal_pure hp (letVal_pure (tanh_pure (seqLinear3D_pure rfl hxW))
    (seqLinear3D_pure rfl rfl))

@[trust_claim] theorem multiHeadAttentionSublayer_pure {context : Ctx}
    {b s dModel numHeads headDim : Nat}
    {proj : Val context (MultiHeadProjParams dModel numHeads headDim)}
    {xNorm : Val context (.tensor [b, s, dModel] (.real .all))}
    (attnEps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩)
    (hp : Pure proj) (hx : Pure xNorm) :
    Pure (multiHeadAttentionSublayer proj xNorm attnEps) := by
  have hxW : Pure (xNorm.weaken (MultiHeadProjParams dModel numHeads headDim)) := by
    simpa only [RePPL.Ch.Syntax.Core.Pure, Phrase.weaken, Phrase.admitted_rename] using hx
  refine letVal_pure hp (letVal_pure hxW (letVal_pure rfl (letVal_pure rfl (letVal_pure rfl
    (letVal_pure (attentionBshd_pure attnEps rfl rfl rfl) rfl)))))

@[trust_claim] theorem causalMultiHeadAttentionSublayer_pure {context : Ctx}
    {b s dModel numHeads headDim : Nat}
    {proj : Val context (MultiHeadProjParams dModel numHeads headDim)}
    {xNorm : Val context (.tensor [b, s, dModel] (.real .all))}
    {mask : Val context (.tensor [s, s] (.real .nonneg))}
    (attnEps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩)
    (hp : Pure proj) (hx : Pure xNorm) (hm : Pure mask) :
    Pure (causalMultiHeadAttentionSublayer proj xNorm mask attnEps) := by
  have hpW : Pure (proj.weaken (.tensor [s, s] (.real .nonneg))) := by
    simpa only [RePPL.Ch.Syntax.Core.Pure, Phrase.weaken, Phrase.admitted_rename] using hp
  have hxW : Pure (xNorm.rename (Renaming.skip (MultiHeadProjParams dModel numHeads headDim)
      (Renaming.weaken (.tensor [s, s] (.real .nonneg))))) := by
    simpa only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted_rename] using hx
  refine letVal_pure hm (letVal_pure hpW (letVal_pure hxW (letVal_pure rfl (letVal_pure rfl
    (letVal_pure rfl (letVal_pure (causalAttentionBshd_pure attnEps rfl rfl rfl rfl) rfl))))))

@[trust_claim] theorem transformerBlock_pure {context : Ctx}
    {b s dModel numHeads headDim mlpHidden : Nat}
    {params : Val context (TransformerBlockParams dModel numHeads headDim mlpHidden)}
    {x : Val context (.tensor [b, s, dModel] (.real .all))}
    (normEps : Domain.RatIn .positive := defaultEps)
    (attnEps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩)
    (hp : Pure params) (hx : Pure x) :
    Pure (transformerBlock params x normEps attnEps) := by
  have hxW : Pure (x.weaken (TransformerBlockParams dModel numHeads headDim mlpHidden)) := by
    simpa only [RePPL.Ch.Syntax.Core.Pure, Phrase.weaken, Phrase.admitted_rename] using hx
  refine letVal_pure hp (letVal_pure hxW
    (letVal_pure (rmsNorm3D_pure normEps rfl rfl)
      (letVal_pure (tensorAdd_pure rfl (multiHeadAttentionSublayer_pure attnEps rfl rfl))
        (letVal_pure (rmsNorm3D_pure normEps rfl rfl)
          (tensorAdd_pure rfl (seqMlp3D_pure rfl rfl))))))

@[trust_claim] theorem causalTransformerBlock_pure {context : Ctx}
    {b s dModel numHeads headDim mlpHidden : Nat}
    {params : Val context (TransformerBlockParams dModel numHeads headDim mlpHidden)}
    {x : Val context (.tensor [b, s, dModel] (.real .all))}
    {mask : Val context (.tensor [s, s] (.real .nonneg))}
    (normEps : Domain.RatIn .positive := defaultEps)
    (attnEps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩)
    (hp : Pure params) (hx : Pure x) (hm : Pure mask) :
    Pure (causalTransformerBlock params x mask normEps attnEps) := by
  have hpW : Pure (params.weaken (.tensor [s, s] (.real .nonneg))) := by
    simpa only [RePPL.Ch.Syntax.Core.Pure, Phrase.weaken, Phrase.admitted_rename] using hp
  have hxW : Pure (x.rename (Renaming.skip (TransformerBlockParams dModel numHeads headDim mlpHidden)
      (Renaming.weaken (.tensor [s, s] (.real .nonneg))))) := by
    simpa only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted_rename] using hx
  refine letVal_pure hm (letVal_pure hpW (letVal_pure hxW
    (letVal_pure (rmsNorm3D_pure normEps rfl rfl)
      (letVal_pure (tensorAdd_pure rfl (causalMultiHeadAttentionSublayer_pure attnEps rfl rfl rfl))
        (letVal_pure (rmsNorm3D_pure normEps rfl rfl)
          (tensorAdd_pure rfl (seqMlp3D_pure rfl rfl)))))))

/-! ### Exact autoregressive causality theorem -/

private theorem reduceAt_sum_congr (base : Base) {shape : Shape} {d : Domain}
    (row : d.numericRow = true) {f g : Shape.Index shape → base.Refined d}
    (h : ∀ idx, f idx = g idx) :
    base.reduceAt .sum d row f = base.reduceAt .sum d row g :=
  congrArg (base.reduceAt .sum d row) (funext h)

private theorem evalV_weaken (base : Base) {context : Ctx} {bound ty : Ty}
    (v : Val context ty) (x : bound.denote base) (env : Env base context) :
    (v.weaken bound).evalV base (x, env) = v.evalV base env := by
  rw [Phrase.weaken, Phrase.evalV_rename]
  simp only [JDen.comap, Renaming.eval_weaken]

private theorem evalV_skip_weaken (base : Base) {context : Ctx} {b1 b2 ty : Ty}
    (v : Val context ty) (x2 : b2.denote base) (x1 : b1.denote base) (env : Env base context) :
    (v.rename (Renaming.skip b2 (Renaming.weaken b1))).evalV base (x2, x1, env) =
      v.evalV base env := by
  rw [Phrase.evalV_rename]
  simp only [JDen.comap, Renaming.eval_skip, Renaming.eval_weaken]

private def head1 {sh : Shape} (idx : Shape.Index sh) {n : Nat} (h : sh = [n]) : Fin n :=
  (h ▸ idx).1

private theorem causalAttnRowSoftmax4D_causal (base : Base)
    (hZeroMul : ∀ x, base.mul (base.rat 0) x = base.rat 0)
    (hMulZero : ∀ x, base.mul x (base.rat 0) = base.rat 0)
    (hAddZero : ∀ x, base.add x (base.rat 0) = x)
    (hZeroDiv : ∀ y, base.div (base.rat 0) y = base.rat 0)
    {context : Ctx} {b h s : Nat}
    (scores : Val context (.tensor [b, h, s, s] (.real .all)))
    (mask : Val context (.tensor [s, s] (.real .nonneg)))
    (eps : Domain.RatIn .positive)
    (env1 env2 : Env base context)
    (bi : Fin b) (hi : Fin h) (qi : Fin s)
    (hMaskEq : ∀ (ki : Fin s), mask.evalV base env1 (qi, ki, ()) = mask.evalV base env2 (qi, ki, ()))
    (hMaskZero : ∀ (ki : Fin s), ¬(ki.val ≤ qi.val) → (mask.evalV base env1 (qi, ki, ())).val = base.rat 0)
    (hScores : ∀ (ki : Fin s), ki.val ≤ qi.val →
      scores.evalV base env1 (bi, hi, qi, ki, ()) = scores.evalV base env2 (bi, hi, qi, ki, ())) :
    ∀ (ki : Fin s),
      (causalAttnRowSoftmax4D scores mask eps).evalV base env1 (bi, hi, qi, ki, ()) =
        (causalAttnRowSoftmax4D scores mask eps).evalV base env2 (bi, hi, qi, ki, ()) ∧
      (¬(ki.val ≤ qi.val) →
        ((causalAttnRowSoftmax4D scores mask eps).evalV base env1 (bi, hi, qi, ki, ())).val =
          base.rat 0) := by
  let onesBH : Shape.Index [b, h] → base.Refined .nonneg :=
    fun _ => ⟨base.rat 1, base.rat_mem (by decide)⟩
  let ones4D : Shape.Index [b, h, s, s] → base.Refined .nonneg :=
    fun _ => ⟨base.rat 1, base.rat_mem (by decide)⟩
  let mask4DOf (e : Env base context) : Shape.Index [b, h, s, s] → base.Refined .nonneg :=
    base.dotGeneralAt broadcastMask4DSpec (broadcastMask4DSpec_outputShape? b h s) .nonneg rfl
      onesBH (mask.evalV base e)
  have hMask4DEq : ∀ (ki : Fin s), mask4DOf env1 (bi, hi, qi, ki, ()) = mask4DOf env2 (bi, hi, qi, ki, ()) := by
    intro ki
    dsimp only [mask4DOf, Base.dotGeneralAt]
    refine reduceAt_sum_congr base rfl fun kIdx => ?_
    apply Subtype.ext
    dsimp only
    exact congrArg (base.mul _) (congrArg Subtype.val (hMaskEq ki))
  have hMask4DZero : ∀ (ki : Fin s), ¬(ki.val ≤ qi.val) → (mask4DOf env1 (bi, hi, qi, ki, ())).val = base.rat 0 := by
    intro ki hGt
    change base.add (base.mul (base.rat 1) (mask.evalV base env1 (qi, ki, ())).val) (base.rat 0) = base.rat 0
    rw [hMaskZero ki hGt, hMulZero, hAddZero]
  let expsOf (e : Env base context) : Shape.Index [b, h, s, s] → base.Refined .nonneg :=
    fun idx =>
      let m := mask4DOf e idx
      ⟨base.mul m.val (base.exp (base.mul m.val (scores.evalV base e idx).val)),
        base.mul_mem (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl m.property
          (base.mono (by decide : Domain.positive ≤ Domain.nonneg) (base.exp_mem _))⟩
  have hExpsRow : ∀ (ki : Fin s),
      expsOf env1 (bi, hi, qi, ki, ()) = expsOf env2 (bi, hi, qi, ki, ()) ∧
      (¬(ki.val ≤ qi.val) → (expsOf env1 (bi, hi, qi, ki, ())).val = base.rat 0) := by
    intro ki
    have hMEq := hMask4DEq ki
    by_cases hLe : ki.val ≤ qi.val
    · refine ⟨?_, fun hGt => absurd hLe hGt⟩
      dsimp only [expsOf]
      rw [hMEq, hScores ki hLe]
    · have hM1 := hMask4DZero ki hLe
      have hM2 : (mask4DOf env2 (bi, hi, qi, ki, ())).val = base.rat 0 :=
        (congrArg Subtype.val hMEq).symm.trans hM1
      refine ⟨Subtype.ext ?_, ?_⟩
      · dsimp only [expsOf]
        rw [hM1, hM2, hZeroMul, hZeroMul]
      · intro _
        dsimp only [expsOf]
        rw [hM1, hZeroMul]
  have hRowSumEq : ∀ (ki : Fin s),
      base.dotGeneralAt rowSum4DSpec (rowSum4DSpec_outputShape? b h s) .nonneg rfl
        (expsOf env1) ones4D (bi, hi, qi, ki, ()) =
      base.dotGeneralAt rowSum4DSpec (rowSum4DSpec_outputShape? b h s) .nonneg rfl
        (expsOf env2) ones4D (bi, hi, qi, ki, ()) := by
    intro ki
    dsimp only [Base.dotGeneralAt]
    refine reduceAt_sum_congr base rfl fun kIdx => ?_
    apply Subtype.ext
    dsimp only
    exact congrArg (fun x => base.mul x _) (congrArg Subtype.val (hExpsRow (head1 kIdx rfl)).1)
  let denRef (e : Env base context) (ki : Fin s) : base.Refined .nonzero :=
    ⟨base.add (base.rat eps.val)
        (base.dotGeneralAt rowSum4DSpec (rowSum4DSpec_outputShape? b h s) .nonneg rfl
          (expsOf e) ones4D (bi, hi, qi, ki, ())).val,
      base.mono (by decide) (base.add_mem rfl (base.rat_mem eps.property)
        (base.dotGeneralAt rowSum4DSpec (rowSum4DSpec_outputShape? b h s) .nonneg rfl
          (expsOf e) ones4D (bi, hi, qi, ki, ())).property)⟩
  have hEval : ∀ (e : Env base context) (ki : Fin s),
      ((causalAttnRowSoftmax4D scores mask eps).evalV base e (bi, hi, qi, ki, ())).val =
        base.div (expsOf e (bi, hi, qi, ki, ())).val (denRef e ki) := by
    intro e ki
    simp only [causalAttnRowSoftmax4D, phrase_eval, Var.get, UnaryOp.eval, BinaryOp.eval,
      Base.dotGeneral, Ty.share, evalV_skip_weaken]
    rfl
  intro ki
  refine ⟨Subtype.ext ?_, ?_⟩
  · rw [hEval env1 ki, hEval env2 ki]
    have hNum : (expsOf env1 (bi, hi, qi, ki, ())).val = (expsOf env2 (bi, hi, qi, ki, ())).val :=
      congrArg Subtype.val (hExpsRow ki).1
    have hDen : (base.dotGeneralAt rowSum4DSpec (rowSum4DSpec_outputShape? b h s) .nonneg rfl
          (expsOf env1) ones4D (bi, hi, qi, ki, ())).val =
        (base.dotGeneralAt rowSum4DSpec (rowSum4DSpec_outputShape? b h s) .nonneg rfl
          (expsOf env2) ones4D (bi, hi, qi, ki, ())).val :=
      congrArg Subtype.val (hRowSumEq ki)
    have hDivArg : denRef env1 ki = denRef env2 ki :=
      Subtype.ext (congrArg (base.add (base.rat eps.val)) hDen)
    exact congr (congrArg base.div hNum) hDivArg
  · intro hGt
    rw [hEval env1 ki, (hExpsRow ki).2 hGt, hZeroDiv]

/-- Exact zero-future-leakage causality of `causalAttention` for any lower-triangular
nonnegative mask `mask` (static `causalMask2D s` or a runtime tensor input):
modifying keys or values strictly after position `t` (`ki > t`) leaves the output
at every query position `qi ≤ t` identically equal. -/
@[trust_claim] theorem causalAttention_causal_of_mask (base : Base)
    (hZeroMul : ∀ x, base.mul (base.rat 0) x = base.rat 0)
    (hMulZero : ∀ x, base.mul x (base.rat 0) = base.rat 0)
    (hAddZero : ∀ x, base.add x (base.rat 0) = x)
    (hZeroDiv : ∀ y, base.div (base.rat 0) y = base.rat 0)
    {context : Ctx} {b h s d : Nat}
    {q k1 k2 v1 v2 : Val context (.tensor [b, h, s, d] (.real .all))}
    {mask : Val context (.tensor [s, s] (.real .nonneg))}
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩)
    (env : Env base context) (t : Nat)
    (hMask : ∀ (qi ki : Fin s), ¬(ki.val ≤ qi.val) →
      (mask.evalV base env (qi, ki, ())).val = base.rat 0)
    (hK : ∀ (bi : Fin b) (hi : Fin h) (ki : Fin s) (di : Fin d), ki.val ≤ t →
      k1.evalV base env (bi, hi, ki, di, ()) = k2.evalV base env (bi, hi, ki, di, ()))
    (hV : ∀ (bi : Fin b) (hi : Fin h) (ki : Fin s) (di : Fin d), ki.val ≤ t →
      v1.evalV base env (bi, hi, ki, di, ()) = v2.evalV base env (bi, hi, ki, di, ()))
    (bi : Fin b) (hi : Fin h) (qi : Fin s) (di : Fin d) (hq : qi.val ≤ t) :
    (causalAttention q k1 v1 mask eps).evalV base env (bi, hi, qi, di, ()) =
      (causalAttention q k2 v2 mask eps).evalV base env (bi, hi, qi, di, ()) := by
  let sTy := Ty.tensor [b, h, s, s] (.real .all)
  let scores1Val := (ch% tensorScale (invSqrtHeadDim d) (dotGeneral qk4DSpec q k1) : Val context sTy).evalV base env
  let scores2Val := (ch% tensorScale (invSqrtHeadDim d) (dotGeneral qk4DSpec q k2) : Val context sTy).evalV base env
  have hScoresEq : ∀ (ki : Fin s), ki.val ≤ qi.val →
      scores1Val (bi, hi, qi, ki, ()) = scores2Val (bi, hi, qi, ki, ()) := by
    intro ki hLe
    apply Subtype.ext
    dsimp only [scores1Val, scores2Val]
    simp only [tensorScale, phrase_eval, BinaryOp.eval, evalV_weaken, Var.get, Base.dotGeneral]
    congr 1
    apply congrArg Subtype.val
    dsimp only [Base.dotGeneralAt]
    refine reduceAt_sum_congr base rfl fun kIdx => ?_
    apply Subtype.ext
    dsimp only
    exact congrArg (base.mul _) (congrArg Subtype.val (hK bi hi ki (head1 kIdx rfl) (Nat.le_trans hLe hq)))
  have hP := causalAttnRowSoftmax4D_causal base hZeroMul hMulZero hAddZero hZeroDiv
    (.var .head : Val (sTy :: context) sTy) (mask.weaken sTy) eps
    (scores1Val, env) (scores2Val, env) bi hi qi
    (fun ki => by rw [evalV_weaken, evalV_weaken])
    (fun ki hGt => by rw [evalV_weaken]; exact hMask qi ki hGt)
    (fun ki hLe => by simp only [phrase_eval, Var.get]; exact hScoresEq ki hLe)
  simp only [causalAttention, recompute_evalV, causalAttentionCore, phrase_eval, Var.get,
    Base.dotGeneral, Ty.share, evalV_skip_weaken]
  dsimp only [Base.dotGeneralAt]
  refine reduceAt_sum_congr base rfl fun kIdx => ?_
  apply Subtype.ext
  dsimp only
  let ki : Fin s := head1 kIdx rfl
  have hPEq : ((causalAttnRowSoftmax4D (.var .head : Val (sTy :: context) sTy) (mask.weaken sTy) eps).evalV
        base (scores1Val, env) (bi, hi, qi, ki, ())).val =
      ((causalAttnRowSoftmax4D (.var .head : Val (sTy :: context) sTy) (mask.weaken sTy) eps).evalV
        base (scores2Val, env) (bi, hi, qi, ki, ())).val :=
    congrArg Subtype.val (hP ki).1
  by_cases hLe : ki.val ≤ qi.val
  · exact congr (congrArg base.mul hPEq) (congrArg Subtype.val (hV bi hi ki di (Nat.le_trans hLe hq)))
  · have hPZero1 := (hP ki).2 hLe
    have hPZero2 := hPEq.symm.trans hPZero1
    exact (congrArg (fun x => base.mul x _) hPZero1).trans
      ((hZeroMul _).trans ((hZeroMul _).symm.trans
        (congrArg (fun x => base.mul x _) hPZero2.symm)))

/-- Exact zero-future-leakage causality of `causalAttention` with `causalMask2D s`:
for any `Base` whose zero absorbs multiplication, addition, and division,
modifying keys or values strictly after position `t` (`ki > t`) leaves the output
at every query position `qi ≤ t` identically equal. -/
@[trust_claim] theorem causalAttention_causal (base : Base)
    (hZeroMul : ∀ x, base.mul (base.rat 0) x = base.rat 0)
    (hMulZero : ∀ x, base.mul x (base.rat 0) = base.rat 0)
    (hAddZero : ∀ x, base.add x (base.rat 0) = x)
    (hZeroDiv : ∀ y, base.div (base.rat 0) y = base.rat 0)
    {context : Ctx} {b h s d : Nat}
    {q k1 k2 v1 v2 : Val context (.tensor [b, h, s, d] (.real .all))}
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩)
    (env : Env base context) (t : Nat)
    (hK : ∀ (bi : Fin b) (hi : Fin h) (ki : Fin s) (di : Fin d), ki.val ≤ t →
      k1.evalV base env (bi, hi, ki, di, ()) = k2.evalV base env (bi, hi, ki, di, ()))
    (hV : ∀ (bi : Fin b) (hi : Fin h) (ki : Fin s) (di : Fin d), ki.val ≤ t →
      v1.evalV base env (bi, hi, ki, di, ()) = v2.evalV base env (bi, hi, ki, di, ()))
    (bi : Fin b) (hi : Fin h) (qi : Fin s) (di : Fin d) (hq : qi.val ≤ t) :
    (causalAttention q k1 v1 (causalMask2D s) eps).evalV base env (bi, hi, qi, di, ()) =
      (causalAttention q k2 v2 (causalMask2D s) eps).evalV base env (bi, hi, qi, di, ()) :=
  causalAttention_causal_of_mask base hZeroMul hMulZero hAddZero hZeroDiv eps env t
    (fun qi' ki' hGt => by
      simp only [causalMask2D, phrase_eval, LiteralForm.denote, Shape.Curried.apply,
        causalMask2DData, hGt, ite_false])
    hK hV bi hi qi di hq

/-! ### Compositional `ValueSplit` for bidirectional and causal `TransformerBlock` -/

/-- Tracked witness for `MultiHeadProjParams`. -/
abbrev multiHeadProjTracked (dModel numHeads headDim : Nat) :
    Tracked (MultiHeadProjParams dModel numHeads headDim) :=
  ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩

/-- Tracked witness for `SeqMLPParams`. -/
abbrev seqMlpTracked (dModel mlpHidden : Nat) :
    Tracked (SeqMLPParams dModel mlpHidden) :=
  ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩

/-- Tracked witness for `TransformerBlockParams`. -/
abbrev transformerBlockTracked (dModel numHeads headDim mlpHidden : Nat) :
    Tracked (TransformerBlockParams dModel numHeads headDim mlpHidden) :=
  ⟨⟨trivial, multiHeadProjTracked dModel numHeads headDim⟩,
   ⟨trivial, seqMlpTracked dModel mlpHidden⟩⟩

/-- Compositional `ValueSplit` for `tensorAdd`. -/
noncomputable def valueSplitTensorAdd {context : Ctx} {shape : Shape}
    {tracked : TrackedCtx context} (ctxFree : SumFree (ctxTy context))
    (ctxFO : FirstOrderContext context)
    {a b : Val context (.tensor shape (.real .all))} {aPure : Pure a} {bPure : Pure b}
    (sA : ValueSplit tracked trivial a aPure)
    (sB : ValueSplit tracked trivial b bPure) :
    ValueSplit tracked (trivial : Tracked (.tensor shape (.real .all)))
      (tensorAdd a b) (tensorAdd_pure aPure bPure) :=
  let ci := Ty.index shape :: context
  let tri : TrackedCtx ci := ⟨trivial, tracked⟩
  let fi : SumFree (ctxTy ci) := .product (.index shape) ctxFree
  let foi := FirstOrderContext.cons (.index shape) ctxFO
  let sIdx := ValueSplit.var tri fi (.head : Var ci (.index shape)) (firstOrderVar foi .head) rfl
  let sAW := valueSplitWeaken ctxFree (.index shape) (.index shape) trivial sA
  let sBW := valueSplitWeaken ctxFree (.index shape) (.index shape) trivial sB
  ValueSplit.tabulate (context := context) (shape := shape) (element := .real .all) ctxFree
    (ValueSplit.binAdd (d := .all) (e := .all) (r := .all) rfl fi
      (ValueSplit.tensorIndex fi sAW sIdx)
      (ValueSplit.tensorIndex fi sBW sIdx))

/-- Compositional `ValueSplit` for `tensorScale`. -/
noncomputable def valueSplitTensorScale {context : Ctx} {shape : Shape}
    {tracked : TrackedCtx context} (ctxFree : SumFree (ctxTy context))
    (ctxFO : FirstOrderContext context)
    {scale : Val context (.real .all)} {scalePure : Pure scale}
    {x : Val context (.tensor shape (.real .all))} {xPure : Pure x}
    (sScale : ValueSplit tracked trivial scale scalePure)
    (sX : ValueSplit tracked trivial x xPure) :
    ValueSplit tracked (trivial : Tracked (.tensor shape (.real .all)))
      (tensorScale scale x) (tensorScale_pure scalePure xPure) :=
  let ci := Ty.index shape :: context
  let tri : TrackedCtx ci := ⟨trivial, tracked⟩
  let fi : SumFree (ctxTy ci) := .product (.index shape) ctxFree
  let foi := FirstOrderContext.cons (.index shape) ctxFO
  let sIdx := ValueSplit.var tri fi (.head : Var ci (.index shape)) (firstOrderVar foi .head) rfl
  let sScaleW := valueSplitWeaken ctxFree (.index shape) (.index shape) trivial sScale
  let sXW := valueSplitWeaken ctxFree (.index shape) (.index shape) trivial sX
  ValueSplit.tabulate (context := context) (shape := shape) (element := .real .all) ctxFree
    (ValueSplit.binMul (d := .all) (e := .all) (r := .all) rfl fi sScaleW
      (ValueSplit.tensorIndex fi sXW sIdx))

/-- Compositional `ValueSplit` for `invSqrtHeadDim`. -/
noncomputable def valueSplitInvSqrtHeadDim {context : Ctx} {tracked : TrackedCtx context}
    (ctxFree : SumFree (ctxTy context)) (headDim : Nat) :
    ValueSplit tracked (trivial : Tracked (.real .all))
      (invSqrtHeadDim (context := context) headDim) rfl :=
  let dRat : Domain.RatIn .positive :=
    ⟨if headDim = 0 then 1 else (headDim : Rat), by
      show decide (0 < if headDim = 0 then (1 : Rat) else (headDim : Rat)) = true
      apply decide_eq_true
      split
      · decide
      · next hNe => exact Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hNe)⟩
  ValueSplit.binDiv (d := .all) (e := .positive) (r := .all) rfl ctxFree
    (ValueSplit.literal tracked trivial ctxFree (.real .all) ⟨1, rfl⟩)
    (ValueSplit.sqrt (d := .positive) (r := .positive) rfl ctxFree
      (ValueSplit.literal tracked trivial ctxFree (.real .positive) dRat))

/-- Compositional `ValueSplit` for `attnRowSoftmax4D`. -/
noncomputable def valueSplitAttnRowSoftmax4D {context : Ctx} {b h s : Nat}
    {tracked : TrackedCtx context} (ctxFree : SumFree (ctxTy context))
    (ctxFO : FirstOrderContext context)
    {scores : Val context (.tensor [b, h, s, s] (.real .all))} {scoresPure : Pure scores}
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩)
    (sScores : ValueSplit tracked trivial scores scoresPure) :
    ValueSplit tracked (trivial : Tracked (.tensor [b, h, s, s] (.real .all)))
      (attnRowSoftmax4D scores eps) (attnRowSoftmax4D_pure eps scoresPure) :=
  let sh := [b, h, s, s]
  let tNN := Ty.tensor sh (.real .nonneg)
  let c0i := Ty.index sh :: context
  let tr0i : TrackedCtx c0i := ⟨trivial, tracked⟩
  let f0i : SumFree (ctxTy c0i) := .product (.index sh) ctxFree
  let fo0i := FirstOrderContext.cons (.index sh) ctxFO
  let sExp := ValueSplit.tabulate (context := context) (shape := sh) (element := .real .nonneg) ctxFree
    (ValueSplit.widen (by decide : Domain.positive ≤ Domain.nonneg) f0i
      (ValueSplit.exp f0i
        (ValueSplit.tensorIndex f0i
          (valueSplitWeaken ctxFree (.index sh) (.index sh) trivial sScores)
          (ValueSplit.var tr0i f0i (.head : Var c0i (.index sh)) (firstOrderVar fo0i .head) rfl))))
  let c1 := tNN :: context
  let tr1 : TrackedCtx c1 := ⟨trivial, tracked⟩
  let f1 : SumFree (ctxTy c1) := .product (.tensor sh (.real .nonneg)) ctxFree
  let fo1 := FirstOrderContext.cons (.tensor sh (.real .nonneg)) ctxFO
  let c1i := Ty.index sh :: c1
  let tr1i : TrackedCtx c1i := ⟨trivial, tr1⟩
  let f1i : SumFree (ctxTy c1i) := .product (.index sh) f1
  let sOnes : ValueSplit tr1 trivial (tensorConst sh .nonneg ⟨1, by decide⟩) rfl :=
    ValueSplit.tabulate (context := c1) (shape := sh) (element := .real .nonneg) f1
      (ValueSplit.literal tr1i trivial f1i (.real .nonneg) ⟨1, by decide⟩)
  let sRowSum := ValueSplit.dotGeneral rowSum4DSpec rfl ⟨rowSum4DSpec_outputShape? b h s⟩ f1
    (ValueSplit.var tr1 f1 (.head : Var c1 tNN) (firstOrderVar fo1 .head) rfl) sOnes
  let c2 := tNN :: c1
  let tr2 : TrackedCtx c2 := ⟨trivial, tr1⟩
  let f2 : SumFree (ctxTy c2) := .product (.tensor sh (.real .nonneg)) f1
  let fo2 := FirstOrderContext.cons (.tensor sh (.real .nonneg)) fo1
  let c2i := Ty.index sh :: c2
  let tr2i : TrackedCtx c2i := ⟨trivial, tr2⟩
  let f2i : SumFree (ctxTy c2i) := .product (.index sh) f2
  let fo2i := FirstOrderContext.cons (.index sh) fo2
  let sIdx2 := ValueSplit.var tr2i f2i (.head : Var c2i (.index sh)) (firstOrderVar fo2i .head) rfl
  let sNum := ValueSplit.widen (Domain.le_all .nonneg) f2i
    (ValueSplit.tensorIndex f2i
      (ValueSplit.var tr2i f2i (.tail (.tail .head) : Var c2i tNN)
        (firstOrderVar fo2i (.tail (.tail .head))) rfl)
      sIdx2)
  let sDen := ValueSplit.binAdd (d := .positive) (e := .nonneg) (r := .positive) rfl f2i
    (ValueSplit.literal tr2i trivial f2i (.real .positive) eps)
    (ValueSplit.tensorIndex f2i
      (ValueSplit.var tr2i f2i (.tail .head : Var c2i tNN)
        (firstOrderVar fo2i (.tail .head)) rfl)
      sIdx2)
  let sOut := ValueSplit.tabulate (context := c2) (shape := sh) (element := .real .all) f2
    (ValueSplit.binDiv (d := .all) (e := .positive) (r := .all) rfl f2i sNum sDen)
  ValueSplit.letIn ctxFree sExp (ValueSplit.letIn f1 sRowSum sOut)
    (attnRowSoftmax4D_pure eps scoresPure)

/-- Compositional `ValueSplit` for `causalAttnRowSoftmax4D`. -/
noncomputable def valueSplitCausalAttnRowSoftmax4D {context : Ctx} {b h s : Nat}
    {tracked : TrackedCtx context} (ctxFree : SumFree (ctxTy context))
    (ctxFO : FirstOrderContext context)
    {scores : Val context (.tensor [b, h, s, s] (.real .all))} {scoresPure : Pure scores}
    {mask : Val context (.tensor [s, s] (.real .nonneg))} {maskPure : Pure mask}
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩)
    (sScores : ValueSplit tracked trivial scores scoresPure)
    (sMask : ValueSplit tracked trivial mask maskPure) :
    ValueSplit tracked (trivial : Tracked (.tensor [b, h, s, s] (.real .all)))
      (causalAttnRowSoftmax4D scores mask eps)
      (causalAttnRowSoftmax4D_pure eps scoresPure maskPure) :=
  let sh := [b, h, s, s]
  let tNN := Ty.tensor sh (.real .nonneg)
  let c0bh := Ty.index [b, h] :: context
  let tr0bh : TrackedCtx c0bh := ⟨trivial, tracked⟩
  let f0bh : SumFree (ctxTy c0bh) := .product (.index [b, h]) ctxFree
  let sOnesBH : ValueSplit tracked trivial (tensorConst [b, h] .nonneg ⟨1, by decide⟩) rfl :=
    ValueSplit.tabulate (context := context) (shape := [b, h]) (element := .real .nonneg) ctxFree
      (ValueSplit.literal tr0bh trivial f0bh (.real .nonneg) ⟨1, by decide⟩)
  let sMask4D := ValueSplit.dotGeneral broadcastMask4DSpec rfl
    ⟨broadcastMask4DSpec_outputShape? b h s⟩ ctxFree sOnesBH sMask
  let c1 := tNN :: context
  let tr1 : TrackedCtx c1 := ⟨trivial, tracked⟩
  let f1 : SumFree (ctxTy c1) := .product (.tensor sh (.real .nonneg)) ctxFree
  let fo1 := FirstOrderContext.cons (.tensor sh (.real .nonneg)) ctxFO
  let c1i := Ty.index sh :: c1
  let tr1i : TrackedCtx c1i := ⟨trivial, tr1⟩
  let f1i : SumFree (ctxTy c1i) := .product (.index sh) f1
  let fo1i := FirstOrderContext.cons (.index sh) fo1
  let sIdx1 := ValueSplit.var tr1i f1i (.head : Var c1i (.index sh)) (firstOrderVar fo1i .head) rfl
  let sMask1 := ValueSplit.var tr1i f1i (.tail .head : Var c1i tNN)
    (firstOrderVar fo1i (.tail .head)) rfl
  let sMaskAt := ValueSplit.tensorIndex f1i sMask1 sIdx1
  let sMaskAtReal := ValueSplit.widen (Domain.le_all .nonneg) f1i sMaskAt
  let sScoresW2 := valueSplitWeaken2 ctxFree
    tNN (.tensor sh (.real .nonneg)) trivial
    (.index sh) (.index sh) trivial sScores
  let sScoresAt := ValueSplit.tensorIndex f1i sScoresW2 sIdx1
  let sMaskedScore := ValueSplit.binMul (d := .all) (e := .all) (r := .all) rfl f1i
    sMaskAtReal sScoresAt
  let sExpVal := ValueSplit.widen (by decide : Domain.positive ≤ Domain.nonneg) f1i
    (ValueSplit.exp f1i sMaskedScore)
  let sExps := ValueSplit.tabulate (context := c1) (shape := sh) (element := .real .nonneg) f1
    (ValueSplit.binMul (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl f1i sMaskAt sExpVal)
  let c2 := tNN :: c1
  let tr2 : TrackedCtx c2 := ⟨trivial, tr1⟩
  let f2 : SumFree (ctxTy c2) := .product (.tensor sh (.real .nonneg)) f1
  let fo2 := FirstOrderContext.cons (.tensor sh (.real .nonneg)) fo1
  let c2i := Ty.index sh :: c2
  let tr2i : TrackedCtx c2i := ⟨trivial, tr2⟩
  let f2i : SumFree (ctxTy c2i) := .product (.index sh) f2
  let sOnes : ValueSplit tr2 trivial (tensorConst sh .nonneg ⟨1, by decide⟩) rfl :=
    ValueSplit.tabulate (context := c2) (shape := sh) (element := .real .nonneg) f2
      (ValueSplit.literal tr2i trivial f2i (.real .nonneg) ⟨1, by decide⟩)
  let sRowSum := ValueSplit.dotGeneral rowSum4DSpec rfl ⟨rowSum4DSpec_outputShape? b h s⟩ f2
    (ValueSplit.var tr2 f2 (.head : Var c2 tNN) (firstOrderVar fo2 .head) rfl) sOnes
  let c3 := tNN :: c2
  let tr3 : TrackedCtx c3 := ⟨trivial, tr2⟩
  let f3 : SumFree (ctxTy c3) := .product (.tensor sh (.real .nonneg)) f2
  let fo3 := FirstOrderContext.cons (.tensor sh (.real .nonneg)) fo2
  let c3i := Ty.index sh :: c3
  let tr3i : TrackedCtx c3i := ⟨trivial, tr3⟩
  let f3i : SumFree (ctxTy c3i) := .product (.index sh) f3
  let fo3i := FirstOrderContext.cons (.index sh) fo3
  let sIdx3 := ValueSplit.var tr3i f3i (.head : Var c3i (.index sh)) (firstOrderVar fo3i .head) rfl
  let sNum := ValueSplit.widen (Domain.le_all .nonneg) f3i
    (ValueSplit.tensorIndex f3i
      (ValueSplit.var tr3i f3i (.tail (.tail .head) : Var c3i tNN)
        (firstOrderVar fo3i (.tail (.tail .head))) rfl)
      sIdx3)
  let sDen := ValueSplit.binAdd (d := .positive) (e := .nonneg) (r := .positive) rfl f3i
    (ValueSplit.literal tr3i trivial f3i (.real .positive) eps)
    (ValueSplit.tensorIndex f3i
      (ValueSplit.var tr3i f3i (.tail .head : Var c3i tNN)
        (firstOrderVar fo3i (.tail .head)) rfl)
      sIdx3)
  let sOut := ValueSplit.tabulate (context := c3) (shape := sh) (element := .real .all) f3
    (ValueSplit.binDiv (d := .all) (e := .positive) (r := .all) rfl f3i sNum sDen)
  ValueSplit.letIn ctxFree sMask4D
    (ValueSplit.letIn f1 sExps
      (ValueSplit.letIn f2 sRowSum sOut))
    (causalAttnRowSoftmax4D_pure eps scoresPure maskPure)

/-- Compositional `ValueSplit` for checkpointed 4D `[B, H, S, D]` causal attention
(`recompute`), keeping `[B, H, S, S]` off the primal tape (`saved = .unit`). -/
noncomputable def valueSplitCausalAttention {context : Ctx} {b h s d : Nat}
    {tracked : TrackedCtx context} (ctxFree : SumFree (ctxTy context))
    (ctxFO : FirstOrderContext context)
    {q k v : Val context (.tensor [b, h, s, d] (.real .all))}
    {mask : Val context (.tensor [s, s] (.real .nonneg))}
    {qPure : Pure q} {kPure : Pure k} {vPure : Pure v} {maskPure : Pure mask}
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩)
    (sQ : ValueSplit tracked trivial q qPure)
    (sK : ValueSplit tracked trivial k kPure)
    (sV : ValueSplit tracked trivial v vPure)
    (sMask : ValueSplit tracked trivial mask maskPure) :
    ValueSplit tracked (trivial : Tracked (.tensor [b, h, s, d] (.real .all)))
      (causalAttention q k v mask eps)
      (causalAttention_pure eps qPure kPure vPure maskPure) :=
  let sTy := Ty.tensor [b, h, s, s] (.real .all)
  let sScores := valueSplitTensorScale ctxFree ctxFO
    (valueSplitInvSqrtHeadDim ctxFree d)
    (ValueSplit.dotGeneral qk4DSpec rfl ⟨qk4DSpec_outputShape? b h s d⟩ ctxFree sQ sK)
  let c1 := sTy :: context
  let tr1 : TrackedCtx c1 := ⟨trivial, tracked⟩
  let f1 : SumFree (ctxTy c1) := .product (.tensor [b, h, s, s] (.real .all)) ctxFree
  let fo1 := FirstOrderContext.cons (.tensor [b, h, s, s] (.real .all)) ctxFO
  let sMaskW := valueSplitWeaken ctxFree sTy (.tensor [b, h, s, s] (.real .all)) trivial sMask
  let sP := valueSplitCausalAttnRowSoftmax4D f1 fo1 eps
    (ValueSplit.var tr1 f1 (.head : Var c1 sTy) (firstOrderVar fo1 .head) rfl) sMaskW
  let c2 := sTy :: c1
  let tr2 : TrackedCtx c2 := ⟨trivial, tr1⟩
  let f2 : SumFree (ctxTy c2) := .product (.tensor [b, h, s, s] (.real .all)) f1
  let fo2 := FirstOrderContext.cons (.tensor [b, h, s, s] (.real .all)) fo1
  let sVW2 := valueSplitWeaken2 ctxFree
    sTy (.tensor [b, h, s, s] (.real .all)) trivial
    sTy (.tensor [b, h, s, s] (.real .all)) trivial sV
  let sPV := ValueSplit.dotGeneral pv4DSpec rfl ⟨pv4DSpec_outputShape? b h s d⟩ f2
    (ValueSplit.var tr2 f2 (.head : Var c2 sTy) (firstOrderVar fo2 .head) rfl) sVW2
  let sCore := ValueSplit.letIn ctxFree sScores (ValueSplit.letIn f1 sP sPV)
    (causalAttentionCore_pure eps qPure kPure vPure maskPure)
  ValueSplit.recompute ctxFree sCore (causalAttention_pure eps qPure kPure vPure maskPure)

/-- Compositional `ValueSplit` for checkpointed `[B, S, H, D]` attention
(`recompute`), keeping `[B, H, S, S]` off the primal tape (`saved = .unit`). -/
noncomputable def valueSplitAttentionBshd {context : Ctx} {b s h d : Nat}
    {tracked : TrackedCtx context} (ctxFree : SumFree (ctxTy context))
    (ctxFO : FirstOrderContext context)
    {q k v : Val context (.tensor [b, s, h, d] (.real .all))}
    {qPure : Pure q} {kPure : Pure k} {vPure : Pure v}
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩)
    (sQ : ValueSplit tracked trivial q qPure)
    (sK : ValueSplit tracked trivial k kPure)
    (sV : ValueSplit tracked trivial v vPure) :
    ValueSplit tracked (trivial : Tracked (.tensor [b, h, s, d] (.real .all)))
      (attentionBshd q k v eps) (attentionBshd_pure eps qPure kPure vPure) :=
  let sTy := Ty.tensor [b, h, s, s] (.real .all)
  let sScores := valueSplitTensorScale ctxFree ctxFO
    (valueSplitInvSqrtHeadDim ctxFree d)
    (ValueSplit.dotGeneral qkBshdSpec rfl ⟨qkBshdSpec_outputShape? b s h d⟩ ctxFree sQ sK)
  let c1 := sTy :: context
  let tr1 : TrackedCtx c1 := ⟨trivial, tracked⟩
  let f1 : SumFree (ctxTy c1) := .product (.tensor [b, h, s, s] (.real .all)) ctxFree
  let fo1 := FirstOrderContext.cons (.tensor [b, h, s, s] (.real .all)) ctxFO
  let sP := valueSplitAttnRowSoftmax4D f1 fo1 eps
    (ValueSplit.var tr1 f1 (.head : Var c1 sTy) (firstOrderVar fo1 .head) rfl)
  let c2 := sTy :: c1
  let tr2 : TrackedCtx c2 := ⟨trivial, tr1⟩
  let f2 : SumFree (ctxTy c2) := .product (.tensor [b, h, s, s] (.real .all)) f1
  let fo2 := FirstOrderContext.cons (.tensor [b, h, s, s] (.real .all)) fo1
  let sVW2 := valueSplitWeaken2 ctxFree
    sTy (.tensor [b, h, s, s] (.real .all)) trivial
    sTy (.tensor [b, h, s, s] (.real .all)) trivial sV
  let sPV := ValueSplit.dotGeneral pvBshdSpec rfl ⟨pvBshdSpec_outputShape? b s h d⟩ f2
    (ValueSplit.var tr2 f2 (.head : Var c2 sTy) (firstOrderVar fo2 .head) rfl) sVW2
  let sCore := ValueSplit.letIn ctxFree sScores (ValueSplit.letIn f1 sP sPV)
    (attentionBshdCore_pure eps qPure kPure vPure)
  ValueSplit.recompute ctxFree sCore (attentionBshd_pure eps qPure kPure vPure)

/-- Compositional `ValueSplit` for checkpointed `[B, S, H, D]` causal attention
(`recompute`), keeping `[B, H, S, S]` off the primal tape (`saved = .unit`). -/
noncomputable def valueSplitCausalAttentionBshd {context : Ctx} {b s h d : Nat}
    {tracked : TrackedCtx context} (ctxFree : SumFree (ctxTy context))
    (ctxFO : FirstOrderContext context)
    {q k v : Val context (.tensor [b, s, h, d] (.real .all))}
    {mask : Val context (.tensor [s, s] (.real .nonneg))}
    {qPure : Pure q} {kPure : Pure k} {vPure : Pure v} {maskPure : Pure mask}
    (eps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩)
    (sQ : ValueSplit tracked trivial q qPure)
    (sK : ValueSplit tracked trivial k kPure)
    (sV : ValueSplit tracked trivial v vPure)
    (sMask : ValueSplit tracked trivial mask maskPure) :
    ValueSplit tracked (trivial : Tracked (.tensor [b, h, s, d] (.real .all)))
      (causalAttentionBshd q k v mask eps)
      (causalAttentionBshd_pure eps qPure kPure vPure maskPure) :=
  let sTy := Ty.tensor [b, h, s, s] (.real .all)
  let sScores := valueSplitTensorScale ctxFree ctxFO
    (valueSplitInvSqrtHeadDim ctxFree d)
    (ValueSplit.dotGeneral qkBshdSpec rfl ⟨qkBshdSpec_outputShape? b s h d⟩ ctxFree sQ sK)
  let c1 := sTy :: context
  let tr1 : TrackedCtx c1 := ⟨trivial, tracked⟩
  let f1 : SumFree (ctxTy c1) := .product (.tensor [b, h, s, s] (.real .all)) ctxFree
  let fo1 := FirstOrderContext.cons (.tensor [b, h, s, s] (.real .all)) ctxFO
  let sMaskW := valueSplitWeaken ctxFree sTy (.tensor [b, h, s, s] (.real .all)) trivial sMask
  let sP := valueSplitCausalAttnRowSoftmax4D f1 fo1 eps
    (ValueSplit.var tr1 f1 (.head : Var c1 sTy) (firstOrderVar fo1 .head) rfl) sMaskW
  let c2 := sTy :: c1
  let tr2 : TrackedCtx c2 := ⟨trivial, tr1⟩
  let f2 : SumFree (ctxTy c2) := .product (.tensor [b, h, s, s] (.real .all)) f1
  let fo2 := FirstOrderContext.cons (.tensor [b, h, s, s] (.real .all)) fo1
  let sVW2 := valueSplitWeaken2 ctxFree
    sTy (.tensor [b, h, s, s] (.real .all)) trivial
    sTy (.tensor [b, h, s, s] (.real .all)) trivial sV
  let sPV := ValueSplit.dotGeneral pvBshdSpec rfl ⟨pvBshdSpec_outputShape? b s h d⟩ f2
    (ValueSplit.var tr2 f2 (.head : Var c2 sTy) (firstOrderVar fo2 .head) rfl) sVW2
  let sCore := ValueSplit.letIn ctxFree sScores (ValueSplit.letIn f1 sP sPV)
    (causalAttentionBshdCore_pure eps qPure kPure vPure maskPure)
  ValueSplit.recompute ctxFree sCore (causalAttentionBshd_pure eps qPure kPure vPure maskPure)

/-- Compositional `ValueSplit` for `multiHeadAttentionSublayer`. -/
noncomputable def valueSplitMultiHeadAttentionSublayer {context : Ctx}
    {b s dModel numHeads headDim : Nat}
    {tracked : TrackedCtx context} (ctxFree : SumFree (ctxTy context))
    (ctxFO : FirstOrderContext context)
    {proj : Val context (MultiHeadProjParams dModel numHeads headDim)} {projPure : Pure proj}
    {xNorm : Val context (.tensor [b, s, dModel] (.real .all))} {xNormPure : Pure xNorm}
    (attnEps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩)
    (sProj : ValueSplit tracked (multiHeadProjTracked dModel numHeads headDim) proj projPure)
    (sXNorm : ValueSplit tracked trivial xNorm xNormPure) :
    ValueSplit tracked (trivial : Tracked (.tensor [b, s, dModel] (.real .all)))
      (multiHeadAttentionSublayer proj xNorm attnEps)
      (multiHeadAttentionSublayer_pure attnEps projPure xNormPure) :=
  let mTy := MultiHeadProjParams dModel numHeads headDim
  let mTr := multiHeadProjTracked dModel numHeads headDim
  let kvoTy := Ty.product (.tensor [dModel, numHeads, headDim] (.real .all))
    (.product (.tensor [dModel, numHeads, headDim] (.real .all))
      (.tensor [numHeads, headDim, dModel] (.real .all)))
  let voTy := Ty.product (.tensor [dModel, numHeads, headDim] (.real .all))
    (.tensor [numHeads, headDim, dModel] (.real .all))
  let kvoTr : Tracked kvoTy := ⟨trivial, ⟨trivial, trivial⟩⟩
  let voTr : Tracked voTy := ⟨trivial, trivial⟩
  let xTy := Ty.tensor [b, s, dModel] (.real .all)
  let qkvTy := Ty.tensor [b, s, numHeads, headDim] (.real .all)
  let outAttnTy := Ty.tensor [b, numHeads, s, headDim] (.real .all)
  let c1 := mTy :: context
  let tr1 : TrackedCtx c1 := ⟨mTr, tracked⟩
  let f1 : SumFree (ctxTy c1) := .product sProj.free ctxFree
  let fo1 := FirstOrderContext.cons sProj.firstOrder ctxFO
  let sXNormW := valueSplitWeaken ctxFree mTy sProj.free mTr sXNorm
  let c2 := xTy :: c1
  let tr2 : TrackedCtx c2 := ⟨trivial, tr1⟩
  let f2 : SumFree (ctxTy c2) := .product (.tensor [b, s, dModel] (.real .all)) f1
  let fo2 := FirstOrderContext.cons (.tensor [b, s, dModel] (.real .all)) fo1
  let sQ := ValueSplit.dotGeneral qkvProjSpec rfl
    ⟨qkvProjSpec_outputShape? b s dModel numHeads headDim⟩ f2
    (ValueSplit.var tr2 f2 (.head : Var c2 xTy) (firstOrderVar fo2 .head) rfl)
    (ValueSplit.projectFirst (leftTracked := trivial) (rightTracked := kvoTr) f2
      (ValueSplit.var tr2 f2 (.tail .head : Var c2 mTy) (firstOrderVar fo2 (.tail .head)) rfl))
  let c3 := qkvTy :: c2
  let tr3 : TrackedCtx c3 := ⟨trivial, tr2⟩
  let f3 : SumFree (ctxTy c3) := .product (.tensor [b, s, numHeads, headDim] (.real .all)) f2
  let fo3 := FirstOrderContext.cons (.tensor [b, s, numHeads, headDim] (.real .all)) fo2
  let sK := ValueSplit.dotGeneral qkvProjSpec rfl
    ⟨qkvProjSpec_outputShape? b s dModel numHeads headDim⟩ f3
    (ValueSplit.var tr3 f3 (.tail .head : Var c3 xTy) (firstOrderVar fo3 (.tail .head)) rfl)
    (ValueSplit.projectFirst (leftTracked := trivial) (rightTracked := voTr) f3
      (ValueSplit.projectSecond (leftTracked := trivial) (rightTracked := kvoTr) f3
        (ValueSplit.var tr3 f3 (.tail (.tail .head) : Var c3 mTy)
          (firstOrderVar fo3 (.tail (.tail .head))) rfl)))
  let c4 := qkvTy :: c3
  let tr4 : TrackedCtx c4 := ⟨trivial, tr3⟩
  let f4 : SumFree (ctxTy c4) := .product (.tensor [b, s, numHeads, headDim] (.real .all)) f3
  let fo4 := FirstOrderContext.cons (.tensor [b, s, numHeads, headDim] (.real .all)) fo3
  let sV := ValueSplit.dotGeneral qkvProjSpec rfl
    ⟨qkvProjSpec_outputShape? b s dModel numHeads headDim⟩ f4
    (ValueSplit.var tr4 f4 (.tail (.tail .head) : Var c4 xTy)
      (firstOrderVar fo4 (.tail (.tail .head))) rfl)
    (ValueSplit.projectFirst (leftTracked := trivial) (rightTracked := trivial) f4
      (ValueSplit.projectSecond (leftTracked := trivial) (rightTracked := voTr) f4
        (ValueSplit.projectSecond (leftTracked := trivial) (rightTracked := kvoTr) f4
          (ValueSplit.var tr4 f4 (.tail (.tail (.tail .head)) : Var c4 mTy)
            (firstOrderVar fo4 (.tail (.tail (.tail .head)))) rfl))))
  let c5 := qkvTy :: c4
  let tr5 : TrackedCtx c5 := ⟨trivial, tr4⟩
  let f5 : SumFree (ctxTy c5) := .product (.tensor [b, s, numHeads, headDim] (.real .all)) f4
  let fo5 := FirstOrderContext.cons (.tensor [b, s, numHeads, headDim] (.real .all)) fo4
  let sAttn := valueSplitAttentionBshd f5 fo5 attnEps
    (ValueSplit.var tr5 f5 (.tail (.tail .head) : Var c5 qkvTy)
      (firstOrderVar fo5 (.tail (.tail .head))) rfl)
    (ValueSplit.var tr5 f5 (.tail .head : Var c5 qkvTy)
      (firstOrderVar fo5 (.tail .head)) rfl)
    (ValueSplit.var tr5 f5 (.head : Var c5 qkvTy)
      (firstOrderVar fo5 .head) rfl)
  let c6 := outAttnTy :: c5
  let tr6 : TrackedCtx c6 := ⟨trivial, tr5⟩
  let f6 : SumFree (ctxTy c6) := .product (.tensor [b, numHeads, s, headDim] (.real .all)) f5
  let fo6 := FirstOrderContext.cons (.tensor [b, numHeads, s, headDim] (.real .all)) fo5
  let sOut := ValueSplit.dotGeneral outProjSpec rfl
    ⟨outProjSpec_outputShape? b numHeads s headDim dModel⟩ f6
    (ValueSplit.var tr6 f6 (.head : Var c6 outAttnTy) (firstOrderVar fo6 .head) rfl)
    (ValueSplit.projectSecond (leftTracked := trivial) (rightTracked := trivial) f6
      (ValueSplit.projectSecond (leftTracked := trivial) (rightTracked := voTr) f6
        (ValueSplit.projectSecond (leftTracked := trivial) (rightTracked := kvoTr) f6
          (ValueSplit.var tr6 f6 (.tail (.tail (.tail (.tail (.tail .head)))) : Var c6 mTy)
            (firstOrderVar fo6 (.tail (.tail (.tail (.tail (.tail .head)))))) rfl))))
  let sL5 := ValueSplit.letIn f5 sAttn sOut
  let sL4 := ValueSplit.letIn f4 sV sL5
  let sL3 := ValueSplit.letIn f3 sK sL4
  let sL2 := ValueSplit.letIn f2 sQ sL3
  let sL1 := ValueSplit.letIn f1 sXNormW sL2
  ValueSplit.letIn ctxFree sProj sL1 (multiHeadAttentionSublayer_pure attnEps projPure xNormPure)

/-- Compositional `ValueSplit` for `causalMultiHeadAttentionSublayer`. -/
noncomputable def valueSplitCausalMultiHeadAttentionSublayer {context : Ctx}
    {b s dModel numHeads headDim : Nat}
    {tracked : TrackedCtx context} (ctxFree : SumFree (ctxTy context))
    (ctxFO : FirstOrderContext context)
    {proj : Val context (MultiHeadProjParams dModel numHeads headDim)} {projPure : Pure proj}
    {xNorm : Val context (.tensor [b, s, dModel] (.real .all))} {xNormPure : Pure xNorm}
    {mask : Val context (.tensor [s, s] (.real .nonneg))} {maskPure : Pure mask}
    (attnEps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩)
    (sProj : ValueSplit tracked (multiHeadProjTracked dModel numHeads headDim) proj projPure)
    (sXNorm : ValueSplit tracked trivial xNorm xNormPure)
    (sMask : ValueSplit tracked trivial mask maskPure) :
    ValueSplit tracked (trivial : Tracked (.tensor [b, s, dModel] (.real .all)))
      (causalMultiHeadAttentionSublayer proj xNorm mask attnEps)
      (causalMultiHeadAttentionSublayer_pure attnEps projPure xNormPure maskPure) :=
  let maskTy := Ty.tensor [s, s] (.real .nonneg)
  let mTy := MultiHeadProjParams dModel numHeads headDim
  let mTr := multiHeadProjTracked dModel numHeads headDim
  let kvoTy := Ty.product (.tensor [dModel, numHeads, headDim] (.real .all))
    (.product (.tensor [dModel, numHeads, headDim] (.real .all))
      (.tensor [numHeads, headDim, dModel] (.real .all)))
  let voTy := Ty.product (.tensor [dModel, numHeads, headDim] (.real .all))
    (.tensor [numHeads, headDim, dModel] (.real .all))
  let kvoTr : Tracked kvoTy := ⟨trivial, ⟨trivial, trivial⟩⟩
  let voTr : Tracked voTy := ⟨trivial, trivial⟩
  let xTy := Ty.tensor [b, s, dModel] (.real .all)
  let qkvTy := Ty.tensor [b, s, numHeads, headDim] (.real .all)
  let outAttnTy := Ty.tensor [b, numHeads, s, headDim] (.real .all)
  let c0 := maskTy :: context
  let tr0 : TrackedCtx c0 := ⟨trivial, tracked⟩
  let f0 : SumFree (ctxTy c0) := .product (.tensor [s, s] (.real .nonneg)) ctxFree
  let fo0 := FirstOrderContext.cons (.tensor [s, s] (.real .nonneg)) ctxFO
  let sProjW := valueSplitWeaken ctxFree maskTy (.tensor [s, s] (.real .nonneg)) trivial sProj
  let c1 := mTy :: c0
  let tr1 : TrackedCtx c1 := ⟨mTr, tr0⟩
  let f1 : SumFree (ctxTy c1) := .product sProj.free f0
  let fo1 := FirstOrderContext.cons sProj.firstOrder fo0
  let sXNormW := valueSplitWeaken2 ctxFree
    maskTy (.tensor [s, s] (.real .nonneg)) trivial
    mTy sProj.free mTr sXNorm
  let c2 := xTy :: c1
  let tr2 : TrackedCtx c2 := ⟨trivial, tr1⟩
  let f2 : SumFree (ctxTy c2) := .product (.tensor [b, s, dModel] (.real .all)) f1
  let fo2 := FirstOrderContext.cons (.tensor [b, s, dModel] (.real .all)) fo1
  let sQ := ValueSplit.dotGeneral qkvProjSpec rfl
    ⟨qkvProjSpec_outputShape? b s dModel numHeads headDim⟩ f2
    (ValueSplit.var tr2 f2 (.head : Var c2 xTy) (firstOrderVar fo2 .head) rfl)
    (ValueSplit.projectFirst (leftTracked := trivial) (rightTracked := kvoTr) f2
      (ValueSplit.var tr2 f2 (.tail .head : Var c2 mTy) (firstOrderVar fo2 (.tail .head)) rfl))
  let c3 := qkvTy :: c2
  let tr3 : TrackedCtx c3 := ⟨trivial, tr2⟩
  let f3 : SumFree (ctxTy c3) := .product (.tensor [b, s, numHeads, headDim] (.real .all)) f2
  let fo3 := FirstOrderContext.cons (.tensor [b, s, numHeads, headDim] (.real .all)) fo2
  let sK := ValueSplit.dotGeneral qkvProjSpec rfl
    ⟨qkvProjSpec_outputShape? b s dModel numHeads headDim⟩ f3
    (ValueSplit.var tr3 f3 (.tail .head : Var c3 xTy) (firstOrderVar fo3 (.tail .head)) rfl)
    (ValueSplit.projectFirst (leftTracked := trivial) (rightTracked := voTr) f3
      (ValueSplit.projectSecond (leftTracked := trivial) (rightTracked := kvoTr) f3
        (ValueSplit.var tr3 f3 (.tail (.tail .head) : Var c3 mTy)
          (firstOrderVar fo3 (.tail (.tail .head))) rfl)))
  let c4 := qkvTy :: c3
  let tr4 : TrackedCtx c4 := ⟨trivial, tr3⟩
  let f4 : SumFree (ctxTy c4) := .product (.tensor [b, s, numHeads, headDim] (.real .all)) f3
  let fo4 := FirstOrderContext.cons (.tensor [b, s, numHeads, headDim] (.real .all)) fo3
  let sV := ValueSplit.dotGeneral qkvProjSpec rfl
    ⟨qkvProjSpec_outputShape? b s dModel numHeads headDim⟩ f4
    (ValueSplit.var tr4 f4 (.tail (.tail .head) : Var c4 xTy)
      (firstOrderVar fo4 (.tail (.tail .head))) rfl)
    (ValueSplit.projectFirst (leftTracked := trivial) (rightTracked := trivial) f4
      (ValueSplit.projectSecond (leftTracked := trivial) (rightTracked := voTr) f4
        (ValueSplit.projectSecond (leftTracked := trivial) (rightTracked := kvoTr) f4
          (ValueSplit.var tr4 f4 (.tail (.tail (.tail .head)) : Var c4 mTy)
            (firstOrderVar fo4 (.tail (.tail (.tail .head)))) rfl))))
  let c5 := qkvTy :: c4
  let tr5 : TrackedCtx c5 := ⟨trivial, tr4⟩
  let f5 : SumFree (ctxTy c5) := .product (.tensor [b, s, numHeads, headDim] (.real .all)) f4
  let fo5 := FirstOrderContext.cons (.tensor [b, s, numHeads, headDim] (.real .all)) fo4
  let sMask5 := ValueSplit.var tr5 f5
    (.tail (.tail (.tail (.tail (.tail .head)))) : Var c5 maskTy)
    (firstOrderVar fo5 (.tail (.tail (.tail (.tail (.tail .head)))))) rfl
  let sAttn := valueSplitCausalAttentionBshd f5 fo5 attnEps
    (ValueSplit.var tr5 f5 (.tail (.tail .head) : Var c5 qkvTy)
      (firstOrderVar fo5 (.tail (.tail .head))) rfl)
    (ValueSplit.var tr5 f5 (.tail .head : Var c5 qkvTy)
      (firstOrderVar fo5 (.tail .head)) rfl)
    (ValueSplit.var tr5 f5 (.head : Var c5 qkvTy)
      (firstOrderVar fo5 .head) rfl)
    sMask5
  let c6 := outAttnTy :: c5
  let tr6 : TrackedCtx c6 := ⟨trivial, tr5⟩
  let f6 : SumFree (ctxTy c6) := .product (.tensor [b, numHeads, s, headDim] (.real .all)) f5
  let fo6 := FirstOrderContext.cons (.tensor [b, numHeads, s, headDim] (.real .all)) fo5
  let sOut := ValueSplit.dotGeneral outProjSpec rfl
    ⟨outProjSpec_outputShape? b numHeads s headDim dModel⟩ f6
    (ValueSplit.var tr6 f6 (.head : Var c6 outAttnTy) (firstOrderVar fo6 .head) rfl)
    (ValueSplit.projectSecond (leftTracked := trivial) (rightTracked := trivial) f6
      (ValueSplit.projectSecond (leftTracked := trivial) (rightTracked := voTr) f6
        (ValueSplit.projectSecond (leftTracked := trivial) (rightTracked := kvoTr) f6
          (ValueSplit.var tr6 f6 (.tail (.tail (.tail (.tail (.tail .head)))) : Var c6 mTy)
            (firstOrderVar fo6 (.tail (.tail (.tail (.tail (.tail .head)))))) rfl))))
  ValueSplit.letIn ctxFree sMask
    (ValueSplit.letIn f0 sProjW
      (ValueSplit.letIn f1 sXNormW
        (ValueSplit.letIn f2 sQ
          (ValueSplit.letIn f3 sK
            (ValueSplit.letIn f4 sV
              (ValueSplit.letIn f5 sAttn sOut))))))
    (causalMultiHeadAttentionSublayer_pure attnEps projPure xNormPure maskPure)

/-- Compositional `ValueSplit` for `seqLinear3D`. -/
noncomputable def valueSplitSeqLinear3D {context : Ctx} {b s inDim outDim : Nat}
    {tracked : TrackedCtx context} (ctxFree : SumFree (ctxTy context))
    (ctxFO : FirstOrderContext context)
    {params : Val context (BatchedLinearParams inDim outDim)} {paramsPure : Pure params}
    {x : Val context (.tensor [b, s, inDim] (.real .all))} {xPure : Pure x}
    (sParams : ValueSplit tracked (⟨trivial, trivial⟩ : Tracked (BatchedLinearParams inDim outDim))
      params paramsPure)
    (sX : ValueSplit tracked trivial x xPure) :
    ValueSplit tracked (trivial : Tracked (.tensor [b, s, outDim] (.real .all)))
      (seqLinear3D params x) (seqLinear3D_pure paramsPure xPure) :=
  let pTy := BatchedLinearParams inDim outDim
  let c1 := pTy :: context
  let tr1 : TrackedCtx c1 := ⟨⟨trivial, trivial⟩, tracked⟩
  let f1 : SumFree (ctxTy c1) := .product sParams.free ctxFree
  let fo1 := FirstOrderContext.cons sParams.firstOrder ctxFO
  let sP1 := ValueSplit.var tr1 f1 (.head : Var c1 pTy) (firstOrderVar fo1 .head) rfl
  let sXW := valueSplitWeaken ctxFree pTy sParams.free ⟨trivial, trivial⟩ sX
  let sMat := ValueSplit.dotGeneral seqLinearSpec rfl ⟨seqLinearSpec_outputShape? b s inDim outDim⟩
    f1 sXW (ValueSplit.projectFirst (leftTracked := trivial) (rightTracked := trivial) f1 sP1)
  let c1i := Ty.index [b, s, 1] :: c1
  let tr1i : TrackedCtx c1i := ⟨trivial, tr1⟩
  let f1i : SumFree (ctxTy c1i) := .product (.index [b, s, 1]) f1
  let sOnes : ValueSplit tr1 trivial (tensorConst [b, s, 1] .all ⟨1, rfl⟩) rfl :=
    ValueSplit.tabulate (context := c1) (shape := [b, s, 1]) (element := .real .all) f1
      (ValueSplit.literal tr1i trivial f1i (.real .all) ⟨1, rfl⟩)
  let sBias := ValueSplit.dotGeneral broadcast3DSpec rfl
    ⟨broadcast3DSpec_outputShape? b s outDim⟩ f1 sOnes
    (ValueSplit.projectSecond (leftTracked := trivial) (rightTracked := trivial) f1 sP1)
  ValueSplit.letIn ctxFree sParams (valueSplitTensorAdd f1 fo1 sMat sBias)
    (seqLinear3D_pure paramsPure xPure)

/-- Compositional `ValueSplit` for `seqMlp3D`. -/
noncomputable def valueSplitSeqMlp3D {context : Ctx} {b s dModel mlpHidden : Nat}
    {tracked : TrackedCtx context} (ctxFree : SumFree (ctxTy context))
    (ctxFO : FirstOrderContext context)
    {params : Val context (SeqMLPParams dModel mlpHidden)} {paramsPure : Pure params}
    {x : Val context (.tensor [b, s, dModel] (.real .all))} {xPure : Pure x}
    (sParams : ValueSplit tracked (seqMlpTracked dModel mlpHidden) params paramsPure)
    (sX : ValueSplit tracked trivial x xPure) :
    ValueSplit tracked (trivial : Tracked (.tensor [b, s, dModel] (.real .all)))
      (seqMlp3D params x) (seqMlp3D_pure paramsPure xPure) :=
  let pTy := SeqMLPParams dModel mlpHidden
  let pTr := seqMlpTracked dModel mlpHidden
  let l1Tr : Tracked (BatchedLinearParams dModel mlpHidden) := ⟨trivial, trivial⟩
  let l2Tr : Tracked (BatchedLinearParams mlpHidden dModel) := ⟨trivial, trivial⟩
  let hTy := Ty.tensor [b, s, mlpHidden] (.real .all)
  let c1 := pTy :: context
  let tr1 : TrackedCtx c1 := ⟨pTr, tracked⟩
  let f1 : SumFree (ctxTy c1) := .product sParams.free ctxFree
  let fo1 := FirstOrderContext.cons sParams.firstOrder ctxFO
  let sP1 := ValueSplit.var tr1 f1 (.head : Var c1 pTy) (firstOrderVar fo1 .head) rfl
  let sXW := valueSplitWeaken ctxFree pTy sParams.free pTr sX
  let sLin1 := valueSplitSeqLinear3D f1 fo1
    (ValueSplit.projectFirst (leftTracked := l1Tr) (rightTracked := l2Tr) f1 sP1)
    sXW
  let c1i := Ty.index [b, s, mlpHidden] :: c1
  let tr1i : TrackedCtx c1i := ⟨trivial, tr1⟩
  let f1i : SumFree (ctxTy c1i) := .product (.index [b, s, mlpHidden]) f1
  let fo1i := FirstOrderContext.cons (.index [b, s, mlpHidden]) fo1
  let sHidden := ValueSplit.tabulate (context := c1) (shape := [b, s, mlpHidden])
    (element := .real .all) f1
    (ValueSplit.tanh f1i
      (ValueSplit.tensorIndex f1i
        (valueSplitWeaken f1 (.index [b, s, mlpHidden]) (.index [b, s, mlpHidden]) trivial sLin1)
        (ValueSplit.var tr1i f1i (.head : Var c1i (.index [b, s, mlpHidden]))
          (firstOrderVar fo1i .head) rfl)))
  let c2 := hTy :: c1
  let tr2 : TrackedCtx c2 := ⟨trivial, tr1⟩
  let f2 : SumFree (ctxTy c2) := .product (.tensor [b, s, mlpHidden] (.real .all)) f1
  let fo2 := FirstOrderContext.cons (.tensor [b, s, mlpHidden] (.real .all)) fo1
  let sP2 := ValueSplit.var tr2 f2 (.tail .head : Var c2 pTy) (firstOrderVar fo2 (.tail .head)) rfl
  let sH2 := ValueSplit.var tr2 f2 (.head : Var c2 hTy) (firstOrderVar fo2 .head) rfl
  let sLin2 := valueSplitSeqLinear3D f2 fo2
    (ValueSplit.projectSecond (leftTracked := l1Tr) (rightTracked := l2Tr) f2 sP2)
    sH2
  ValueSplit.letIn ctxFree sParams (ValueSplit.letIn f1 sHidden sLin2)
    (seqMlp3D_pure paramsPure xPure)

/-- Compositional `ValueSplit` for a full `transformerBlock` from `ValueSplit`s
of its parameters and input `x`. Keeps `attentionBshd`'s `recompute` boundary
intact so `[B, H, S, S]` attention matrices stay completely off the primal tape. -/
@[trust_claim] noncomputable def valueSplitTransformerBlock {context : Ctx}
    {b s dModel numHeads headDim mlpHidden : Nat}
    {tracked : TrackedCtx context} (ctxFree : SumFree (ctxTy context))
    (ctxFO : FirstOrderContext context)
    {params : Val context (TransformerBlockParams dModel numHeads headDim mlpHidden)}
    {paramsPure : Pure params}
    {x : Val context (.tensor [b, s, dModel] (.real .all))} {xPure : Pure x}
    (normEps : Domain.RatIn .positive := defaultEps)
    (attnEps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩)
    (sParams : ValueSplit tracked (transformerBlockTracked dModel numHeads headDim mlpHidden) params paramsPure)
    (sX : ValueSplit tracked trivial x xPure) :
    ValueSplit tracked (trivial : Tracked (.tensor [b, s, dModel] (.real .all)))
      (transformerBlock params x normEps attnEps)
      (transformerBlock_pure normEps attnEps paramsPure xPure) :=
  let pTy := TransformerBlockParams dModel numHeads headDim mlpHidden
  let pTr := transformerBlockTracked dModel numHeads headDim mlpHidden
  let xTy := Ty.tensor [b, s, dModel] (.real .all)
  let c1 := pTy :: context
  let tr1 : TrackedCtx c1 := ⟨pTr, tracked⟩
  let f1 : SumFree (ctxTy c1) := .product sParams.free ctxFree
  let fo1 := FirstOrderContext.cons sParams.firstOrder ctxFO
  let sXW := valueSplitWeaken ctxFree pTy sParams.free pTr sX
  let c2 := xTy :: c1
  let tr2 : TrackedCtx c2 := ⟨trivial, tr1⟩
  let f2 : SumFree (ctxTy c2) := .product (.tensor [b, s, dModel] (.real .all)) f1
  let fo2 := FirstOrderContext.cons (.tensor [b, s, dModel] (.real .all)) fo1
  let sP2 := ValueSplit.var tr2 f2 (.tail .head : Var c2 pTy) (firstOrderVar fo2 (.tail .head)) rfl
  let sX2 := ValueSplit.var tr2 f2 (.head : Var c2 xTy) (firstOrderVar fo2 .head) rfl
  let sNorm1Scale := ValueSplit.projectFirst (leftTracked := trivial)
    (rightTracked := multiHeadProjTracked dModel numHeads headDim)
    f2 (ValueSplit.projectFirst
      (leftTracked := (⟨trivial, multiHeadProjTracked dModel numHeads headDim⟩ :
        Tracked (.product (BatchedRMSNormParams dModel) (MultiHeadProjParams dModel numHeads headDim))))
      (rightTracked := (⟨trivial, seqMlpTracked dModel mlpHidden⟩ :
        Tracked (.product (BatchedRMSNormParams dModel) (SeqMLPParams dModel mlpHidden))))
      f2 sP2)
  let sNorm1 := valueSplitRmsNorm3D f2 fo2 normEps sNorm1Scale sX2
  let c3 := xTy :: c2
  let tr3 : TrackedCtx c3 := ⟨trivial, tr2⟩
  let f3 : SumFree (ctxTy c3) := .product (.tensor [b, s, dModel] (.real .all)) f2
  let fo3 := FirstOrderContext.cons (.tensor [b, s, dModel] (.real .all)) fo2
  let sP3 := ValueSplit.var tr3 f3 (.tail (.tail .head) : Var c3 pTy)
    (firstOrderVar fo3 (.tail (.tail .head))) rfl
  let sAttnProj := ValueSplit.projectSecond (leftTracked := trivial)
    (rightTracked := multiHeadProjTracked dModel numHeads headDim)
    f3 (ValueSplit.projectFirst
      (leftTracked := (⟨trivial, multiHeadProjTracked dModel numHeads headDim⟩ :
        Tracked (.product (BatchedRMSNormParams dModel) (MultiHeadProjParams dModel numHeads headDim))))
      (rightTracked := (⟨trivial, seqMlpTracked dModel mlpHidden⟩ :
        Tracked (.product (BatchedRMSNormParams dModel) (SeqMLPParams dModel mlpHidden))))
      f3 sP3)
  let sAttnResid := valueSplitTensorAdd f3 fo3
    (ValueSplit.var tr3 f3 (.tail .head : Var c3 xTy) (firstOrderVar fo3 (.tail .head)) rfl)
    (valueSplitMultiHeadAttentionSublayer f3 fo3 attnEps sAttnProj
      (ValueSplit.var tr3 f3 (.head : Var c3 xTy) (firstOrderVar fo3 .head) rfl))
  let c4 := xTy :: c3
  let tr4 : TrackedCtx c4 := ⟨trivial, tr3⟩
  let f4 : SumFree (ctxTy c4) := .product (.tensor [b, s, dModel] (.real .all)) f3
  let fo4 := FirstOrderContext.cons (.tensor [b, s, dModel] (.real .all)) fo3
  let sP4 := ValueSplit.var tr4 f4 (.tail (.tail (.tail .head)) : Var c4 pTy)
    (firstOrderVar fo4 (.tail (.tail (.tail .head)))) rfl
  let sH1 := ValueSplit.var tr4 f4 (.head : Var c4 xTy) (firstOrderVar fo4 .head) rfl
  let sNorm2Scale := ValueSplit.projectFirst (leftTracked := trivial)
    (rightTracked := seqMlpTracked dModel mlpHidden)
    f4 (ValueSplit.projectSecond
      (leftTracked := (⟨trivial, multiHeadProjTracked dModel numHeads headDim⟩ :
        Tracked (.product (BatchedRMSNormParams dModel) (MultiHeadProjParams dModel numHeads headDim))))
      (rightTracked := (⟨trivial, seqMlpTracked dModel mlpHidden⟩ :
        Tracked (.product (BatchedRMSNormParams dModel) (SeqMLPParams dModel mlpHidden))))
      f4 sP4)
  let sNorm2 := valueSplitRmsNorm3D f4 fo4 normEps sNorm2Scale sH1
  let c5 := xTy :: c4
  let tr5 : TrackedCtx c5 := ⟨trivial, tr4⟩
  let f5 : SumFree (ctxTy c5) := .product (.tensor [b, s, dModel] (.real .all)) f4
  let fo5 := FirstOrderContext.cons (.tensor [b, s, dModel] (.real .all)) fo4
  let sP5 := ValueSplit.var tr5 f5 (.tail (.tail (.tail (.tail .head))) : Var c5 pTy)
    (firstOrderVar fo5 (.tail (.tail (.tail (.tail .head))))) rfl
  let sMlpParams := ValueSplit.projectSecond (leftTracked := trivial)
    (rightTracked := seqMlpTracked dModel mlpHidden)
    f5 (ValueSplit.projectSecond
      (leftTracked := (⟨trivial, multiHeadProjTracked dModel numHeads headDim⟩ :
        Tracked (.product (BatchedRMSNormParams dModel) (MultiHeadProjParams dModel numHeads headDim))))
      (rightTracked := (⟨trivial, seqMlpTracked dModel mlpHidden⟩ :
        Tracked (.product (BatchedRMSNormParams dModel) (SeqMLPParams dModel mlpHidden))))
      f5 sP5)
  let sMlpResid := valueSplitTensorAdd f5 fo5
    (ValueSplit.var tr5 f5 (.tail .head : Var c5 xTy) (firstOrderVar fo5 (.tail .head)) rfl)
    (valueSplitSeqMlp3D f5 fo5 sMlpParams
      (ValueSplit.var tr5 f5 (.head : Var c5 xTy) (firstOrderVar fo5 .head) rfl))
  let sL4 := ValueSplit.letIn f4 sNorm2 sMlpResid
  let sL3 := ValueSplit.letIn f3 sAttnResid sL4
  let sL2 := ValueSplit.letIn f2 sNorm1 sL3
  let sL1 := ValueSplit.letIn f1 sXW sL2
  ValueSplit.letIn ctxFree sParams sL1 (transformerBlock_pure normEps attnEps paramsPure xPure)

/-- Compositional `ValueSplit` for a full autoregressive `causalTransformerBlock`
keeping `[B, H, S, S]` attention matrices completely off the primal tape. -/
@[trust_claim] noncomputable def valueSplitCausalTransformerBlock {context : Ctx}
    {b s dModel numHeads headDim mlpHidden : Nat}
    {tracked : TrackedCtx context} (ctxFree : SumFree (ctxTy context))
    (ctxFO : FirstOrderContext context)
    {params : Val context (TransformerBlockParams dModel numHeads headDim mlpHidden)}
    {paramsPure : Pure params}
    {x : Val context (.tensor [b, s, dModel] (.real .all))} {xPure : Pure x}
    {mask : Val context (.tensor [s, s] (.real .nonneg))} {maskPure : Pure mask}
    (normEps : Domain.RatIn .positive := defaultEps)
    (attnEps : Domain.RatIn .positive := ⟨1 / 1000000, by decide +kernel⟩)
    (sParams : ValueSplit tracked (transformerBlockTracked dModel numHeads headDim mlpHidden) params paramsPure)
    (sX : ValueSplit tracked trivial x xPure)
    (sMask : ValueSplit tracked trivial mask maskPure) :
    ValueSplit tracked (trivial : Tracked (.tensor [b, s, dModel] (.real .all)))
      (causalTransformerBlock params x mask normEps attnEps)
      (causalTransformerBlock_pure normEps attnEps paramsPure xPure maskPure) :=
  let maskTy := Ty.tensor [s, s] (.real .nonneg)
  let pTy := TransformerBlockParams dModel numHeads headDim mlpHidden
  let pTr := transformerBlockTracked dModel numHeads headDim mlpHidden
  let xTy := Ty.tensor [b, s, dModel] (.real .all)
  let c0 := maskTy :: context
  let tr0 : TrackedCtx c0 := ⟨trivial, tracked⟩
  let f0 : SumFree (ctxTy c0) := .product (.tensor [s, s] (.real .nonneg)) ctxFree
  let fo0 := FirstOrderContext.cons (.tensor [s, s] (.real .nonneg)) ctxFO
  let sParamsW := valueSplitWeaken ctxFree maskTy (.tensor [s, s] (.real .nonneg)) trivial sParams
  let c1 := pTy :: c0
  let tr1 : TrackedCtx c1 := ⟨pTr, tr0⟩
  let f1 : SumFree (ctxTy c1) := .product sParams.free f0
  let fo1 := FirstOrderContext.cons sParams.firstOrder fo0
  let sXW := valueSplitWeaken2 ctxFree
    maskTy (.tensor [s, s] (.real .nonneg)) trivial
    pTy sParams.free pTr sX
  let c2 := xTy :: c1
  let tr2 : TrackedCtx c2 := ⟨trivial, tr1⟩
  let f2 : SumFree (ctxTy c2) := .product (.tensor [b, s, dModel] (.real .all)) f1
  let fo2 := FirstOrderContext.cons (.tensor [b, s, dModel] (.real .all)) fo1
  let sP2 := ValueSplit.var tr2 f2 (.tail .head : Var c2 pTy) (firstOrderVar fo2 (.tail .head)) rfl
  let sX2 := ValueSplit.var tr2 f2 (.head : Var c2 xTy) (firstOrderVar fo2 .head) rfl
  let sNorm1Scale := ValueSplit.projectFirst (leftTracked := trivial)
    (rightTracked := multiHeadProjTracked dModel numHeads headDim)
    f2 (ValueSplit.projectFirst
      (leftTracked := (⟨trivial, multiHeadProjTracked dModel numHeads headDim⟩ :
        Tracked (.product (BatchedRMSNormParams dModel) (MultiHeadProjParams dModel numHeads headDim))))
      (rightTracked := (⟨trivial, seqMlpTracked dModel mlpHidden⟩ :
        Tracked (.product (BatchedRMSNormParams dModel) (SeqMLPParams dModel mlpHidden))))
      f2 sP2)
  let sNorm1 := valueSplitRmsNorm3D f2 fo2 normEps sNorm1Scale sX2
  let c3 := xTy :: c2
  let tr3 : TrackedCtx c3 := ⟨trivial, tr2⟩
  let f3 : SumFree (ctxTy c3) := .product (.tensor [b, s, dModel] (.real .all)) f2
  let fo3 := FirstOrderContext.cons (.tensor [b, s, dModel] (.real .all)) fo2
  let sP3 := ValueSplit.var tr3 f3 (.tail (.tail .head) : Var c3 pTy)
    (firstOrderVar fo3 (.tail (.tail .head))) rfl
  let sM3 := ValueSplit.var tr3 f3 (.tail (.tail (.tail .head)) : Var c3 maskTy)
    (firstOrderVar fo3 (.tail (.tail (.tail .head)))) rfl
  let sAttnProj := ValueSplit.projectSecond (leftTracked := trivial)
    (rightTracked := multiHeadProjTracked dModel numHeads headDim)
    f3 (ValueSplit.projectFirst
      (leftTracked := (⟨trivial, multiHeadProjTracked dModel numHeads headDim⟩ :
        Tracked (.product (BatchedRMSNormParams dModel) (MultiHeadProjParams dModel numHeads headDim))))
      (rightTracked := (⟨trivial, seqMlpTracked dModel mlpHidden⟩ :
        Tracked (.product (BatchedRMSNormParams dModel) (SeqMLPParams dModel mlpHidden))))
      f3 sP3)
  let sAttnResid := valueSplitTensorAdd f3 fo3
    (ValueSplit.var tr3 f3 (.tail .head : Var c3 xTy) (firstOrderVar fo3 (.tail .head)) rfl)
    (valueSplitCausalMultiHeadAttentionSublayer f3 fo3 attnEps sAttnProj
      (ValueSplit.var tr3 f3 (.head : Var c3 xTy) (firstOrderVar fo3 .head) rfl) sM3)
  let c4 := xTy :: c3
  let tr4 : TrackedCtx c4 := ⟨trivial, tr3⟩
  let f4 : SumFree (ctxTy c4) := .product (.tensor [b, s, dModel] (.real .all)) f3
  let fo4 := FirstOrderContext.cons (.tensor [b, s, dModel] (.real .all)) fo3
  let sP4 := ValueSplit.var tr4 f4 (.tail (.tail (.tail .head)) : Var c4 pTy)
    (firstOrderVar fo4 (.tail (.tail (.tail .head)))) rfl
  let sH1 := ValueSplit.var tr4 f4 (.head : Var c4 xTy) (firstOrderVar fo4 .head) rfl
  let sNorm2Scale := ValueSplit.projectFirst (leftTracked := trivial)
    (rightTracked := seqMlpTracked dModel mlpHidden)
    f4 (ValueSplit.projectSecond
      (leftTracked := (⟨trivial, multiHeadProjTracked dModel numHeads headDim⟩ :
        Tracked (.product (BatchedRMSNormParams dModel) (MultiHeadProjParams dModel numHeads headDim))))
      (rightTracked := (⟨trivial, seqMlpTracked dModel mlpHidden⟩ :
        Tracked (.product (BatchedRMSNormParams dModel) (SeqMLPParams dModel mlpHidden))))
      f4 sP4)
  let sNorm2 := valueSplitRmsNorm3D f4 fo4 normEps sNorm2Scale sH1
  let c5 := xTy :: c4
  let tr5 : TrackedCtx c5 := ⟨trivial, tr4⟩
  let f5 : SumFree (ctxTy c5) := .product (.tensor [b, s, dModel] (.real .all)) f4
  let fo5 := FirstOrderContext.cons (.tensor [b, s, dModel] (.real .all)) fo4
  let sP5 := ValueSplit.var tr5 f5 (.tail (.tail (.tail (.tail .head))) : Var c5 pTy)
    (firstOrderVar fo5 (.tail (.tail (.tail (.tail .head))))) rfl
  let sMlpParams := ValueSplit.projectSecond (leftTracked := trivial)
    (rightTracked := seqMlpTracked dModel mlpHidden)
    f5 (ValueSplit.projectSecond
      (leftTracked := (⟨trivial, multiHeadProjTracked dModel numHeads headDim⟩ :
        Tracked (.product (BatchedRMSNormParams dModel) (MultiHeadProjParams dModel numHeads headDim))))
      (rightTracked := (⟨trivial, seqMlpTracked dModel mlpHidden⟩ :
        Tracked (.product (BatchedRMSNormParams dModel) (SeqMLPParams dModel mlpHidden))))
      f5 sP5)
  let sMlpResid := valueSplitTensorAdd f5 fo5
    (ValueSplit.var tr5 f5 (.tail .head : Var c5 xTy) (firstOrderVar fo5 (.tail .head)) rfl)
    (valueSplitSeqMlp3D f5 fo5 sMlpParams
      (ValueSplit.var tr5 f5 (.head : Var c5 xTy) (firstOrderVar fo5 .head) rfl))
  ValueSplit.letIn ctxFree sMask
    (ValueSplit.letIn f0 sParamsW
      (ValueSplit.letIn f1 sXW
        (ValueSplit.letIn f2 sNorm1
          (ValueSplit.letIn f3 sAttnResid
            (ValueSplit.letIn f4 sNorm2 sMlpResid)))))
    (causalTransformerBlock_pure normEps attnEps paramsPure xPure maskPure)

end RePPL.NN.Attention
