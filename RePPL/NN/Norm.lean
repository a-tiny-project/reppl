module

import RePPL.Ch.Syntax.EvalSimp
public import RePPL.NN.Linear
public import RePPL.Inference.ADEV.Reverse.Unzip.Value
public import RePPL.Inference.ADEV.Reverse.Unzip.Auto
meta import RePPL.Ch.Surface.Notation
meta import Trust.Claim

@[expose] public section

/-! # Typed `λCh` normalization layers (`RMSNorm` and `LayerNorm`)

Provides `RMSNormParams` / `LayerNormParams` (1D, 2D batched, and 3D sequence
variants) with `Euclidean` instances and strictly positive `eps : Domain.RatIn
.positive` variance denominators guaranteed by construction without runtime
`classify` casts.

Uses the exact algebraic identity `mean_k(eps/2 + x_k^2) + eps/2 = mean_k(x_k^2) + eps`
by lifting `sqPlusHalfEps eps x` into `ℝ≥0^shape` once via a strictly positive
`toNNReal`. That keeps every subsequent reduction, `dotGeneral`, `sqrt`, and
`div` inside standard `.nonneg`/`.positive` domains and yields compositional
zero-`sorry` `ValueSplit` witnesses for 1D, 2D, and 3D `RMSNorm` and
`LayerNorm`. -/

set_option autoImplicit false

namespace RePPL.NN.Norm

open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Domain RePPL.Ch.Carrier.Space
open RePPL.Inference.ADEV
open RePPL.Inference.ADEV.Requests.Directional
open RePPL.Inference.ADEV.Reverse.Interface
open RePPL.Inference.ADEV.Reverse.Linear
open RePPL.Inference.ADEV.Reverse.Linear.Phrase
open RePPL.Inference.ADEV.Reverse.Staging
open RePPL.Inference.ADEV.Reverse.Unzip
open RePPL.NN.Activations RePPL.NN.Linear

/-- Default positive stabilization constant `1e-5 : Domain.RatIn .positive`. -/
def defaultEps : Domain.RatIn .positive := ⟨1 / 100000, by decide +kernel⟩

/-- Exact positive half `eps / 2 : Domain.RatIn .positive` of any positive
rational constant `eps`. -/
def halfPositive (eps : Domain.RatIn .positive) : Domain.RatIn .positive :=
  ⟨eps.val / 2, by
    have hPos : 0 < eps.val := Domain.holdsRat_positive eps.property
    show decide (0 < eps.val / 2) = true
    apply decide_eq_true
    rw [Rat.div_def]
    exact Rat.mul_pos hPos (Rat.inv_pos.mpr (by decide))⟩

/-- Reciprocal dimension `1 / dim` (falling back to `1` if `dim = 0`) in `.all`. -/
def invDimRat (dim : Nat) : Domain.RatIn .all :=
  ⟨if dim = 0 then 1 else 1 / (dim : Rat), rfl⟩

/-- Nonnegative reciprocal dimension `1 / dim` (falling back to `1` if `dim = 0`)
in `.nonneg`. -/
def invDimNonneg (dim : Nat) : Domain.RatIn .nonneg :=
  ⟨if dim = 0 then 1 else 1 / (dim : Rat), by
    show decide (0 ≤ if dim = 0 then (1 : Rat) else 1 / (dim : Rat)) = true
    apply decide_eq_true
    split
    · decide
    · next hNe =>
      have hPos : (0 : Rat) < (dim : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hNe)
      rw [Rat.div_def]
      exact Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr hPos))⟩

/-- Lift elementwise `eps/2 + x_i^2` into `ℝ≥0^shape` via `toNNReal`. Since
`eps/2 + x_i^2 > 0` everywhere, `toNNReal` is the identity on both primals and
tangents with zero runtime casts. -/
def sqPlusHalfEps {context : Ctx} {shape : Shape} (eps : Domain.RatIn .positive)
    (x : Val context (.tensor shape (.real .all))) :
    Val context (.tensor shape (.real .nonneg)) :=
  let h : Domain.RatIn .all := ⟨(halfPositive eps).val, rfl⟩
  ch% ⟨i ↦ toNNReal (h + x[i] * x[i])⟩

/-- Purity of `sqPlusHalfEps`. -/
@[trust_claim] theorem sqPlusHalfEps_pure {context : Ctx} {shape : Shape}
    (eps : Domain.RatIn .positive)
    {x : Val context (.tensor shape (.real .all))} (hx : Pure x) :
    Pure (sqPlusHalfEps eps x) := by
  simp only [sqPlusHalfEps, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken,
    Phrase.admitted_rename, Ty.total, hx, Bool.and_true]

/-- Parameter type `ℝ^([dim])` (scale vector `γ`) for 1D `RMSNorm`. -/
abbrev RMSNormParams (dim : Nat) : Ty :=
  .tensor [dim] (.real .all)

/-- Euclidean structure on `RMSNormParams dim`. -/
def RMSNormParams.euclidean (dim : Nat) : Euclidean (RMSNormParams dim) :=
  .tensor [dim] .real

/-- Parameter type `ℝ^([1, dim])` (row-broadcast scale) for 2D/3D batched `RMSNorm`. -/
abbrev BatchedRMSNormParams (dim : Nat) : Ty :=
  .tensor [1, dim] (.real .all)

/-- Euclidean structure on `BatchedRMSNormParams dim`. -/
def BatchedRMSNormParams.euclidean (dim : Nat) : Euclidean (BatchedRMSNormParams dim) :=
  .tensor [1, dim] .real

/-- Parameter type `(γ : ℝ^([dim]), β : ℝ^([dim]))` for 1D `LayerNorm`. -/
abbrev LayerNormParams (dim : Nat) : Ty :=
  .product (.tensor [dim] (.real .all)) (.tensor [dim] (.real .all))

/-- Euclidean structure on `LayerNormParams dim`. -/
def LayerNormParams.euclidean (dim : Nat) : Euclidean (LayerNormParams dim) :=
  .product (.tensor [dim] .real) (.tensor [dim] .real)

/-- Parameter type `(γ : ℝ^([1, dim]), β : ℝ^([1, dim]))` for 2D batched `LayerNorm`. -/
abbrev BatchedLayerNormParams (dim : Nat) : Ty :=
  .product (.tensor [1, dim] (.real .all)) (.tensor [1, dim] (.real .all))

/-- Euclidean structure on `BatchedLayerNormParams dim`. -/
def BatchedLayerNormParams.euclidean (dim : Nat) : Euclidean (BatchedLayerNormParams dim) :=
  .product (.tensor [1, dim] .real) (.tensor [1, dim] .real)

/-- 1D `RMSNorm(x; γ, ε)_i = γ_i * x_i / sqrt(mean(x^2) + ε)` over `ℝ^([dim])`.
Strictly positive denominator guaranteed by `eps : Domain.RatIn .positive`. -/
def rmsNorm {context : Ctx} {dim : Nat}
    (scale : Val context (RMSNormParams dim))
    (x : Val context (.tensor [dim] (.real .all)))
    (eps : Domain.RatIn .positive := defaultEps) :
    Val context (.tensor [dim] (.real .all)) :=
  let h := halfPositive eps
  ch%
    let sc := scale
    let xv := x
    let rms : ℝ>0 := sqrt (h + invDimNonneg dim * sum (sqPlusHalfEps eps xv))
    ⟨i ↦ sc[i] * (xv[i] / rms)⟩

/-- 1D `LayerNorm(x; γ, β, ε)_i = γ_i * (x_i - μ) / sqrt(var(x) + ε) + β_i`. -/
def layerNorm {context : Ctx} {dim : Nat}
    (params : Val context (LayerNormParams dim))
    (x : Val context (.tensor [dim] (.real .all)))
    (eps : Domain.RatIn .positive := defaultEps) :
    Val context (.tensor [dim] (.real .all)) :=
  let h := halfPositive eps
  ch%
    let p := params
    let xv := x
    let meanVal := invDimRat dim * sum xv
    let centered : ℝ^([dim]) := ⟨i ↦ xv[i] - meanVal⟩
    let stdVal : ℝ>0 := sqrt (h + invDimNonneg dim * sum (sqPlusHalfEps eps centered))
    ⟨i ↦ p.1[i] * (centered[i] / stdVal) + p.2[i]⟩

/-- Row-wise 2D `RMSNorm` over `[rows, dim]` using `dotGeneral` row-mean
contractions and zero index literal tables. -/
def batchedRmsNorm {context : Ctx} {rows dim : Nat}
    (scale : Val context (BatchedRMSNormParams dim))
    (x : Val context (.tensor [rows, dim] (.real .all)))
    (eps : Domain.RatIn .positive := defaultEps) :
    Val context (.tensor [rows, dim] (.real .all)) :=
  let h := halfPositive eps
  ch%
    let sc := scale
    let xv := x
    let meanSq := dotGeneral rowSum2DSpec (sqPlusHalfEps eps xv)
      (⟨_ ↦ invDimNonneg dim⟩ : ℝ≥0^([dim, dim]))
    let scaleBcast := dotGeneral biasBroadcastSpec (⟨_ ↦ (1 : ℝ)⟩ : ℝ^([rows, 1])) sc
    ⟨i ↦ scaleBcast[i] * (xv[i] / sqrt (h + meanSq[i]))⟩

/-- Row-wise 2D `LayerNorm` over `[rows, dim]` using `dotGeneral` row-mean
contractions and zero index literal tables. -/
def batchedLayerNorm {context : Ctx} {rows dim : Nat}
    (params : Val context (BatchedLayerNormParams dim))
    (x : Val context (.tensor [rows, dim] (.real .all)))
    (eps : Domain.RatIn .positive := defaultEps) :
    Val context (.tensor [rows, dim] (.real .all)) :=
  let h := halfPositive eps
  ch%
    let p := params
    let xv := x
    let mean := dotGeneral rowSum2DSpec xv (⟨_ ↦ invDimRat dim⟩ : ℝ^([dim, dim]))
    let centered := tensorSub xv mean
    let meanSq := dotGeneral rowSum2DSpec (sqPlusHalfEps eps centered)
      (⟨_ ↦ invDimNonneg dim⟩ : ℝ≥0^([dim, dim]))
    let gamma := dotGeneral biasBroadcastSpec (⟨_ ↦ (1 : ℝ)⟩ : ℝ^([rows, 1])) p.1
    let beta := dotGeneral biasBroadcastSpec (⟨_ ↦ (1 : ℝ)⟩ : ℝ^([rows, 1])) p.2
    ⟨i ↦ gamma[i] * (centered[i] / sqrt (h + meanSq[i])) + beta[i]⟩

/-- Last-axis contraction spec `[B, S, D] × [D, D] → [B, S, D]` for 3D
sequence normalization (`RMSNorm` inside `TransformerBlock`). -/
def rowSum3DSpec : DotGeneralSpec :=
  { lhsBatch := [], rhsBatch := [], lhsContract := [2], rhsContract := [0] }

/-- Universal shape validity for `rowSum3DSpec`. -/
@[trust_claim] theorem rowSum3DSpec_outputShape? (batch seq dim : Nat) :
    rowSum3DSpec.outputShape? [batch, seq, dim] [dim, dim] = some [batch, seq, dim] := by
  simp only [rowSum3DSpec, DotGeneralSpec.outputShape?, DotGeneralSpec.validShapes,
    DotGeneralSpec.outputShape, DotGeneralSpec.matchingExtents,
    List.getElem?_cons_zero, List.getElem?_cons_succ, beq_self_eq_true, Bool.and_true]
  rfl

/-- Last-axis broadcast spec `[B, S, 1] × [1, D] → [B, S, D]`. -/
def broadcast3DSpec : DotGeneralSpec :=
  { lhsBatch := [], rhsBatch := [], lhsContract := [2], rhsContract := [0] }

/-- Universal shape validity for `broadcast3DSpec`. -/
@[trust_claim] theorem broadcast3DSpec_outputShape? (batch seq dim : Nat) :
    broadcast3DSpec.outputShape? [batch, seq, 1] [1, dim] = some [batch, seq, dim] := by
  simp only [broadcast3DSpec, DotGeneralSpec.outputShape?, DotGeneralSpec.validShapes,
    DotGeneralSpec.outputShape, DotGeneralSpec.matchingExtents,
    List.getElem?_cons_zero, List.getElem?_cons_succ, beq_self_eq_true, Bool.and_true]
  rfl

/-- 3D sequence `RMSNorm` over `[batch, seq, dim]` normalizing along the feature
axis `dim` with strictly positive `eps : Domain.RatIn .positive`. -/
def rmsNorm3D {context : Ctx} {batch seq dim : Nat}
    (scale : Val context (BatchedRMSNormParams dim))
    (x : Val context (.tensor [batch, seq, dim] (.real .all)))
    (eps : Domain.RatIn .positive := defaultEps) :
    Val context (.tensor [batch, seq, dim] (.real .all)) :=
  let h := halfPositive eps
  ch%
    let sc := scale
    let xv := x
    let meanSq := dotGeneral rowSum3DSpec (sqPlusHalfEps eps xv)
      (⟨_ ↦ invDimNonneg dim⟩ : ℝ≥0^([dim, dim]))
    let scaleBcast := dotGeneral broadcast3DSpec (⟨_ ↦ (1 : ℝ)⟩ : ℝ^([batch, seq, 1])) sc
    ⟨i ↦ scaleBcast[i] * (xv[i] / sqrt (h + meanSq[i]))⟩

/-! ### Purity theorems -/

@[trust_claim] theorem rmsNorm_pure {context : Ctx} {dim : Nat}
    {scale : Val context (RMSNormParams dim)}
    {x : Val context (.tensor [dim] (.real .all))}
    (eps : Domain.RatIn .positive := defaultEps)
    (hs : Pure scale) (hx : Pure x) : Pure (rmsNorm scale x eps) := by
  have hxW : Pure (x.weaken (RMSNormParams dim)) := by
    simpa only [RePPL.Ch.Syntax.Core.Pure, Phrase.weaken, Phrase.admitted_rename] using hx
  refine letVal_pure hs (letVal_pure hxW (letVal_pure ?_ rfl))
  simp only [sqPlusHalfEps, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken,
    Phrase.admitted_rename, Ty.total, Bool.and_true]

@[trust_claim] theorem layerNorm_pure {context : Ctx} {dim : Nat}
    {params : Val context (LayerNormParams dim)}
    {x : Val context (.tensor [dim] (.real .all))}
    (eps : Domain.RatIn .positive := defaultEps)
    (hp : Pure params) (hx : Pure x) : Pure (layerNorm params x eps) := by
  have hxW : Pure (x.weaken (LayerNormParams dim)) := by
    simpa only [RePPL.Ch.Syntax.Core.Pure, Phrase.weaken, Phrase.admitted_rename] using hx
  refine letVal_pure hp (letVal_pure hxW (letVal_pure rfl (letVal_pure rfl (letVal_pure ?_ rfl))))
  simp only [sqPlusHalfEps, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken,
    Phrase.admitted_rename, Ty.total, Bool.and_true]

@[trust_claim] theorem batchedRmsNorm_pure {context : Ctx} {rows dim : Nat}
    {scale : Val context (BatchedRMSNormParams dim)}
    {x : Val context (.tensor [rows, dim] (.real .all))}
    (eps : Domain.RatIn .positive := defaultEps)
    (hs : Pure scale) (hx : Pure x) : Pure (batchedRmsNorm scale x eps) := by
  have hxW : Pure (x.weaken (BatchedRMSNormParams dim)) := by
    simpa only [RePPL.Ch.Syntax.Core.Pure, Phrase.weaken, Phrase.admitted_rename] using hx
  refine letVal_pure hs (letVal_pure hxW (letVal_pure ?_ (letVal_pure ?_ rfl)))
  · simp only [sqPlusHalfEps, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken,
      Phrase.admitted_rename, Ty.total, Bool.and_true]
  · simp only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Ty.total, Bool.and_true]

@[trust_claim] theorem batchedLayerNorm_pure {context : Ctx} {rows dim : Nat}
    {params : Val context (BatchedLayerNormParams dim)}
    {x : Val context (.tensor [rows, dim] (.real .all))}
    (eps : Domain.RatIn .positive := defaultEps)
    (hp : Pure params) (hx : Pure x) : Pure (batchedLayerNorm params x eps) := by
  have hxW : Pure (x.weaken (BatchedLayerNormParams dim)) := by
    simpa only [RePPL.Ch.Syntax.Core.Pure, Phrase.weaken, Phrase.admitted_rename] using hx
  refine letVal_pure hp (letVal_pure hxW (letVal_pure ?_ (letVal_pure ?_ (letVal_pure ?_
    (letVal_pure ?_ (letVal_pure ?_ rfl))))))
  · simp only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Ty.total, Bool.and_true]
  · simp only [tensorSub, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken,
      Phrase.admitted_rename, Ty.total, Bool.and_true]
  · simp only [sqPlusHalfEps, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken,
      Phrase.admitted_rename, Ty.total, Bool.and_true]
  · simp only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Ty.total, Bool.and_true]
  · simp only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Ty.total, Bool.and_true]

@[trust_claim] theorem rmsNorm3D_pure {context : Ctx} {batch seq dim : Nat}
    {scale : Val context (BatchedRMSNormParams dim)}
    {x : Val context (.tensor [batch, seq, dim] (.real .all))}
    (eps : Domain.RatIn .positive := defaultEps)
    (hs : Pure scale) (hx : Pure x) : Pure (rmsNorm3D scale x eps) := by
  have hxW : Pure (x.weaken (BatchedRMSNormParams dim)) := by
    simpa only [RePPL.Ch.Syntax.Core.Pure, Phrase.weaken, Phrase.admitted_rename] using hx
  refine letVal_pure hs (letVal_pure hxW (letVal_pure ?_ (letVal_pure ?_ rfl)))
  · simp only [sqPlusHalfEps, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken,
      Phrase.admitted_rename, Ty.total, Bool.and_true]
  · simp only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Ty.total, Bool.and_true]

/-! ### Verified reverse-mode `ValueSplit` combinators for `RMSNorm` and `LayerNorm` -/

/-- Equivalence between a fused `Renaming.skip` and sequential `Phrase.weaken`. -/
@[trust_claim] theorem phrase_rename_skip_eq_weaken {source target : Ctx} {bound : Ty}
    {judgment : Judgment} (r : Renaming source target) (p : Phrase source judgment) :
    p.rename (Renaming.skip bound r) = (p.rename r).weaken bound :=
  (p.rename_comp r (Renaming.weaken bound)).symm

/-- Transport a `ValueSplit` along a propositional equality of `Val` terms while
preserving `saved` and `primalAndTape` definitionally. -/
@[trust_claim] noncomputable def valueSplitCast {context : Ctx} {ty : Ty}
    {tracked : TrackedCtx context} {resultTracked : Tracked ty}
    {v1 v2 : Val context ty} {p1 : Pure v1} {p2 : Pure v2}
    (h : v1 = v2) (s : ValueSplit tracked resultTracked v1 p1) :
    ValueSplit tracked resultTracked v2 p2 where
  free := s.free
  firstOrder := s.firstOrder
  saved := s.saved
  savedType := s.savedType
  primalAndTape := s.primalAndTape
  primalAndTape_pure := s.primalAndTape_pure
  primal_eq env := by subst h; exact s.primal_eq env
  residual env envSubst tape := by subst h; exact s.residual env envSubst tape
  reads env envSubst tape := by subst h; exact s.reads env envSubst tape
  dual_eq env envSubst tape recorded dir hAgrees hCons := by
    subst h; exact s.dual_eq env envSubst tape recorded dir hAgrees hCons

/-- Weaken a `ValueSplit` under one additional context binder `bound`. -/
@[trust_claim] noncomputable def valueSplitWeaken {context : Ctx} {ty : Ty}
    {tracked : TrackedCtx context} {resultTracked : Tracked ty}
    (ctxFree : SumFree (ctxTy context))
    (bound : Ty) (boundFree : SumFree bound) (boundTracked : Tracked bound)
    {value : Val context ty} {pure : Pure value}
    (s : ValueSplit tracked resultTracked value pure) :
    ValueSplit (⟨boundTracked, tracked⟩ : TrackedCtx (bound :: context)) resultTracked
      (value.weaken bound) (rename_pure_val pure (Renaming.weaken bound)) where
  free := s.free
  firstOrder := s.firstOrder
  saved := s.saved
  savedType := s.savedType
  primalAndTape := s.primalAndTape.weaken bound
  primalAndTape_pure := rename_pure_val s.primalAndTape_pure (Renaming.weaken bound)
  primal_eq env := by
    rcases env with ⟨head, tail⟩
    rw [Val.eval_weakened s.primalAndTape bound _ s.primalAndTape_pure head tail,
      Val.eval_weakened value bound _ pure head tail]
    exact s.primal_eq tail
  residual {tapeContext} env envSubst tape :=
    let envTail := fun st => (env st).2
    let substTail : TapeSubst context tapeContext :=
      ⟨fun v => envSubst.subst (.tail v), fun v h => envSubst.admits (.tail v) h⟩
    .compose
      (.transport (sourcePoint := fun st => value.eval base pure (envTail st))
        (targetPoint := fun st =>
          (value.weaken bound).eval base (rename_pure_val pure (Renaming.weaken bound)) (env st))
        s.free)
      (.compose (s.residual envTail substTail tape) .snd)
  reads _ _ _ := by
    dsimp only [Lin.Reads, Lin.Every]
    exact ⟨freeEnds (.product boundFree ctxFree) s.free,
      freeEnds s.free s.free,
      freeEnds (.product boundFree ctxFree) s.free,
      s.reads _ _ _,
      freeEnds (.product boundFree ctxFree) ctxFree⟩
  dual_eq {tapeContext} env envSubst tape recorded dir envAgrees consistent := by
    let envTail := fun st => (env st).2
    let substTail : TapeSubst context tapeContext :=
      ⟨fun v => envSubst.subst (.tail v), fun v h => envSubst.admits (.tail v) h⟩
    have hAgreesTail : Substitution.Agrees base substTail.subst (envTail recorded) recorded :=
      fun {_} v h => envAgrees (.tail v) h
    have hConsistentTail :
        tape.at recorded = s.primalAndTape.eval base s.primalAndTape_pure (envTail recorded) := by
      refine consistent.trans ?_
      exact Val.eval_weakened s.primalAndTape bound _ s.primalAndTape_pure _ _
    have hS := s.dual_eq envTail substTail tape recorded dir.2 hAgreesTail hConsistentTail
    have hDualTail : ∀ (ctx : Ctx) {target : Ctx} (b : Ty) (r : Renaming ctx target)
        {t : Ty} (v : Var (Dual.Core.dualCtx ctx) t),
        Dual.Core.dualRenaming (fun {u} (w : Var ctx u) => @Var.tail target u b (r w)) v =
          @Var.tail (Dual.Core.dualCtx target) t (Dual.Core.dualTy b)
            (Dual.Core.dualRenaming r v) := by
      intro ctx
      induction ctx with
      | nil => intro _ _ _ _ v; nomatch v
      | cons _ _ ih =>
          intro _ b r _ v
          cases v with
          | head => rfl
          | tail v => exact ih b (fun w => r (.tail w)) v
    have hDualId : ∀ (ctx : Ctx) {t : Ty} (v : Var (Dual.Core.dualCtx ctx) t),
        Dual.Core.dualRenaming (fun {u} (w : Var ctx u) => w) v = v := by
      intro ctx
      induction ctx with
      | nil => intro _ v; nomatch v
      | cons head _ ih =>
          intro _ v
          cases v with
          | head => rfl
          | tail v =>
              exact (hDualTail _ head (fun w => w) v).trans (congrArg Var.tail (ih v))
    have hDualWeaken :
        (Dual.Core.dualRenaming (Renaming.weaken (context := context) bound) :
          Renaming (Dual.Core.dualCtx context) (Dual.Core.dualCtx (bound :: context))) =
        (Renaming.weaken (context := Dual.Core.dualCtx context) (Dual.Core.dualTy bound) :
          Renaming (Dual.Core.dualCtx context) (Dual.Core.dualCtx (bound :: context))) := by
      funext t v
      exact (hDualTail context bound (fun w => w) v).trans
        (congrArg Var.tail (hDualId context v))
    have hRen :
        Dual.Core.dualValue (value.weaken bound) =
          (Dual.Core.dualValue value).rename
            (Dual.Core.dualRenaming (Renaming.weaken (context := context) bound)) :=
      Dual.Core.dualPhrase_rename value (Renaming.weaken (context := context) bound)
    have hEvalEq : ∀ {p q : Val (Dual.Core.dualCtx (bound :: context)) (Dual.Core.dualTy ty)}
        (hp : Pure p) (hq : Pure q) (_ : p = q)
        (e : Env base (Dual.Core.dualCtx (bound :: context))),
        p.eval base hp e = q.eval base hq e := by
      intro _ _ _ _ h _; subst h; rfl
    have hLHS :
        (Dual.Core.dualValue (value.weaken bound)).eval base
            (Dual.Core.dualValue_pure (rename_pure_val pure (Renaming.weaken bound)))
            (zipEnv (⟨boundTracked, tracked⟩ : TrackedCtx (bound :: context)) (env recorded) dir) =
          (Dual.Core.dualValue value).eval base (Dual.Core.dualValue_pure pure)
            (zipEnv tracked (envTail recorded) dir.2) := by
      refine (hEvalEq _ (rename_pure_val (Dual.Core.dualValue_pure pure) _) hRen _).trans ?_
      refine (Val.eval_renamed _ _ _ (Dual.Core.dualValue_pure pure) _).trans ?_
      dsimp only [zipEnv]
      rw [hDualWeaken, Renaming.eval_weaken]
    refine hLHS.trans (hS.trans ?_)
    have hValEq :
        value.eval base pure (envTail recorded) =
          (value.weaken bound).eval base (rename_pure_val pure (Renaming.weaken bound)) (env recorded) :=
      (Val.eval_weakened value bound _ pure (env recorded).1 (env recorded).2).symm
    exact (zip_transport s.free resultTracked hValEq _).symm

/-- Weaken a `ValueSplit` across two binders matching `ch%`'s `Renaming.skip` form. -/
@[trust_claim] noncomputable def valueSplitWeaken2 {context : Ctx} {ty : Ty}
    {tracked : TrackedCtx context} {resultTracked : Tracked ty}
    (ctxFree : SumFree (ctxTy context))
    (b1 : Ty) (b1Free : SumFree b1) (b1Tracked : Tracked b1)
    (b2 : Ty) (b2Free : SumFree b2) (b2Tracked : Tracked b2)
    {value : Val context ty} {pure : Pure value}
    (s : ValueSplit tracked resultTracked value pure) :
    ValueSplit (⟨b2Tracked, ⟨b1Tracked, tracked⟩⟩ : TrackedCtx (b2 :: b1 :: context)) resultTracked
      (value.rename (Renaming.skip b2 (Renaming.weaken b1)))
      (rename_pure_val pure (Renaming.skip b2 (Renaming.weaken b1))) :=
  valueSplitCast (phrase_rename_skip_eq_weaken (Renaming.weaken b1) value).symm
    (valueSplitWeaken (context := b1 :: context) (.product b1Free ctxFree) b2 b2Free b2Tracked
      (valueSplitWeaken ctxFree b1 b1Free b1Tracked s))

private theorem bodyClamp_eval_pos {context : Ctx}
    (hPure : Pure (Dual.Core.Body.clamp (context := context)))
    (e : Env base context)
    (a : (Ty.real .all).denote base) (b : (Ty.real .all).denote base)
    (hPos : lt zero a.val) :
    (Dual.Core.Body.clamp (context := context)).eval base hPure ((a, b), e) =
      (⟨base.clamp a.val, base.clamp_mem a.val⟩, b) := by
  have hLtTrue : base.lt (base.rat 0) a.val = true := by
    change Probability.Measure.boolIndicator (fun v => lt v a.val) (selection.ofRat 0) = true
    simp only [Probability.Measure.boolIndicator, ofRat_zero, decide_eq_true_eq]
    exact hPos
  simp only [Dual.Core.Body.clamp, phrase_eval, Var.get, UnaryOp.eval, BinaryOp.eval,
    LiteralForm.denote, hLtTrue]

/-- Reverse-mode `ValueSplit` for `Phrase.unary .clamp x` whenever `x` is
strictly positive at every environment (`∀ env, lt zero (x.eval base xPure env).val`).
On strictly positive inputs `Body.clamp` takes its `0 < x` branch identically,
producing `Lin.leaf .real .real` with zero extra primal tape. -/
@[trust_claim] noncomputable def valueSplitClampPos {context : Ctx}
    {tracked : TrackedCtx context} (ctxFree : SumFree (ctxTy context))
    {x : Val context (.real .all)} {xPure : Pure x}
    (sX : ValueSplit tracked trivial x xPure)
    (hPos : ∀ env, lt zero (x.eval base xPure env).val) :
    ValueSplit tracked (trivial : Tracked (.real .nonneg)) (Phrase.unary .clamp x) xPure :=
  let primal : Val context (.product (.real .nonneg) sX.saved) :=
    letVal sX.primalAndTape
      (Phrase.pair (Phrase.unary .clamp (Phrase.projectFirst (Phrase.var .head)))
        (Phrase.projectSecond (Phrase.var .head)))
  let primalPure : Pure primal :=
    letVal_pure sX.primalAndTape_pure
      (by
        have hSav := sX.savedType.total
        simp only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Ty.total, hSav, Bool.and_true])
  let hPrimalEval : ∀ env,
      primal.eval base primalPure env =
        ((Phrase.unary .clamp x).eval base xPure env,
          (sX.primalAndTape.eval base sX.primalAndTape_pure env).2) := fun env => by
    rw [Phrase.eval_eq_evalV, Phrase.eval_eq_evalV, Phrase.eval_eq_evalV]
    simp only [primal, letVal, phrase_eval, Var.get]
    have hFst : (sX.primalAndTape.evalV base env).1 = x.evalV base env := by
      have h := sX.primal_eq env
      rw [Phrase.eval_eq_evalV, Phrase.eval_eq_evalV] at h
      exact h
    exact Prod.ext (congrArg (UnaryOp.eval base .clamp) hFst) rfl
  let mkXTape : {tapeContext : Ctx} → TapeRead tapeContext (.product (.real .nonneg) sX.saved) →
      TapeRead tapeContext (.product (.real .all) sX.saved) := fun tape =>
    ⟨Phrase.pair
      (Phrase.unary (.widen (Domain.le_all .nonneg)) (Phrase.projectFirst tape.value))
      (Phrase.projectSecond tape.value),
      by
        have hT := tape.pure
        have hTot := Phrase.admitted_total _ hT
        simp only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Ty.total] at hTot ⊢
        simp only [Bool.and_eq_true] at hTot
        simp only [hT, hTot.2, Bool.and_true]⟩
  { free := .real .nonneg
    firstOrder := .real .nonneg
    saved := sX.saved
    savedType := sX.savedType
    primalAndTape := primal
    primalAndTape_pure := primalPure
    primal_eq := fun env => congrArg Prod.fst (hPrimalEval env)
    residual := fun {tapeContext} env envSubst tape =>
      .compose
        (.leaf (.real (domain := .all)) (.real (domain := .nonneg))
          (sourcePoint := fun st => x.eval base xPure (env st))
          (targetPoint := fun st => (Phrase.unary .clamp x).eval base xPure (env st)))
        (sX.residual env envSubst (mkXTape tape))
    reads := fun _ _ _ => by
      dsimp only [Lin.Reads, Lin.Every]
      exact ⟨freeEnds ctxFree (.real .nonneg),
        freeEnds (.real .all) (.real .nonneg),
        sX.reads _ _ _⟩
    dual_eq := fun {tapeContext} env envSubst tape recorded dir envAgrees consistent => by
      let xTape := mkXTape tape
      have hTape := consistent.trans (hPrimalEval (env recorded))
      have hPosVal : lt zero (x.eval base xPure (env recorded)).val := hPos (env recorded)
      have hClampVal : ((Phrase.unary .clamp x).eval base xPure (env recorded)).val =
          (x.eval base xPure (env recorded)).val := by
        rw [Phrase.eval_eq_evalV, Phrase.eval_eq_evalV]
        simp only [phrase_eval, UnaryOp.eval]
        change (Probability.Real.NNReal.ofReal (x.evalV base (env recorded)).val).toReal =
          (x.evalV base (env recorded)).val
        have hLe : le zero (x.evalV base (env recorded)).val := by
          rw [← Phrase.eval_eq_evalV (pure := xPure)]
          exact le_of_lt hPosVal
        exact Probability.Real.NNReal.toReal_ofReal hLe
      have hXTapeAt : xTape.at recorded =
          sX.primalAndTape.eval base sX.primalAndTape_pure (env recorded) := by
        apply Prod.ext
        · apply Subtype.ext
          have h1 : (xTape.at recorded).1.val = (tape.at recorded).1.val := by
            simp only [xTape, mkXTape, TapeRead.at]
            rw [Phrase.eval_eq_evalV, Phrase.eval_eq_evalV]
            simp only [phrase_eval, UnaryOp.eval]
          rw [h1, hTape, hClampVal, ← sX.primal_eq (env recorded)]
        · have h2 : (xTape.at recorded).2 = (tape.at recorded).2 := by
            simp only [xTape, mkXTape, TapeRead.at]
            rw [Phrase.eval_eq_evalV, Phrase.eval_eq_evalV]
            simp only [phrase_eval]
          rw [h2, hTape]
      have hX := sX.dual_eq env envSubst xTape recorded dir envAgrees hXTapeAt
      have hBodyPure : Pure (Dual.Core.Body.clamp (context := Dual.Core.dualCtx context)) := rfl
      have hDualClamp :
          (Dual.Core.dualValue (Phrase.unary .clamp x)).eval base
              (Dual.Core.dualValue_pure (value := Phrase.unary .clamp x) xPure)
              (zipEnv tracked (env recorded) dir) =
            (Dual.Core.Body.clamp (context := Dual.Core.dualCtx context)).eval base hBodyPure
              ((Dual.Core.dualValue x).eval base (Dual.Core.dualValue_pure xPure)
                (zipEnv tracked (env recorded) dir), zipEnv tracked (env recorded) dir) :=
        letIn_eval_of _ _
          (Dual.Core.dualValue_pure (value := Phrase.unary .clamp x) xPure)
          (zipEnv tracked (env recorded) dir) rfl rfl
      rw [hDualClamp, hX]
      dsimp only [zip, ty_walk, zipAlgebra, zipLane, Lin.denote, Fiber.ofReal, Fiber.toReal,
        Lane.ofReal, Lane.toReal, Carrier.Stock.Real.realLift]
      have hRes := bodyClamp_eval_pos hBodyPure (zipEnv tracked (env recorded) dir)
        ⟨(x.eval base xPure (env recorded)).val, trivial⟩
        ((sX.residual env envSubst xTape).denote recorded dir) hPosVal
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · simpa only [phrase_eval, UnaryOp.eval] using congrArg (fun p => p.1.val) hRes
      · exact congrArg (fun p => p.2.val) hRes }

/-- Helper lemma: every real square `a * a` is nonnegative. -/
theorem real_sq_nonneg (a : DomainReal) : le zero (mul a a) := by
  cases le_total zero a with
  | inl h => exact mul_nonnegative h h
  | inr h =>
      have hNeg : le zero (neg a) := by
        have s := add_le_add h (le_refl (neg a))
        rwa [add_neg, zero_add] at s
      have hMul := mul_nonnegative hNeg hNeg
      rwa [neg_mul, mul_neg, neg_neg] at hMul

/-- Universal `ValueSplit` for `sqPlusHalfEps eps x` over any shape `shape`. -/
@[trust_claim] noncomputable def valueSplitSqPlusHalfEps {context : Ctx} {shape : Shape}
    {tracked : TrackedCtx context} (ctxFree : SumFree (ctxTy context))
    (ctxFO : FirstOrderContext context) (eps : Domain.RatIn .positive)
    {x : Val context (.tensor shape (.real .all))} {xPure : Pure x}
    (sX : ValueSplit tracked trivial x xPure) :
    ValueSplit tracked (trivial : Tracked (.tensor shape (.real .nonneg)))
      (sqPlusHalfEps eps x) (sqPlusHalfEps_pure eps xPure) :=
  let h := halfPositive eps
  let ci := Ty.index shape :: context
  let tri : TrackedCtx ci := ⟨trivial, tracked⟩
  let fi : SumFree (ctxTy ci) := .product (.index shape) ctxFree
  let foi := FirstOrderContext.cons (.index shape) ctxFO
  let sIdx := ValueSplit.var tri fi (.head : Var ci (.index shape)) (firstOrderVar foi .head) rfl
  let sXW := valueSplitWeaken ctxFree (.index shape) (.index shape) trivial sX
  let sXAt := ValueSplit.tensorIndex fi sXW sIdx
  let sSq := ValueSplit.binMul (d := .all) (e := .all) (r := .all) rfl fi sXAt sXAt
  let sHalf := ValueSplit.literal tri trivial fi (.real .all) ⟨h.val, rfl⟩
  let sAdd := ValueSplit.binAdd (d := .all) (e := .all) (r := .all) rfl fi sHalf sSq
  let sClamp := valueSplitClampPos fi sAdd (fun env => by
    simp only [phrase_eval, BinaryOp.eval, LiteralForm.denote]
    have hEpsPos : lt zero (selection.ofRat h.val) := by
      rw [← ofRat_zero]
      exact (ofRat_lt_iff 0 _).mpr (Domain.holdsRat_positive h.property)
    rw [← add_zero zero]
    exact add_lt_add_le hEpsPos (real_sq_nonneg _))
  ValueSplit.tabulate (context := context) (shape := shape) (element := .real .nonneg) ctxFree sClamp

/-- Compositional `ValueSplit` for 1D `rmsNorm scale x eps` from `ValueSplit`s
of `scale` and `x`. -/
@[trust_claim] noncomputable def valueSplitRmsNorm {context : Ctx} {dim : Nat}
    {tracked : TrackedCtx context} (ctxFree : SumFree (ctxTy context))
    (ctxFO : FirstOrderContext context)
    {scale : Val context (RMSNormParams dim)} {scalePure : Pure scale}
    {x : Val context (.tensor [dim] (.real .all))} {xPure : Pure x}
    (eps : Domain.RatIn .positive := defaultEps)
    (sScale : ValueSplit tracked trivial scale scalePure)
    (sX : ValueSplit tracked trivial x xPure) :
    ValueSplit tracked (trivial : Tracked (.tensor [dim] (.real .all)))
      (rmsNorm scale x eps) (rmsNorm_pure eps scalePure xPure) :=
  let h := halfPositive eps
  let vTy := Ty.tensor [dim] (.real .all)
  let c1 := vTy :: context
  let tr1 : TrackedCtx c1 := ⟨trivial, tracked⟩
  let f1 : SumFree (ctxTy c1) := .product (.tensor [dim] (.real .all)) ctxFree
  let fo1 := FirstOrderContext.cons (.tensor [dim] (.real .all)) ctxFO
  let sXW := valueSplitWeaken ctxFree vTy (.tensor [dim] (.real .all)) trivial sX
  let c2 := vTy :: c1
  let tr2 : TrackedCtx c2 := ⟨trivial, tr1⟩
  let f2 : SumFree (ctxTy c2) := .product (.tensor [dim] (.real .all)) f1
  let fo2 := FirstOrderContext.cons (.tensor [dim] (.real .all)) fo1
  let sX2 : ValueSplit tr2 trivial (.var .head : Val c2 vTy) rfl :=
    ValueSplit.var tr2 f2 .head (firstOrderVar fo2 .head) rfl
  let sSq := valueSplitSqPlusHalfEps f2 fo2 eps sX2
  let sSumSq := ValueSplit.reduceSum (domain := .nonneg) rfl f2 sSq
  let sInv := ValueSplit.literal tr2 trivial f2 (.real .nonneg) (invDimNonneg dim)
  let sMeanSq := ValueSplit.binMul (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl f2 sInv sSumSq
  let sHalf := ValueSplit.literal tr2 trivial f2 (.real .positive) h
  let sPosVar := ValueSplit.binAdd (d := .positive) (e := .nonneg) (r := .positive) rfl f2 sHalf sMeanSq
  let sRms := ValueSplit.sqrt (d := .positive) (r := .positive) rfl f2 sPosVar
  let c3 := Ty.real .positive :: c2
  let tr3 : TrackedCtx c3 := ⟨trivial, tr2⟩
  let f3 : SumFree (ctxTy c3) := .product (.real .positive) f2
  let fo3 := FirstOrderContext.cons (.real .positive) fo2
  let c3i := Ty.index [dim] :: c3
  let tr3i : TrackedCtx c3i := ⟨trivial, tr3⟩
  let f3i : SumFree (ctxTy c3i) := .product (.index [dim]) f3
  let fo3i := FirstOrderContext.cons (.index [dim]) fo3
  let sIdx3 := ValueSplit.var tr3i f3i (.head : Var c3i (.index [dim])) (firstOrderVar fo3i .head) rfl
  let sRms3 := ValueSplit.var tr3i f3i (.tail .head : Var c3i (.real .positive))
    (firstOrderVar fo3i (.tail .head)) rfl
  let sX3 := ValueSplit.var tr3i f3i (.tail (.tail .head) : Var c3i vTy)
    (firstOrderVar fo3i (.tail (.tail .head))) rfl
  let sScale3 := ValueSplit.var tr3i f3i (.tail (.tail (.tail .head)) : Var c3i vTy)
    (firstOrderVar fo3i (.tail (.tail (.tail .head)))) rfl
  let sScaleAt := ValueSplit.tensorIndex f3i sScale3 sIdx3
  let sX3At := ValueSplit.tensorIndex f3i sX3 sIdx3
  let sDiv := ValueSplit.binDiv (d := .all) (e := .positive) (r := .all) rfl f3i sX3At sRms3
  let sMul := ValueSplit.binMul (d := .all) (e := .all) (r := .all) rfl f3i sScaleAt sDiv
  let sOut := ValueSplit.tabulate (context := c3) (shape := [dim]) (element := .real .all) f3 sMul
  ValueSplit.letIn ctxFree sScale (ValueSplit.letIn f1 sXW (ValueSplit.letIn f2 sRms sOut))
    (rmsNorm_pure eps scalePure xPure)

/-- Compositional `ValueSplit` for 1D `layerNorm params x eps` from
`ValueSplit`s of `params` and `x`. -/
@[trust_claim] noncomputable def valueSplitLayerNorm {context : Ctx} {dim : Nat}
    {tracked : TrackedCtx context} (ctxFree : SumFree (ctxTy context))
    (ctxFO : FirstOrderContext context)
    {params : Val context (LayerNormParams dim)} {paramsPure : Pure params}
    {x : Val context (.tensor [dim] (.real .all))} {xPure : Pure x}
    (eps : Domain.RatIn .positive := defaultEps)
    (sParams : ValueSplit tracked (⟨trivial, trivial⟩ : Tracked (LayerNormParams dim)) params paramsPure)
    (sX : ValueSplit tracked trivial x xPure) :
    ValueSplit tracked (trivial : Tracked (.tensor [dim] (.real .all)))
      (layerNorm params x eps) (layerNorm_pure eps paramsPure xPure) :=
  let h := halfPositive eps
  let pTy := LayerNormParams dim
  let pFree : SumFree pTy := .product (.tensor [dim] (.real .all)) (.tensor [dim] (.real .all))
  let vTy := Ty.tensor [dim] (.real .all)
  let c1 := pTy :: context
  let tr1 : TrackedCtx c1 := ⟨⟨trivial, trivial⟩, tracked⟩
  let f1 : SumFree (ctxTy c1) := .product pFree ctxFree
  let fo1 := FirstOrderContext.cons sParams.firstOrder ctxFO
  let sXW := valueSplitWeaken ctxFree pTy pFree ⟨trivial, trivial⟩ sX
  let c2 := vTy :: c1
  let tr2 : TrackedCtx c2 := ⟨trivial, tr1⟩
  let f2 : SumFree (ctxTy c2) := .product (.tensor [dim] (.real .all)) f1
  let fo2 := FirstOrderContext.cons (.tensor [dim] (.real .all)) fo1
  let sX2 : ValueSplit tr2 trivial (.var .head : Val c2 vTy) rfl :=
    ValueSplit.var tr2 f2 .head (firstOrderVar fo2 .head) rfl
  let sInvAll := ValueSplit.literal tr2 trivial f2 (.real .all) (invDimRat dim)
  let sMean := ValueSplit.binMul (d := .all) (e := .all) (r := .all) rfl f2 sInvAll
    (ValueSplit.reduceSum (domain := .all) rfl f2 sX2)
  let c3 := Ty.real .all :: c2
  let tr3 : TrackedCtx c3 := ⟨trivial, tr2⟩
  let f3 : SumFree (ctxTy c3) := .product (.real .all) f2
  let fo3 := FirstOrderContext.cons (.real .all) fo2
  let c3i := Ty.index [dim] :: c3
  let tr3i : TrackedCtx c3i := ⟨trivial, tr3⟩
  let f3i : SumFree (ctxTy c3i) := .product (.index [dim]) f3
  let fo3i := FirstOrderContext.cons (.index [dim]) fo3
  let sCentered := ValueSplit.tabulate (context := c3) (shape := [dim]) (element := .real .all) f3
    (ValueSplit.binSub f3i
      (ValueSplit.tensorIndex f3i
        (ValueSplit.var tr3i f3i (.tail (.tail .head) : Var c3i vTy)
          (firstOrderVar fo3i (.tail (.tail .head))) rfl)
        (ValueSplit.var tr3i f3i (.head : Var c3i (.index [dim]))
          (firstOrderVar fo3i .head) rfl))
      (ValueSplit.var tr3i f3i (.tail .head : Var c3i (.real .all))
        (firstOrderVar fo3i (.tail .head)) rfl))
  let c4 := vTy :: c3
  let tr4 : TrackedCtx c4 := ⟨trivial, tr3⟩
  let f4 : SumFree (ctxTy c4) := .product (.tensor [dim] (.real .all)) f3
  let fo4 := FirstOrderContext.cons (.tensor [dim] (.real .all)) fo3
  let sC4 : ValueSplit tr4 trivial (.var .head : Val c4 vTy) rfl :=
    ValueSplit.var tr4 f4 .head (firstOrderVar fo4 .head) rfl
  let sSq := valueSplitSqPlusHalfEps f4 fo4 eps sC4
  let sSumSq := ValueSplit.reduceSum (domain := .nonneg) rfl f4 sSq
  let sInvNN := ValueSplit.literal tr4 trivial f4 (.real .nonneg) (invDimNonneg dim)
  let sMeanSq := ValueSplit.binMul (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl f4 sInvNN sSumSq
  let sHalf := ValueSplit.literal tr4 trivial f4 (.real .positive) h
  let sPosVar := ValueSplit.binAdd (d := .positive) (e := .nonneg) (r := .positive) rfl f4 sHalf sMeanSq
  let sStd := ValueSplit.sqrt (d := .positive) (r := .positive) rfl f4 sPosVar
  let c5 := Ty.real .positive :: c4
  let tr5 : TrackedCtx c5 := ⟨trivial, tr4⟩
  let f5 : SumFree (ctxTy c5) := .product (.real .positive) f4
  let fo5 := FirstOrderContext.cons (.real .positive) fo4
  let c5i := Ty.index [dim] :: c5
  let tr5i : TrackedCtx c5i := ⟨trivial, tr5⟩
  let f5i : SumFree (ctxTy c5i) := .product (.index [dim]) f5
  let fo5i := FirstOrderContext.cons (.index [dim]) fo5
  let sIdx5 := ValueSplit.var tr5i f5i (.head : Var c5i (.index [dim]))
    (firstOrderVar fo5i .head) rfl
  let sStd5 := ValueSplit.var tr5i f5i (.tail .head : Var c5i (.real .positive))
    (firstOrderVar fo5i (.tail .head)) rfl
  let sC5 := ValueSplit.var tr5i f5i (.tail (.tail .head) : Var c5i vTy)
    (firstOrderVar fo5i (.tail (.tail .head))) rfl
  let sP5 := ValueSplit.var tr5i f5i
    (.tail (.tail (.tail (.tail (.tail .head)))) : Var c5i pTy)
    (firstOrderVar fo5i (.tail (.tail (.tail (.tail (.tail .head)))))) rfl
  let sGamma := ValueSplit.projectFirst (leftTracked := trivial) (rightTracked := trivial) f5i sP5
  let sBeta := ValueSplit.projectSecond (leftTracked := trivial) (rightTracked := trivial) f5i sP5
  let sGammaAt := ValueSplit.tensorIndex f5i sGamma sIdx5
  let sBetaAt := ValueSplit.tensorIndex f5i sBeta sIdx5
  let sC5At := ValueSplit.tensorIndex f5i sC5 sIdx5
  let sDiv := ValueSplit.binDiv (d := .all) (e := .positive) (r := .all) rfl f5i sC5At sStd5
  let sScaled := ValueSplit.binMul (d := .all) (e := .all) (r := .all) rfl f5i sGammaAt sDiv
  let sAdded := ValueSplit.binAdd (d := .all) (e := .all) (r := .all) rfl f5i sScaled sBetaAt
  let sOut := ValueSplit.tabulate (context := c5) (shape := [dim]) (element := .real .all) f5 sAdded
  ValueSplit.letIn ctxFree sParams
    (ValueSplit.letIn f1 sXW
      (ValueSplit.letIn f2 sMean
        (ValueSplit.letIn f3 sCentered
          (ValueSplit.letIn f4 sStd sOut))))
    (layerNorm_pure eps paramsPure xPure)

/-- Compositional `ValueSplit` for 3D `rmsNorm3D scale x eps` from
`ValueSplit`s of `scale` and `x`, enabling zero-`sorry` `TransformerBlock`
differentiation. -/
@[trust_claim] noncomputable def valueSplitRmsNorm3D {context : Ctx} {batch seq dim : Nat}
    {tracked : TrackedCtx context} (ctxFree : SumFree (ctxTy context))
    (ctxFO : FirstOrderContext context)
    {scale : Val context (BatchedRMSNormParams dim)} {scalePure : Pure scale}
    {x : Val context (.tensor [batch, seq, dim] (.real .all))} {xPure : Pure x}
    (eps : Domain.RatIn .positive := defaultEps)
    (sScale : ValueSplit tracked trivial scale scalePure)
    (sX : ValueSplit tracked trivial x xPure) :
    ValueSplit tracked (trivial : Tracked (.tensor [batch, seq, dim] (.real .all)))
      (rmsNorm3D scale x eps) (rmsNorm3D_pure eps scalePure xPure) :=
  let h := halfPositive eps
  let sTy := BatchedRMSNormParams dim
  let tTy := Ty.tensor [batch, seq, dim] (.real .all)
  let tNNTy := Ty.tensor [batch, seq, dim] (.real .nonneg)
  let c1 := sTy :: context
  let tr1 : TrackedCtx c1 := ⟨trivial, tracked⟩
  let f1 : SumFree (ctxTy c1) := .product (.tensor [1, dim] (.real .all)) ctxFree
  let fo1 := FirstOrderContext.cons (.tensor [1, dim] (.real .all)) ctxFO
  let sXW := valueSplitWeaken ctxFree sTy (.tensor [1, dim] (.real .all)) trivial sX
  let c2 := tTy :: c1
  let tr2 : TrackedCtx c2 := ⟨trivial, tr1⟩
  let f2 : SumFree (ctxTy c2) := .product (.tensor [batch, seq, dim] (.real .all)) f1
  let fo2 := FirstOrderContext.cons (.tensor [batch, seq, dim] (.real .all)) fo1
  let sX2 : ValueSplit tr2 trivial (.var .head : Val c2 tTy) rfl :=
    ValueSplit.var tr2 f2 .head (firstOrderVar fo2 .head) rfl
  let sSq := valueSplitSqPlusHalfEps f2 fo2 eps sX2
  let c2inv := Ty.index [dim, dim] :: c2
  let tr2inv : TrackedCtx c2inv := ⟨trivial, tr2⟩
  let f2inv : SumFree (ctxTy c2inv) := .product (.index [dim, dim]) f2
  let sInvConst : ValueSplit tr2 trivial (tensorConst [dim, dim] .nonneg (invDimNonneg dim)) rfl :=
    ValueSplit.tabulate f2 (ValueSplit.literal tr2inv trivial f2inv (.real .nonneg) (invDimNonneg dim))
  let sMeanSq := ValueSplit.dotGeneral rowSum3DSpec rfl ⟨rowSum3DSpec_outputShape? batch seq dim⟩
    f2 sSq sInvConst
  let c3 := tNNTy :: c2
  let tr3 : TrackedCtx c3 := ⟨trivial, tr2⟩
  let f3 : SumFree (ctxTy c3) := .product (.tensor [batch, seq, dim] (.real .nonneg)) f2
  let fo3 := FirstOrderContext.cons (.tensor [batch, seq, dim] (.real .nonneg)) fo2
  let c3ones := Ty.index [batch, seq, 1] :: c3
  let tr3ones : TrackedCtx c3ones := ⟨trivial, tr3⟩
  let f3ones : SumFree (ctxTy c3ones) := .product (.index [batch, seq, 1]) f3
  let sOnes : ValueSplit tr3 trivial (tensorConst [batch, seq, 1] .all ⟨1, rfl⟩) rfl :=
    ValueSplit.tabulate f3 (ValueSplit.literal tr3ones trivial f3ones (.real .all) ⟨1, rfl⟩)
  let sScale3 := ValueSplit.var tr3 f3 (.tail (.tail .head) : Var c3 sTy)
    (firstOrderVar fo3 (.tail (.tail .head))) rfl
  let sScaleBcast := ValueSplit.dotGeneral broadcast3DSpec rfl
    ⟨broadcast3DSpec_outputShape? batch seq dim⟩ f3 sOnes sScale3
  let c4 := tTy :: c3
  let tr4 : TrackedCtx c4 := ⟨trivial, tr3⟩
  let f4 : SumFree (ctxTy c4) := .product (.tensor [batch, seq, dim] (.real .all)) f3
  let fo4 := FirstOrderContext.cons (.tensor [batch, seq, dim] (.real .all)) fo3
  let c4i := Ty.index [batch, seq, dim] :: c4
  let tr4i : TrackedCtx c4i := ⟨trivial, tr4⟩
  let f4i : SumFree (ctxTy c4i) := .product (.index [batch, seq, dim]) f4
  let fo4i := FirstOrderContext.cons (.index [batch, seq, dim]) fo4
  let sIdx4 := ValueSplit.var tr4i f4i (.head : Var c4i (.index [batch, seq, dim]))
    (firstOrderVar fo4i .head) rfl
  let sScale4 := ValueSplit.var tr4i f4i (.tail .head : Var c4i tTy)
    (firstOrderVar fo4i (.tail .head)) rfl
  let sMeanSq4 := ValueSplit.var tr4i f4i (.tail (.tail .head) : Var c4i tNNTy)
    (firstOrderVar fo4i (.tail (.tail .head))) rfl
  let sX4 := ValueSplit.var tr4i f4i (.tail (.tail (.tail .head)) : Var c4i tTy)
    (firstOrderVar fo4i (.tail (.tail (.tail .head)))) rfl
  let sScale4At := ValueSplit.tensorIndex f4i sScale4 sIdx4
  let sX4At := ValueSplit.tensorIndex f4i sX4 sIdx4
  let sMeanSq4At := ValueSplit.tensorIndex f4i sMeanSq4 sIdx4
  let sHalf4 := ValueSplit.literal tr4i trivial f4i (.real .positive) h
  let sPosVar4 := ValueSplit.binAdd (d := .positive) (e := .nonneg) (r := .positive) rfl
    f4i sHalf4 sMeanSq4At
  let sRms4 := ValueSplit.sqrt (d := .positive) (r := .positive) rfl f4i sPosVar4
  let sDiv4 := ValueSplit.binDiv (d := .all) (e := .positive) (r := .all) rfl f4i sX4At sRms4
  let sMul4 := ValueSplit.binMul (d := .all) (e := .all) (r := .all) rfl f4i sScale4At sDiv4
  let sOut := ValueSplit.tabulate (context := c4) (shape := [batch, seq, dim]) (element := .real .all)
    f4 sMul4
  ValueSplit.letIn ctxFree sScale
    (ValueSplit.letIn f1 sXW
      (ValueSplit.letIn f2 sMeanSq
        (ValueSplit.letIn f3 sScaleBcast sOut)))
    (rmsNorm3D_pure eps scalePure xPure)

end RePPL.NN.Norm
