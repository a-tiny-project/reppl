module

public import RePPL.NN.Linear
meta import RePPL.Ch.Surface.Notation
meta import Trust.Claim

@[expose] public section

/-! # Composable typed `λCh` multi-layer and residual MLPs

Defines `MLPParams` / `BatchedMLPParams` with recursive `Euclidean` instances
and composable multi-layer (`mlp`, `batchedMlp`) and residual (`residualMlpBlock`,
`residualMlpStack`) builders that bind every hidden activation with `let` so
reverse-mode `Unzip` scales linearly `O(L)` in depth. -/

set_option autoImplicit false

namespace RePPL.NN.MLP

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Inference.ADEV.Requests.Directional
open RePPL.NN.Activations RePPL.NN.Linear

/-- Parameter tree type for a 1D MLP `inDim → hiddenDims → outDim`. -/
def MLPParams : Nat → List Nat → Nat → Ty
  | inDim, [], outDim => LinearParams inDim outDim
  | inDim, h :: rest, outDim =>
      .product (LinearParams inDim h) (MLPParams h rest outDim)

/-- Euclidean structure on `MLPParams inDim hiddenDims outDim`. -/
def MLPParams.euclidean : (inDim : Nat) → (hiddenDims : List Nat) → (outDim : Nat) →
    Euclidean (MLPParams inDim hiddenDims outDim)
  | inDim, [], outDim => LinearParams.euclidean inDim outDim
  | inDim, h :: rest, outDim =>
      .product (LinearParams.euclidean inDim h) (MLPParams.euclidean h rest outDim)

/-- Parameter tree type for a batched 2D MLP `[batch, inDim] → ... → [batch, outDim]`. -/
def BatchedMLPParams : Nat → List Nat → Nat → Ty
  | inDim, [], outDim => BatchedLinearParams inDim outDim
  | inDim, h :: rest, outDim =>
      .product (BatchedLinearParams inDim h) (BatchedMLPParams h rest outDim)

/-- Euclidean structure on `BatchedMLPParams inDim hiddenDims outDim`. -/
def BatchedMLPParams.euclidean : (inDim : Nat) → (hiddenDims : List Nat) → (outDim : Nat) →
    Euclidean (BatchedMLPParams inDim hiddenDims outDim)
  | inDim, [], outDim => BatchedLinearParams.euclidean inDim outDim
  | inDim, h :: rest, outDim =>
      .product (BatchedLinearParams.euclidean inDim h) (BatchedMLPParams.euclidean h rest outDim)

/-- A 1D multi-layer perceptron applying `act` after every hidden `linear`
layer and returning raw logits from the final `linear` layer. Each intermediate
hidden state is bound via `let` for linear `O(L)` reverse-mode staging. -/
def mlp {context : Ctx}
    (act : ∀ {c : Ctx} {s : Shape}, Val c (.tensor s (.real .all)) → Val c (.tensor s (.real .all))) :
    {inDim : Nat} → (hiddenDims : List Nat) → {outDim : Nat} →
    Val context (MLPParams inDim hiddenDims outDim) →
    Val context (.tensor [inDim] (.real .all)) →
    Val context (.tensor [outDim] (.real .all))
  | _, [], _, params, x => linear params x
  | _, _ :: rest, _, params, x =>
      ch%
        let h := act (linear params.1 x)
        mlp act rest params.2 h

/-- A batched 2D multi-layer perceptron `[batch, inDim] → [batch, outDim]`
applying `act` after every hidden `batchedLinear` layer. -/
def batchedMlp {context : Ctx} {batch : Nat}
    (act : ∀ {c : Ctx} {s : Shape}, Val c (.tensor s (.real .all)) → Val c (.tensor s (.real .all))) :
    {inDim : Nat} → (hiddenDims : List Nat) → {outDim : Nat} →
    Val context (BatchedMLPParams inDim hiddenDims outDim) →
    Val context (.tensor [batch, inDim] (.real .all)) →
    Val context (.tensor [batch, outDim] (.real .all))
  | _, [], _, params, x => batchedLinear params x
  | _, _ :: rest, _, params, x =>
      ch%
        let h := act (batchedLinear params.1 x)
        batchedMlp act rest params.2 h

/-- Parameter type for a single 2-layer residual feed-forward block
`dim → hiddenDim → dim`. -/
abbrev ResidualBlockParams (dim hiddenDim : Nat) : Ty :=
  .product (BatchedLinearParams dim hiddenDim) (BatchedLinearParams hiddenDim dim)

/-- Euclidean structure on `ResidualBlockParams dim hiddenDim`. -/
def ResidualBlockParams.euclidean (dim hiddenDim : Nat) :
    Euclidean (ResidualBlockParams dim hiddenDim) :=
  .product (BatchedLinearParams.euclidean dim hiddenDim)
    (BatchedLinearParams.euclidean hiddenDim dim)

/-- Residual 2-layer MLP block `let h := x; h + W2(act(W1(h)))` with `let`
sharing so reverse-mode `Unzip` shares both primal and cotangent of `x`. -/
def residualMlpBlock {context : Ctx} {batch dim hiddenDim : Nat}
    (act : ∀ {c : Ctx} {s : Shape}, Val c (.tensor s (.real .all)) → Val c (.tensor s (.real .all)))
    (params : Val context (ResidualBlockParams dim hiddenDim))
    (x : Val context (.tensor [batch, dim] (.real .all))) :
    Val context (.tensor [batch, dim] (.real .all)) :=
  ch%
    let p := params
    let h := x
    let hidden := act (batchedLinear p.1 h)
    tensorAdd h (batchedLinear p.2 hidden)

/-- Parameter tree for a stack of `depth` distinct residual MLP blocks. -/
def ResidualStackParams (dim hiddenDim : Nat) : Nat → Ty
  | 0 => .unit
  | depth + 1 => .product (ResidualBlockParams dim hiddenDim) (ResidualStackParams dim hiddenDim depth)

/-- Stack `depth` distinct residual MLP blocks over `[batch, dim]`. -/
def residualMlpStack {context : Ctx} {batch dim hiddenDim : Nat}
    (act : ∀ {c : Ctx} {s : Shape}, Val c (.tensor s (.real .all)) → Val c (.tensor s (.real .all))) :
    (depth : Nat) →
    Val context (ResidualStackParams dim hiddenDim depth) →
    Val context (.tensor [batch, dim] (.real .all)) →
    Val context (.tensor [batch, dim] (.real .all))
  | 0, _, x => x
  | depth + 1, params, x =>
      ch%
        let h := residualMlpBlock act params.1 x
        residualMlpStack act depth params.2 h

private theorem projectFirst_pure_val {context : Ctx} {l r : Ty}
    {p : Val context (.product l r)} (hp : Pure p) : Pure (Phrase.projectFirst p) := by
  have hTot : (l.total && r.total) = true := Phrase.admitted_total p hp
  have both := Bool.and_eq_true_iff.mp hTot
  exact Bool.and_eq_true_iff.mpr ⟨both.1, Bool.and_eq_true_iff.mpr ⟨both.2, hp⟩⟩

private theorem projectSecond_pure_val {context : Ctx} {l r : Ty}
    {p : Val context (.product l r)} (hp : Pure p) : Pure (Phrase.projectSecond p) := by
  have hTot : (l.total && r.total) = true := Phrase.admitted_total p hp
  have both := Bool.and_eq_true_iff.mp hTot
  exact Bool.and_eq_true_iff.mpr ⟨both.1, Bool.and_eq_true_iff.mpr ⟨both.2, hp⟩⟩

/-- Purity of `mlp` given a purity-preserving activation `act`. -/
@[trust_claim] theorem mlp_pure
    (act : ∀ {c : Ctx} {s : Shape}, Val c (.tensor s (.real .all)) → Val c (.tensor s (.real .all)))
    (actPure : ∀ {c : Ctx} {s : Shape} {v : Val c (.tensor s (.real .all))}, Pure v → Pure (act v)) :
    {context : Ctx} → {inDim : Nat} → (hiddenDims : List Nat) → {outDim : Nat} →
    {params : Val context (MLPParams inDim hiddenDims outDim)} →
    {x : Val context (.tensor [inDim] (.real .all))} →
    Pure params → Pure x → Pure (mlp act hiddenDims params x)
  | _, _, [], _, _, _, hp, hx => linear_pure hp hx
  | _, _, h :: rest, _, params, x, hp, hx => by
      have hp1 : Pure (Phrase.projectFirst params) := projectFirst_pure_val hp
      have hpW : Pure (params.weaken (.tensor [h] (.real .all))) := by
        simpa only [RePPL.Ch.Syntax.Core.Pure, Phrase.weaken, Phrase.admitted_rename] using hp
      have hp2W : Pure (Phrase.projectSecond (params.weaken (.tensor [h] (.real .all)))) :=
        projectSecond_pure_val hpW
      exact letVal_pure (actPure (linear_pure hp1 hx))
        (mlp_pure act actPure rest hp2W rfl)

/-- Purity of `batchedMlp` given a purity-preserving activation `act`. -/
@[trust_claim] theorem batchedMlp_pure
    (act : ∀ {c : Ctx} {s : Shape}, Val c (.tensor s (.real .all)) → Val c (.tensor s (.real .all)))
    (actPure : ∀ {c : Ctx} {s : Shape} {v : Val c (.tensor s (.real .all))}, Pure v → Pure (act v)) :
    {context : Ctx} → {batch inDim : Nat} → (hiddenDims : List Nat) → {outDim : Nat} →
    {params : Val context (BatchedMLPParams inDim hiddenDims outDim)} →
    {x : Val context (.tensor [batch, inDim] (.real .all))} →
    Pure params → Pure x → Pure (batchedMlp act hiddenDims params x)
  | _, _, _, [], _, _, _, hp, hx => batchedLinear_pure hp hx
  | _, batch, _, h :: rest, _, params, x, hp, hx => by
      have hp1 : Pure (Phrase.projectFirst params) := projectFirst_pure_val hp
      have hpW : Pure (params.weaken (.tensor [batch, h] (.real .all))) := by
        simpa only [RePPL.Ch.Syntax.Core.Pure, Phrase.weaken, Phrase.admitted_rename] using hp
      have hp2W : Pure (Phrase.projectSecond (params.weaken (.tensor [batch, h] (.real .all)))) :=
        projectSecond_pure_val hpW
      exact letVal_pure (actPure (batchedLinear_pure hp1 hx))
        (batchedMlp_pure act actPure rest hp2W rfl)

/-- Purity of `residualMlpBlock` given a purity-preserving activation `act`. -/
@[trust_claim] theorem residualMlpBlock_pure {context : Ctx} {batch dim hiddenDim : Nat}
    (act : ∀ {c : Ctx} {s : Shape}, Val c (.tensor s (.real .all)) → Val c (.tensor s (.real .all)))
    (actPure : ∀ {c : Ctx} {s : Shape} {v : Val c (.tensor s (.real .all))}, Pure v → Pure (act v))
    {params : Val context (ResidualBlockParams dim hiddenDim)}
    {x : Val context (.tensor [batch, dim] (.real .all))}
    (hp : Pure params) (hx : Pure x) :
    Pure (residualMlpBlock act params x) := by
  have hxW : Pure (x.weaken (ResidualBlockParams dim hiddenDim)) := by
    simpa only [RePPL.Ch.Syntax.Core.Pure, Phrase.weaken, Phrase.admitted_rename] using hx
  exact letVal_pure hp
    (letVal_pure hxW
      (letVal_pure (actPure (batchedLinear_pure rfl rfl))
        (tensorAdd_pure rfl (batchedLinear_pure rfl rfl))))

end RePPL.NN.MLP
