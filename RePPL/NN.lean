module

public import RePPL.NN.Activations
public import RePPL.NN.Linear
public import RePPL.NN.MLP
public import RePPL.NN.Embedding
public import RePPL.NN.Norm
public import RePPL.NN.Attention
public import RePPL.NN.Optim

/-! # RePPL.NN

First-class typed `λCh` neural layer and optimizer library:
- `RePPL.NN.Activations`: tensorized `relu`, `tanh`, `logistic`, exact `gelu`,
  `silu`, smooth `ADEV`-differentiable variants, and `softmax` / `logSoftmax`.
- `RePPL.NN.Linear` & `RePPL.NN.MLP`: typed `LinearParams`, `linear` /
  `batchedLinear` (`Phrase.dotGeneral`), and composable / residual `MLP` builders.
- `RePPL.NN.Embedding`: `EmbeddingParams` and single/sequence/batch lookup
  combinators lowering adjoints to bulk `Phrase.scatterAdd`.
- `RePPL.NN.Norm`: `rmsNorm` and `layerNorm` with positive `eps : Domain.RatIn
  .positive` variance denominators and zero-`sorry` `ValueSplit` witnesses.
- `RePPL.NN.Attention`: checkpointed scaled dot-product `attention` and
  multi-head `TransformerBlock` preserving single-use `scores`/`P` off the
  primal tape for FlashAttention fusion.
- `RePPL.NN.Optim`: pure `λCh` `sgdStep` and bias-corrected `adamwStep` over
  any `Euclidean` parameter tree for device-resident GPU mutable state slots. -/

@[expose] public section
