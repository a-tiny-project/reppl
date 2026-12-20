module

public import RePPL.NN.Activations
public import RePPL.NN.Linear
public import RePPL.NN.MLP
public import RePPL.NN.Embedding
public import RePPL.NN.Norm
public import RePPL.NN.Attention
public import RePPL.NN.Optim

/-! # Neural networks in λCh

We can write a network and its parameter updates as λCh programs. For example,
`linear` applies a layer to one input and `batchedLinear` applies the same
parameters to a batch. Both use `Phrase.dotGeneral`. The `MLP` constructors
compose layers and add residual connections.

* `Activations` includes `relu`, `tanh`, `logistic`, `gelu`, `silu`, `softmax`
  and `logSoftmax`, as well as smooth variants for differentiating
  expectations.
* `Embedding` looks up individual indices, sequences or batches. Its
  derivative accumulates contributions from repeated indices with
  `Phrase.scatterAdd`.
* `Norm` provides `rmsNorm` and `layerNorm` with a positive stabilizing
  constant and `ValueSplit` proofs.
* `Attention` implements scaled dot-product attention and a multi-head
  `TransformerBlock`. Checkpointing lets the backward pass recompute
  intermediate scores and probabilities, leaving the forward computation
  available for fusion.
* `Optim` defines `sgdStep` and the bias-corrected `adamwStep` as pure updates
  on trees of parameters with a `Euclidean` instance. -/

@[expose] public section
