module

public import RePPL.NN.Activations
public import RePPL.Ch.Surface.Derived.TensorOps
public import RePPL.Inference.ADEV.Requests.Directional
meta import RePPL.Ch.Surface.Notation
meta import Trust.Claim

@[expose] public section

/-! # Typed `λCh` symbol embedding tables (`tensorIndex` forward -> `scatterAdd` adjoint)

Defines `EmbeddingParams vocabDim embedDim` with its `Euclidean` instance and
single-entry, 1D batched, and 2D sequence/batch lookup combinators structured
so reverse-mode `Unzip` automatically recognizes `ValueSplit.tabulateGather`
and emits bulk `scatterAdd` in `covectorCode`. -/

set_option autoImplicit false

namespace RePPL.NN.Embedding

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Surface.Derived.TensorOps
open RePPL.Inference.ADEV.Requests.Directional
open RePPL.NN.Activations

/-- Parameter type `ℝ^([vocabDim, embedDim])` for a symbol embedding table. -/
abbrev EmbeddingParams (vocabDim embedDim : Nat) : Ty :=
  .tensor [vocabDim, embedDim] (.real .all)

/-- Euclidean structure on `EmbeddingParams vocabDim embedDim`. -/
def EmbeddingParams.euclidean (vocabDim embedDim : Nat) :
    Euclidean (EmbeddingParams vocabDim embedDim) :=
  .tensor [vocabDim, embedDim] .real

/-- Parameter type `ℝ^([vocabDim])` for a 1D scalar symbol table. -/
abbrev ScalarEmbeddingParams (vocabDim : Nat) : Ty :=
  .tensor [vocabDim] (.real .all)

/-- Euclidean structure on `ScalarEmbeddingParams vocabDim`. -/
def ScalarEmbeddingParams.euclidean (vocabDim : Nat) :
    Euclidean (ScalarEmbeddingParams vocabDim) :=
  .tensor [vocabDim] .real

/-- Expand a sequence of token IDs `tokens : Fin seq → Fin vocabDim` into 2D
gather coordinates `Shape.Curried [seq, embedDim] (Shape.Index [vocabDim, embedDim])`
mapping `(t, d) ↦ (tokens t, d)`. -/
def seqGatherCoords {vocabDim embedDim seq : Nat} (tokens : Fin seq → Fin vocabDim) :
    Shape.Curried [seq, embedDim] (Shape.Index [vocabDim, embedDim]) :=
  fun t d => (tokens t, d, ())

/-- Single-entry lookup `table[coord]`. Reverse-mode `Unzip` lowers its
adjoint `Lin.write` via `scatterAdd`. -/
def embeddingLookupEntry {context : Ctx} {vocabDim embedDim : Nat}
    (table : Val context (EmbeddingParams vocabDim embedDim))
    (coord : Val context (.index [vocabDim, embedDim])) :
    Val context (.real .all) :=
  ch% table[coord]

/-- Single-token row lookup `table[token, :] : ℝ^([embedDim])` from a static
token ID `token : Fin vocabDim`. Automatically recognized by `unzipVal?` as
`ValueSplit.tabulateGather`, emitting bulk `scatterAdd`. -/
def embeddingLookupStaticToken {context : Ctx} {vocabDim embedDim : Nat}
    (table : Val context (EmbeddingParams vocabDim embedDim))
    (token : Fin vocabDim) :
    Val context (.tensor [embedDim] (.real .all)) :=
  let coords : Shape.Curried [embedDim] (Shape.Index [vocabDim, embedDim]) :=
    fun d => (token, d, ())
  ch% ⟨i ↦ table[(coords : Fin ([vocabDim, embedDim])^([embedDim]))[i]]⟩

/-- Sequence/batch lookup `table[tokens, :] : ℝ^([seq, embedDim])` for dynamic
gather coordinate tensor `coords : (Fin ([vocabDim, embedDim]))^([seq, embedDim])`.
Automatically recognized by `unzipVal?` as `ValueSplit.tabulateGather`,
emitting a single bulk `scatterAdd` over `[vocabDim, embedDim]`. -/
def embeddingLookupBatch {context : Ctx} {vocabDim embedDim seq : Nat}
    (table : Val context (EmbeddingParams vocabDim embedDim))
    (coords : Val context (.tensor [seq, embedDim] (.index [vocabDim, embedDim]))) :
    Val context (.tensor [seq, embedDim] (.real .all)) :=
  ch% ⟨i ↦ table[coords[i]]⟩

/-- Sequence lookup `table[tokens, :] : ℝ^([seq, embedDim])` for a static token
sequence `tokens : Fin seq → Fin vocabDim`. -/
def embeddingLookupSeq {context : Ctx} {vocabDim embedDim seq : Nat}
    (table : Val context (EmbeddingParams vocabDim embedDim))
    (tokens : Fin seq → Fin vocabDim) :
    Val context (.tensor [seq, embedDim] (.real .all)) :=
  ch% embeddingLookupBatch table
    (seqGatherCoords tokens : Fin ([vocabDim, embedDim])^([seq, embedDim]))

/-- 1D scalar embedding batch gather `table[tokens] : ℝ^([seq])`. Automatically
recognized by `unzipVal?` as `ValueSplit.tabulateGather`, emitting bulk
`scatterAdd` with duplicate-token gradient accumulation. -/
def embeddingLookupScalarBatch {context : Ctx} {vocabDim seq : Nat}
    (table : Val context (ScalarEmbeddingParams vocabDim))
    (tokens : Val context (.tensor [seq] (.index [vocabDim]))) :
    Val context (.tensor [seq] (.real .all)) :=
  ch% ⟨i ↦ table[tokens[i]]⟩

/-- Purity of `embeddingLookupEntry`. -/
@[trust_claim] theorem embeddingLookupEntry_pure {context : Ctx} {vocabDim embedDim : Nat}
    {table : Val context (EmbeddingParams vocabDim embedDim)}
    {coord : Val context (.index [vocabDim, embedDim])}
    (ht : Pure table) (hc : Pure coord) : Pure (embeddingLookupEntry table coord) := by
  simp only [embeddingLookupEntry, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, ht, hc, Bool.and_true]

/-- Purity of `embeddingLookupStaticToken`. -/
@[trust_claim] theorem embeddingLookupStaticToken_pure {context : Ctx} {vocabDim embedDim : Nat}
    {table : Val context (EmbeddingParams vocabDim embedDim)} (token : Fin vocabDim)
    (ht : Pure table) : Pure (embeddingLookupStaticToken table token) := by
  simpa only [embeddingLookupStaticToken, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken,
    Phrase.admitted_rename, Ty.total, Bool.and_true] using ht

/-- Purity of `embeddingLookupBatch`. -/
@[trust_claim] theorem embeddingLookupBatch_pure {context : Ctx} {vocabDim embedDim seq : Nat}
    {table : Val context (EmbeddingParams vocabDim embedDim)}
    {coords : Val context (.tensor [seq, embedDim] (.index [vocabDim, embedDim]))}
    (ht : Pure table) (hc : Pure coords) : Pure (embeddingLookupBatch table coords) := by
  simp only [embeddingLookupBatch, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken,
    Phrase.admitted_rename, Ty.total, ht, hc, Bool.and_true]

/-- Purity of `embeddingLookupSeq`. -/
@[trust_claim] theorem embeddingLookupSeq_pure {context : Ctx} {vocabDim embedDim seq : Nat}
    {table : Val context (EmbeddingParams vocabDim embedDim)}
    (tokens : Fin seq → Fin vocabDim) (ht : Pure table) :
    Pure (embeddingLookupSeq table tokens) :=
  embeddingLookupBatch_pure ht rfl

/-- Purity of `embeddingLookupScalarBatch`. -/
@[trust_claim] theorem embeddingLookupScalarBatch_pure {context : Ctx} {vocabDim seq : Nat}
    {table : Val context (ScalarEmbeddingParams vocabDim)}
    {tokens : Val context (.tensor [seq] (.index [vocabDim]))}
    (ht : Pure table) (hk : Pure tokens) : Pure (embeddingLookupScalarBatch table tokens) := by
  simp only [embeddingLookupScalarBatch, RePPL.Ch.Syntax.Core.Pure, Phrase.admitted, Phrase.weaken,
    Phrase.admitted_rename, Ty.total, ht, hk, Bool.and_true]

end RePPL.NN.Embedding
