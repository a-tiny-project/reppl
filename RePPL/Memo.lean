module

public import RePPL.Ch.Data.IndexedStore.Association
public import RePPL.Ch.Data.IndexedStore.Dense
public import RePPL.Ch.Meaning.Memo.Translate.Typed.Dense
public import RePPL.Inference.Memo.Compile
public import RePPL.Inference.Memo.Deliver
public import RePPL.Inference.Memo.Eager
public import RePPL.Inference.Memo.FetchAttr
public import RePPL.Inference.Memo.Gather
public import RePPL.Inference.Memo.Indexed
public import RePPL.Inference.Memo.Keys
public import RePPL.Inference.Memo.Plan
public import RePPL.Inference.Memo.Reads
public import RePPL.Inference.Memo.Sites
public import RePPL.Inference.Memo.StoreAdmission
public import RePPL.Inference.Memo.Strategy
public import RePPL.Inference.Memo.Translate

/-! # Stochastic memoization

If a model samples a value for each person, two observations of the same
person should use the same draw. A memoized stochastic function associates a
draw with a key and returns it on subsequent calls with that key.

The library translates `mem` and `memRec` into programs that pass a store
between calls. It includes rules for recursive families, eager evaluation and
compilation using continuations. -/

@[expose] public section

namespace RePPL

export Inference.Memo (memoOnDemand memoEager memoIndexed memoDense)

end RePPL
