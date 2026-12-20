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

/-! # RePPL.Memo

Stochastic memoization peer guarantee library: store-passing `mem`/`memRec` translation, eager and CPS compilation, and recursive memo families. -/

@[expose] public section

namespace RePPL

export Inference.Memo (memoOnDemand memoEager memoIndexed memoDense)

end RePPL
