module

public import RePPL.Ch.Meaning.Memo.Gather
public import RePPL.Inference.Memo.Indexed
meta import RePPL.Inference.Memo.Indexed
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Memo.Gather

open Probability Ch.Syntax.Core Ch.Syntax.Type Ch.Data Ch.Meaning

variable {lanes keys : Shape} {value : Ty}

abbrev Body (lanes keys : Shape) (value : Ty) :=
  Code [.index keys, .tensor lanes (.index keys)] .prob value

abbrev Implementation (body : Body lanes keys value) :=
  {target // Rewrite.LawRefines (Ch.Meaning.Memo.Gather.source (Val.var .head) body) target}

variable (i : Shape.Index lanes) {body : Body lanes keys value}
  (order : Ch.Syntax.FirstOrder value) (bodySafe : Safe body Measure.Set.univ)

@[trust_claim] def indexed (store : IndexedStore keys value) : Implementation body := by
  refine ⟨?out, ?proof⟩
  case proof =>
    refine (Ch.Meaning.Memo.Gather.sequential i (Safe.var _)).trans ?_
    memo_store store

@[trust_claim] def broadcast (fallback : Implementation body) : Implementation body :=
  ⟨_, Ch.Meaning.Memo.Gather.specialize i (Safe.var _) bodySafe order fallback.property⟩

end RePPL.Inference.Memo.Gather
