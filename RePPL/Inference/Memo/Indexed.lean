module

public import RePPL.Ch.Meaning.Memo.Translate.Typed.Indexed
public import RePPL.Inference.Memo.Compile
import RePPL.Ch.Meaning.Safe.Tactic
import RePPL.Ch.Syntax.FirstOrderDecision
meta import Trust.Claim

public section

set_option autoImplicit false

namespace RePPL.Inference.Memo

open Probability Ch.Syntax.Core Ch.Syntax.Type Ch.Data Ch.Meaning Ch.Meaning.Memo.Translate

@[trust_claim] theorem withStore {shape : Shape} {result ty : Ty} {base : Ctx} {grade : Grade}
    (ops : IndexedStore shape result) {body : Code (.index shape :: base) .prob result}
    {rest : Code (Table (.index shape) result :: base) grade ty}
    {out : Code (ops.Store :: base) grade (.product ty ops.Store)}
    (firstOrder : Ch.Syntax.FirstOrder result) (bodySafe : Safe body Measure.Set.univ)
    (walk : Typed.Total (Typed.Indexed.reader ops body) (Safe body Measure.Set.univ) →
      Translates (some (Typed.Indexed.reader ops body)) (Safe body Measure.Set.univ) .here rest out) :
    Rewrite.LawRefines (Phrase.bind (Code.mem (.index shape) body) rest) (projectFrom ops.initial out) :=
  (Typed.Indexed.Compiled.table (ops := ops) firstOrder bodySafe walk).lawRefines

macro "memo_store" ops:(ppSpace colGt term)? : tactic => do
  let build ← match ops with
    | some ops => `(tactic| refine withStore $ops (out := ?out) ?order ?drawSafe ?translated)
    | none => `(tactic| first
      | refine Typed.Indexed.Compiled.table (out := ?out) ?order ?drawSafe ?translated
      | fail "expected a leading table whose key shape and entry type match the store")
  `(tactic| (
    $build:tactic
    case order => first | assumption | first_order
    case drawSafe => safe
    case translated =>
      intro
      memo_walk))

end RePPL.Inference.Memo
