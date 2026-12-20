module

public import RePPL.Ch.Data.IndexedStore.Dense
public import RePPL.Ch.Meaning.Memo.Translate.Typed.Indexed
import RePPL.Ch.Meaning.Safe.TacticAttr
meta import RePPL.Ch.Meaning.Safe.TacticAttr
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo.Translate.Typed.Dense

open Probability Syntax.Core Syntax.Type Syntax.Binding Data.IndexedStore

abbrev Store := Cells

abbrev carried (shape : Shape) (result : Ty) := Indexed.carried (dense shape result)

variable {shape : Shape} {result : Ty} {base target : Ctx}
  {body : Code (.index shape :: base) .prob result}

abbrev empty : Val target (Store shape result) := (dense shape result).initial

abbrev put : Val (result :: .index shape :: Store shape result :: target) (Store shape result) :=
  (dense shape result).put.rename (Renaming.lift (Renaming.lift (Renaming.lift Renaming.empty)))

abbrev reader (body : Code (.index shape :: base) .prob result) :
    Reader (carried shape result) base :=
  Indexed.reader (dense shape result) body

@[safe_rule] theorem empty_safe :
    Safe (empty (shape := shape) (result := result) (target := target)) Measure.Set.univ :=
  (dense shape result).initial_safe

@[safe_rule] theorem put_safe :
    Safe (put (shape := shape) (result := result) (target := target)) Measure.Set.univ :=
  Safe.rename _ _ (dense shape result).putSafe

@[safe_rule] theorem reader_safe {source : Ctx} {hole : Hole (carried shape result) base source target}
    {key : Val target (.index shape)} (bodySafe : Safe body Measure.Set.univ)
    (keySafe : Safe key Measure.Set.univ) :
    Safe (reader body hole key) Measure.Set.univ :=
  Indexed.reader_safe bodySafe keySafe

theorem safeReader : SafeReader (reader body) (Safe body Measure.Set.univ) :=
  Indexed.safeReader (dense shape result)

theorem total (firstOrder : Syntax.FirstOrder result) : Total (reader body) (Safe body Measure.Set.univ) :=
  Indexed.total (dense shape result) firstOrder

@[trust_claim] theorem refines {grade : Grade} {ty : Ty}
    {rest : Code (Table (.index shape) result :: base) grade ty}
    {out : Code (Store shape result :: base) grade (.product ty (Store shape result))}
    (firstOrder : Syntax.FirstOrder result) (bodySafe : Safe body Measure.Set.univ)
    (walk : Translates (some (reader body)) (Safe body Measure.Set.univ) .here rest out) :
    Rewrite.LawRefines (Phrase.bind (Code.mem (.index shape) body) rest) (projectFrom empty out) :=
  Indexed.refines (dense shape result) firstOrder bodySafe walk

end RePPL.Ch.Meaning.Memo.Translate.Typed.Dense
