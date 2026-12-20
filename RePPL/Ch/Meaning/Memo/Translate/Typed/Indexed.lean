module

public import RePPL.Ch.Meaning.Memo.Translate.Typed.Indexed.Sound
public import RePPL.Ch.Meaning.Memo.Translate.Certificate
meta import Trust.Claim

public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo.Translate.Typed.Indexed

open Probability Syntax.Core Syntax.Type Data

variable {shape : Shape} {result : Ty} {base : Ctx} (ops : IndexedStore shape result) {body : Code (.index shape :: base) .prob result}

theorem safeReader : SafeReader (reader ops body) (Safe body Measure.Set.univ) :=
  fun bodySafe keySafe => reader_safe bodySafe keySafe

@[trust_claim] theorem refines {grade : Grade} {ty : Ty}
    {rest : Code (Table (.index shape) result :: base) grade ty}
    {out : Code (ops.Store :: base) grade (.product ty ops.Store)}
    (firstOrder : Syntax.FirstOrder result) (bodySafe : Safe body Measure.Set.univ)
    (walk : Translates (some (reader ops body)) (Safe body Measure.Set.univ) .here rest out) :
    Rewrite.LawRefines (Phrase.bind (Code.mem (.index shape) body) rest) (projectFrom ops.initial out) :=
  Model.allocation_lawRefines (model ops firstOrder bodySafe) (fun _ => trivial) (normalized ops firstOrder bodySafe)
    (Safe.mem_firstOrder (.index shape) bodySafe firstOrder) ops.initial_safe (realize_empty ops firstOrder bodySafe)
    walk.1 (walk.2 bodySafe).1
    (code_fundamental _ (reads ops firstOrder bodySafe) (normalized ops firstOrder bodySafe) (walk.2 bodySafe).2)

inductive Compiled {shape : Shape} {result : Ty} (ops : IndexedStore shape result) :
    {base : Ctx} → {grade : Grade} → {ty : Ty} → Code base grade ty → Code base grade ty → Prop where
  | table {base : Ctx} {grade : Grade} {ty : Ty}
      {body : Code (.index shape :: base) .prob result}
      {rest : Code (Table (.index shape) result :: base) grade ty}
      {out : Code (ops.Store :: base) grade (.product ty ops.Store)}
      (firstOrder : Syntax.FirstOrder result) (bodySafe : Safe body Measure.Set.univ)
      (walk : Total (reader ops body) (Safe body Measure.Set.univ) →
        Translates (some (reader ops body)) (Safe body Measure.Set.univ) .here rest out) :
      Compiled ops (Phrase.bind (Code.mem (.index shape) body) rest) (projectFrom ops.initial out)

theorem Compiled.lawRefines {ops : IndexedStore shape result} {grade : Grade} {ty : Ty}
    {source target : Code base grade ty} (compiled : Compiled ops source target) :
    Rewrite.LawRefines source target := by
  cases compiled with
  | table firstOrder bodySafe walk => exact refines ops firstOrder bodySafe (walk (total ops firstOrder))

end RePPL.Ch.Meaning.Memo.Translate.Typed.Indexed
