module

public import RePPL.Ch.Meaning.Rewrite

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Rewrite.Exchange

open Probability
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding

variable {context : Ctx} {first second result : Ty} {left middle right : Grade}

def exchanged (source : Code context left first) (other : Code context middle second)
    (rest : Code (second :: first :: context) right result) :
    Code context (Grade.join left (Grade.join middle right)) result :=
  Space.Laws.join_exchange left middle right ▸
    Phrase.bind other (Phrase.bind (source.weaken second) (rest.rename Space.Laws.swap))

theorem exchange_lawRefines (source : Code context left first)
    (placed : Code (first :: context) middle second)
    (rest : Code (second :: first :: context) right result) {other : Code context middle second}
    (reads : PartialRenaming.dropHead? placed = some other)
    (sourceSafe : Safe source Measure.Set.univ) (otherSafe : Safe other Measure.Set.univ)
    (restSafe : Safe rest Measure.Set.univ) :
    LawRefines (Phrase.bind source (Phrase.bind placed rest)) (exchanged source other rest) := by
  obtain rfl := PartialRenaming.weaken_of_dropHead? reads
  have safe : Safe (Phrase.bind source (Phrase.bind (other.weaken first) rest)) Measure.Set.univ :=
    Safe.bind sourceSafe (Safe.bind (Safe.rename other _ otherSafe) restSafe)
  have same := Safe.Equations.bind_exchange source other rest safe sourceSafe otherSafe restSafe
  cases left <;> cases middle <;> cases right <;>
    exact LawRefines.of_meaning_eq safe
      (Safe.bind otherSafe
        (Safe.bind (Safe.rename source _ sourceSafe) (Safe.rename rest _ restSafe)))
      same.symm

end RePPL.Ch.Meaning.Rewrite.Exchange
