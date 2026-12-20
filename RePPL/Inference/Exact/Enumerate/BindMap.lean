module

public import RePPL.Ch.Meaning.Rewrite.Pass
public import RePPL.Inference.Core.Decompose.Registry
public meta import RePPL.Inference.Core.Decompose.Registry
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Enumerate.BindMap

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Meaning.Rewrite RePPL.Ch.Meaning.Rewrite.Pass
open RePPL.Ch.Meaning.Safe (Accept)

def projected : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .bind (first := middle) (.bind _ (.ret _)) _ =>
    (Syntax.FirstOrderDecision.firstOrder? middle).isNone
  | _, _, _ => false

def exposeDraw : Step where
  apply := fun phrase => if projected phrase then association.apply phrase else none
  sound := by
    intro context judgment phrase rewritten same
    split at same
    · exact association.sound phrase rewritten same
    · contradiction
  occurrences := association.occurrences

variable {context : Ctx} {judgment : Judgment}

def applies (phrase : Phrase context judgment) : Bool :=
  fires [exposeDraw] Accept.nothing phrase

def reduceDraw (phrase : Phrase context judgment) : Except String (Phrase context judgment) :=
  .ok (normalize [exposeDraw, returning] Accept.nothing phrase.size phrase)

@[trust_claim] theorem reduceDraw_lawRefines {phrase rewritten : Phrase context judgment}
    (computed : reduceDraw phrase = .ok rewritten) : LawRefines phrase rewritten := by
  unfold reduceDraw at computed
  cases computed
  exact normalize_lawRefines [exposeDraw, returning] Accept.nothing _ phrase

attribute [scoped law_rewrite shape (when := applies)] reduceDraw_lawRefines

end RePPL.Inference.Exact.Enumerate.BindMap
