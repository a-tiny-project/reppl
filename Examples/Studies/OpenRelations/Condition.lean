module

public import Examples.Studies.OpenRelations.Sampler
public import Examples.Studies.OpenRelations.Corpus
meta import RePPL.Ch.Surface.Notation
meta import RePPL.Choir.Deliver

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.OpenRelations

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type

def encodeList {α : Type} {ty : Ty} (xs : List α) (encode : α → Val [] ty) :
    Val [] (.list ty) :=
  xs.foldr (fun x rest =>
    let v := encode x
    ch% v :: rest) (ch% [])

def Report.encode (r : Report) : Val [] Model.Report :=
  let a := r.src
  let b := r.rel
  let c := r.left
  let d := r.right
  ch% {src := a, rel := b, left := c, right := d}

def Prompt.encode (q : Prompt) : Val [] Model.Prompt :=
  let x := q.src
  let word := q.word
  ch% {src := x, word := word}

def Scene.encode (s : Scene) : Val [] Model.Scene :=
  let rs := encodeList s.reports Report.encode
  let qs := encodeList s.prompts Prompt.encode
  ch% {reports := rs, prompts := qs}

def Corpus.spellings (c : Corpus) : Val [] Model.Spellings :=
  let names := encodeList c.names.toList Model.utf8
  let labels := encodeList c.labels.toList Model.utf8
  let words := encodeList c.words.toList Model.utf8
  ch% {names := names, labels := labels, words := words}

def prior (extra : Option Nat) (shared : Bool) : Val [] Model.Prior :=
  let bound : Val [] Model.Bound := match extra with
    | none => ch% none
    | some n => ch% some (Model.ticks n)
  ch% {shared := shared, bound := bound}

#deliver draw := Model.posterior.exhibit
#deliver drawScored := Model.scored.exhibit

def weightedByte (extra : Option Nat) (c : Corpus) (text : String) (shared := false) :
    Code [] .prob (.product Model.Next (.real .nonneg)) :=
  let d := c.spellings
  let scenes := encodeList c.scenes Scene.encode
  let seen := Model.utf8 (Γ := []) text
  ch% draw (prior extra shared) d scenes seen

def weightedAnswer (extra : Option Nat) (c : Corpus) (shared := false) :
    Code [] .prob (.product (.product Model.Path .nat) (.real .nonneg)) :=
  let scenes := encodeList c.scenes Scene.encode
  let answers := c.scenes.flatMap fun s => s.prompts.filterMap (·.answer)
  let seen := encodeList (ty := .nat) answers fun y => ch% y
  let word := c.question.word
  ch% drawScored (prior extra shared) scenes seen word

end Examples.Studies.OpenRelations
