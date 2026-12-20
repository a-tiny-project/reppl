module

public section

set_option autoImplicit false

namespace Examples.Studies.OpenRelations

structure Report where
  src : Nat
  rel : Nat
  left : Nat
  right : Nat
  deriving Repr, Inhabited

structure Prompt where
  src : Nat
  word : Nat
  answer : Option Nat
  deriving Repr, Inhabited

structure Scene where
  reports : List Report
  prompts : List Prompt
  deriving Repr, Inhabited

structure Corpus where
  names : Array String := #[]
  labels : Array String := #[]
  words : Array String := #[]
  scenes : List Scene := []
  deriving Repr, Inhabited

def Scene.entities (s : Scene) : List Nat :=
  (s.reports.flatMap fun r => [r.src, r.left, r.right]).eraseDups

def Scene.pool (s : Scene) (x : Nat) : List Nat :=
  match s.entities.erase x with
  | [] => [x]
  | others => others

def Corpus.question (c : Corpus) : Prompt :=
  c.scenes.getLast!.prompts.getLast!

def Corpus.candidates (c : Corpus) : List Nat :=
  c.scenes.getLast!.pool c.question.src

private def intern (xs : Array String) (token : String) : Except String (Nat × Array String) := do
  if token.isEmpty || token == "?" || token == "|" || token.any Char.isWhitespace then
    throw s!"Invalid token '{token}'"
  let i := xs.idxOf token
  return (i, if i == xs.size then xs.push token else xs)

private def readReport (c : Corpus) (line : String) : Except String (Report × Corpus) := do
  let (x, r, y, z) ← match line.splitOn " " with
    | [x, r, y] => pure (x, r, y, y)
    | [x, r, y, "|", z] =>
      if y == z then throw "Write a single target when both alternatives agree"
      else pure (x, r, y, z)
    | _ => throw s!"Expected 'x r y' or 'x r y | z' in '{line}'"
  let (src, names) ← intern c.names x
  let (rel, labels) ← intern c.labels r
  let (left, names) ← intern names y
  let (right, names) ← intern names z
  return (⟨src, rel, left, right⟩, {c with names, labels})

private def readPrompt (c : Corpus) (s : Scene) (line : String) :
    Except String (Prompt × Corpus) := do
  let ["?", x, w, y] := line.splitOn " " | throw s!"Expected '? x w y' in '{line}'"
  let src := c.names.idxOf x
  unless s.entities.contains src do throw s!"Unknown subject '{x}' in this scene"
  let (word, words) ← intern c.words w
  let answer ← if y.isEmpty then pure none else do
    let dst := c.names.idxOf y
    unless (s.pool src).contains dst do throw s!"Invalid answer '{y}' for '{x}' in this scene"
    pure (some dst)
  return (⟨src, word, answer⟩, {c with words})

def parse (text : String) : Except String Corpus := do
  let mut c : Corpus := {}
  let mut done := false
  for block in text.splitOn "\n\n" do
    let mut s : Scene := ⟨[], []⟩
    for line in block.splitOn "\n" do
      if done then throw "Only the last prompt may be unanswered"
      if line.startsWith "? " then
        let (q, next) ← readPrompt c s line
        c := next
        s := {s with prompts := q :: s.prompts}
        done := q.answer.isNone
      else
        unless s.prompts.isEmpty do throw "Start a new scene before adding more reports"
        let (r, next) ← readReport c line
        c := next
        s := {s with reports := r :: s.reports}
    c := {c with scenes := ⟨s.reports.reverse, s.prompts.reverse⟩ :: c.scenes}
  unless done do throw "End with an unanswered prompt followed by one space"
  return {c with scenes := c.scenes.reverse}

end Examples.Studies.OpenRelations
