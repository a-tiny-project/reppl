module

public import Examples.Studies.OpenRelations.Model
meta import RePPL.Ch.Surface.Notation

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.OpenRelations.Model

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Distributions

abbrev Layout := ty% {moreReports : List Unit, prompts : List Unit}
abbrev Bytes := ty% List (Fin [256])
abbrev Next := ty% Option (Fin [256])
abbrev Spellings := ty% {names : List Bytes, labels : List Bytes, words : List Bytes}

def utf8 {Γ : Ctx} (s : String) : Val Γ Bytes :=
  s.toUTF8.data.toList.foldr (fun (b : UInt8) (rest : Val Γ Bytes) =>
    let code : Fin 256 := b.toFin
    ch% code :: rest) (ch% [])

ch def refer (history : List ℕ) ⊢ Prob ℕ :=
  categorical (PitmanYor.Runtime.seatWeights (1/4) 2 history)

ch def plan (sizes : List Layout) ⊢ Prob (List Scene) := do
  let mut names : List ℕ := []
  let mut labels : List ℕ := []
  let mut words : List ℕ := []
  let mut scenes : List Scene := []
  for size in sizes do
    let mut rs : List Report := []
    let mut qs : List Prompt := []
    for tick in (() :: size.moreReports) do
      let x ← refer names
      let r ← refer labels
      let y ← refer (x :: names)
      let z ← refer (y :: x :: names)
      names := z :: y :: x :: names
      labels := r :: labels
      rs := rs ++ [{src := x, rel := r, left := y, right := z}]
    let xs := entities rs
    for tick in size.prompts do
      let x ← choose xs
      let w ← refer words
      words := w :: words
      qs := qs ++ [{src := x, word := w}]
    scenes := scenes ++ [{reports := rs, prompts := qs}]
  return scenes

ch def spell (forms : List Bytes) (index : ℕ) ⊢ Bytes :=
  let state := foldr (fun (form : Bytes) (s : ℕ × Bytes) =>
    (s.1 - 1, if s.1 - 1 == index then form else s.2)) ((forms.length, []) : ℕ × Bytes) forms
  state.2

ch def fact (d : Spellings) (r : Report) ⊢ Bytes :=
  let tail := if r.left == r.right then ([] : Bytes) else utf8 " | " ++ spell d.names r.right
  spell d.names r.src ++ utf8 " " ++ spell d.labels r.rel ++ utf8 " " ++
    spell d.names r.left ++ tail ++ utf8 "\n"

ch def line (d : Spellings) (q : Prompt) (y : ℕ) ⊢ Bytes :=
  utf8 "? " ++ spell d.names q.src ++ utf8 " " ++ spell d.words q.word ++ utf8 " " ++
    spell d.names y ++ utf8 "\n"

ch def uncons (ys : List ℕ) ⊢ ℕ × List ℕ :=
  match ys with
  | [] => (0, [])
  | y :: rest => (y, rest)

ch def render (d : Spellings) (scenes : List Scene) (ys : List ℕ) ⊢ Prob Bytes := do
  let mut rest := ys
  let mut out : Bytes := []
  for s in scenes do
    out := if out.length == 0 then out else out ++ utf8 "\n"
    for r in s.reports do
      out := out ++ fact d r
    for q in s.prompts do
      let next := uncons rest
      rest := next.2
      out := out ++ line d q next.1
  return out

ch def realize (prior : Prior) (d : Spellings) (scenes : List Scene) ⊢ Prob Bytes := do
  let ys ← answers prior scenes
  render d scenes ys

ch def document (prior : Prior) (sizes : List Layout) (d : Spellings) ⊢ Prob Bytes := do
  let scenes ← plan sizes
  realize prior d scenes

ch def splitAt (n : ℕ) (xs : Bytes) ⊢ Bytes × Next :=
  let state := foldr (fun (b : Fin [256]) (s : ℕ × Bytes × Next) =>
    let i := s.1 - 1
    (i, if i < n then b :: s.2.1 else s.2.1, if i == n then some b else s.2.2))
    ((xs.length, [], none) : ℕ × Bytes × Next) xs
  state.2

ch def nextByte (prior : Prior) (d : Spellings) (scenes : List Scene) (seen : Bytes)
    ⊢ Measure Next := do
  let text ← realize prior d scenes
  let cut := splitAt seen.length text
  score (if cut.1 == seen then 1 else 0)
  return cut.2

end Examples.Studies.OpenRelations.Model
