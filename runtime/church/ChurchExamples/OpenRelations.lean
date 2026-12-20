import Examples.Studies.OpenRelations.Condition
import Examples.Studies.OpenRelations.ManyWords
import Church.Sampler

set_option autoImplicit false

namespace ChurchExamples.OpenRelations

open RePPL.Ch RePPL.Ch.Syntax.Core Church.Sampler
open Examples.Studies.OpenRelations

abbrev Result := ty% ℕ × 𝔹 × ℝ≥0

def sampled (c : Corpus) : Code [] .prob Result :=
  let program := weightedAnswer none c true
  let b := c.names.idxOf "b"
  ch% do
    let r ← program
    return (r.1.1.length, r.1.2 == b, r.2)

structure Totals where
  one : Weighted := {}
  answer : Weighted := {}
  averaged : Weighted := {}
  exhausted : Nat := 0

def conditionalB (words hops : Nat) (weight : Float) : Float :=
  let baseline := (1 : Float).scaleB (-(words : Int))
  if hops % 2 == 0 || weight == baseline then 1/2
  else
    let change := (7/16 : Float).scaleB (-(hops : Int))
    if weight > baseline then 1/2 + change else 1/2 - change

def report (name : String) (estimate : Weighted) (reference : Rat) : IO Unit := do
  let target := reference.num.toFloat / reference.den.toFloat
  IO.println s!"{name}\t{target}\t{estimate.value}\t{estimate.error}"

def main : IO Unit := do
  let words := 12
  let attempts := 32768
  let seeds : List UInt64 := [42, 43, 44, 45]
  let c ← IO.ofExcept (parse (ManyWords.text words))
  let program ← compileClosed (sampled c) .exact (s := ⟨.unit, .sum .unit Result⟩)
    (data := some ⟨1 <<< 16, none⟩)
  let mut totals : Totals := {}
  for seed in seeds do
    totals ← program.fold () seed attempts totals fun t result => do
      match result with
      | .inl _ => return {t with exhausted := t.exhausted + 1}
      | .inr (hops, answer, w) =>
        unless w.isFinite && w > 0 do throw (IO.userError "Invalid weight")
        return {t with
          one := t.one.push w (if hops == 1 then 1 else 0)
          answer := t.answer.push w (if answer then 1 else 0)
          averaged := t.averaged.push w (conditionalB words hops.toNat w)}
  IO.println s!"{words} training words, {attempts} draws per seed {seeds}, {totals.exhausted} exhausted"
  unless totals.exhausted == 0 && totals.answer.sumW > 0 do
    throw (IO.userError "No estimate with exhausted runs or zero total weight")
  let ess := totals.answer.sumW * totals.answer.sumW / totals.answer.sumW2
  IO.println s!"Effective sample size {ess}"
  IO.println "event\texact\testimate\tstandard error"
  let exact := ManyWords.forecast words
  report "P(L=1)" totals.one exact.oneHop
  report "P(b) sampled" totals.answer exact.answerB
  report "P(b) averaged" totals.averaged exact.answerB

#eval main

end ChurchExamples.OpenRelations
