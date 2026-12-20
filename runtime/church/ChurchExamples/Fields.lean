import Examples.Fields.Inference
import Church.Sampler

set_option autoImplicit false

namespace ChurchExamples.Fields

open Examples.Fields (Interval runQueries)
open Church.Lists Church.Sampler

abbrev Scene := List (Float × Float)

def intervals : Scene :=
  [(-1, 0), (-1, 1), (0, 0), (0, 1), (0, 2), (0.5, 1.5), (1, 2), (1, 3)]

def scenes : Nat → List Scene
  | 0 => [[]]
  | n + 1 => (scenes n).flatMap fun xs => intervals.map fun i => i :: xs

def reference (items : Scene) : Float × Float :=
  let count := fun (x : Float) =>
    (items.filter fun i => decide (i.1 ≤ x ∧ x < i.2)).length
  let weight := fun (x : Float) => if count x > 0 then (3/8 : Float) else 1/8
  let still := weight 0
  let moved := weight (-1)
  (still + moved, (if count 1 > 1 then still else 0) + (if count 0 > 1 then moved else 0))

def main : IO Unit := do
  let cases := (List.range 4).flatMap scenes ++ [List.replicate 128 (0, 2)]
  let longest := cases.foldl (fun n xs => max n xs.length) 0
  let program ← compileOpen runQueries .exact
    (s := ⟨.list Interval, .sum .unit (.product (.real .nonneg) (.real .nonneg))⟩)
    (data := some ⟨1 <<< 16, some (listWords Interval longest)⟩)
  for items in cases do
    let answer ← program.call (ofList (element := Interval) items)
    let .inr (mass, joint) := answer
      | throw (IO.userError s!"Data arena exhausted for {items.length} intervals")
    unless (mass, joint) == reference items do
      throw (IO.userError s!"For {items} expected {reference items} and got {(mass, joint)}")
    if items == [(0, 2), (1, 3)] then
      IO.println s!"Evidence {mass}, joint mass {joint}, posterior {joint / mass}"
  IO.println s!"Checked {cases.length} scenes with one compiled program"

#eval main

end ChurchExamples.Fields
