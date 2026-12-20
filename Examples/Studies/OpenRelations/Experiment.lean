module

public import Examples.Studies.OpenRelations.Exact

public section

set_option autoImplicit false

namespace Examples.Studies.OpenRelations.Experiment

inductive Task where
  | shared
  | owners
  deriving BEq, Repr

def Task.hops : Task → Nat
  | .shared => 2
  | .owners => 4

private def properties (test : Bool) : List (Nat × Nat) :=
  if test then [(0, 0), (0, 1), (1, 0), (1, 2), (2, 1)]
  else [(0, 0), (0, 1), (1, 0)]

def Task.size (task : Task) (test : Bool) : Nat :=
  (if task == .owners then 2 else 1) * (properties test).length + if test then 6 else 4

private def entity (task : Task) (test : Bool) (tag : String) (offset i : Nat) : String :=
  s!"{tag}{10 + (offset + i) % task.size test}"

private def facts (task : Task) (test : Bool) (name : Nat → String) (offset : Nat) : String :=
  let link := fun x r y => s!"{name x} {r} {name y}\n"
  let attrs := properties test
  let base := if task == .owners then attrs.length else 0
  let first := base + attrs.length
  let second := first + if test then 3 else 2
  let links := (List.range base).map fun x => link x "teg" (x + base)
  let edges := attrs.zipIdx.flatMap fun ((a, b), i) =>
    [link (base + i) "nuv" (first + a), link (base + i) "pel" (second + b)]
  String.join ((links ++ edges).rotateLeft offset)

structure Trial where
  text : String
  target : String
  deriving Repr

def paired (left right : Task) (count offset : Nat) (swapped second : Bool)
    (fresh := false) : Trial := Id.run do
  let task := if left == .owners || right == .owners then Task.owners else .shared
  let subject := fun (t : Task) (test : Bool) => if task == t then 0 else (properties test).length
  let answer := fun (other : Bool) => if swapped == other then 1 else 2
  let mut text := ""
  for i in [:count] do
    let name := entity task false s!"t{i}n" (3 * i)
    let a := subject left false
    let b := subject right false
    text := text ++ facts task false name i ++
      s!"? {name a} dax {name (a + answer false)}\n? {name b} wug {name (b + answer true)}\n\n"
  let test := entity task true "v" offset
  let word := if fresh then "zif" else if second then "wug" else "dax"
  let start := subject (if second then right else left) true
  return ⟨text ++ facts task true test offset ++ s!"? {test start} {word} ", test (start + answer second)⟩

def trial (task : Task) (count offset : Nat) (swapped second : Bool) (fresh := false) : Trial :=
  paired task task count offset swapped second fresh

def chain (distance count : Nat) : Trial := Id.run do
  let mut text := ""
  let mut target := ""
  for i in [:count+1] do
    let name := fun (j : Nat) => s!"e{i}n{j}"
    for j in [:distance] do text := text ++ s!"{name j} p {name (j+1)}\n"
    text := text ++ s!"? {name 0} dax "
    target := name distance
    if i < count then text := text ++ target ++ "\n\n"
  return ⟨text, target⟩

structure Score where
  target : String
  learned : List (String × Rat)
  shorter : List (String × Rat)
  fresh : List (String × Rat)
  deriving Repr

def evaluate (task : Task) (count : Nat) : Except String (List Score) := do
  let mut scores := []
  for offset in [:task.size true] do
    for swapped in [false, true] do
      for second in [false, true] do
        let stimulus := trial task count offset swapped second
        let c ← parse stimulus.text
        let control ← parse (trial task count offset swapped second true).text
        let learned ← Exact.discover c
        let shorter := Exact.predict c (task.hops - 2)
        let fresh ← Exact.discover control
        scores := ⟨stimulus.target, learned.answers, shorter.answers, fresh.answers⟩ :: scores
  return scores.reverse

end Examples.Studies.OpenRelations.Experiment
