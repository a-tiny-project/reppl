module

public import Std.Data.HashMap

public section

set_option autoImplicit false

namespace Examples.Studies.OpenRelations

abbrev Choices (α : Type) := Array (α × Nat)

structure Chain where
  first : Choices Nat
  next : Array (Choices Nat)
  deriving BEq, Inhabited

namespace Chain

abbrev Vector := Array Rat

private def distribute (mass : Vector) (weight : Rat) (targets : Choices Nat) : Vector :=
  let count : Nat := targets.foldl (fun n entry => n + entry.2) 0
  let share := weight / (2 * (count : Rat))
  targets.foldl (fun a (j, n) => a.modify j (· + if n == 1 then share else (n : Rat) * share)) mass

def start (c : Chain) : Vector :=
  distribute (Array.replicate c.next.size 0) 1 c.first

def advance (c : Chain) (v : Vector) : Vector := Id.run do
  let mut result := Array.replicate c.next.size (0 : Rat)
  for weight in v, targets in c.next do
    if weight != 0 then result := distribute result weight targets
  return result

def closure {α κ : Type} [BEq κ] [Hashable κ] [Inhabited α]
    (capacity : Nat) (key : α → κ) (starts : Choices α) (step : α → Choices α) :
    Chain × Array α := Id.run do
  let mut index : Std.HashMap κ Nat := {}
  let mut states := #[]
  let mut first := #[]
  let mut next := #[]
  for i in [:capacity + 1] do
    if i > states.size then break
    let choices := if i == 0 then starts else step states[i-1]!
    let mut row := #[]
    for (x, n) in choices do
      let k := key x
      match index[k]? with
      | some j => row := row.push (j, n)
      | none =>
        row := row.push (states.size, n)
        index := index.insert k states.size
        states := states.push x
    if i == 0 then first := row else next := next.push row
  return (⟨first, next⟩, states)

def together (a b : Chain) : Chain × Array (Nat × Nat) :=
  let row := fun (xs ys : Choices Nat) =>
    xs.flatMap fun (i, m) => ys.map fun (j, n) => ((i, j), m * n)
  closure (a.next.size * b.next.size) id (row a.first b.first) fun (i, j) =>
    row a.next[i]! b.next[j]!

private def classes {α : Type} [BEq α] [Hashable α] (keys : Array α) : Array Nat × Array Nat := Id.run do
  let mut ids : Std.HashMap α Nat := {}
  let mut labels := #[]
  let mut reps := #[]
  for k in keys do
    match ids[k]? with
    | some i => labels := labels.push i
    | none =>
      ids := ids.insert k reps.size
      reps := reps.push labels.size
      labels := labels.push (reps.size - 1)
  return (labels, reps)

private def regroup (labels : Array Nat) (row : Choices Nat) : Choices Nat := Id.run do
  let mut counts : Std.HashMap Nat Nat := {}
  for (i, n) in row do
    counts := counts.alter labels[i]! fun v => some (v.getD 0 + n)
  return counts.toArray.qsort (fun a b => a.1 < b.1)

def lump {α : Type} [BEq α] [Hashable α] [Inhabited α] (c : Chain) (scores : Array α) :
    Chain × Array α := Id.run do
  let mut (labels, reps) := classes scores
  for _ in [:c.next.size] do
    let keys := Array.zipWith (fun i row => (i, regroup labels row)) labels c.next
    let (refined, witnesses) := classes keys
    if reps.size == witnesses.size then break
    labels := refined
    reps := witnesses
  let row := regroup labels
  return (⟨row c.first, reps.map fun i => row c.next[i]!⟩, reps.map (scores[·]!))

private structure Column where
  pivot : Nat
  source : Vector
  image : Vector

private def addScaled (v : Vector) (w : Rat) (u : Vector) : Vector :=
  if w == 0 then v else Array.zipWith (fun x y => if y == 0 then x else x + w * y) v u

private def basis (c : Chain) : Array Column := Id.run do
  let mut columns : Array Column := #[]
  let mut v := c.start
  for _ in [:c.next.size] do
    let mut x := v
    v := c.advance v
    let mut y := Array.zipWith (· - ·) x v
    for col in columns do
      let w := -y[col.pivot]!
      x := addScaled x w col.source
      y := addScaled y w col.image
    let some pivot := y.findIdx? (· != 0) | break
    let d := y[pivot]!
    columns := columns.push ⟨pivot, x.map (· / d), y.map (· / d)⟩
  return columns

private def solve (c : Chain) (columns : Array Column) (input : Vector) : Except String Vector := do
  let mut v := Array.replicate input.size (0 : Rat)
  let mut residual := input
  for col in columns do
    let w := residual[col.pivot]!
    v := addScaled v w col.source
    residual := addScaled residual (-w) col.image
  unless v.all (· ≥ 0) && v == Array.zipWith (· + ·) input (c.advance v) do
    throw "Invalid solution of the stopping equations"
  return v

structure Distribution where
  mass : Vector
  moment : Vector

def distribution (c : Chain) : Except String Distribution := do
  let valid := fun (xs : Choices Nat) =>
    !xs.isEmpty && xs.all fun (i, n) => i < c.next.size && n > 0
  unless valid c.first && c.next.all valid do throw "Incomplete transition graph"
  let columns := c.basis
  let mass ← c.solve columns c.start
  let moment ← c.solve columns mass
  unless mass.toList.sum == 1 && moment.toList.sum == 2 do
    throw "The geometric law lost probability or expected length"
  return ⟨mass, moment⟩

def capped (c : Chain) (extra : Nat) : Distribution := Id.run do
  let mut v := c.start
  let mut mass := Array.replicate v.size (0 : Rat)
  let mut moment := mass
  for i in [:extra+1] do
    if i == extra then v := v.map (2 * ·)
    mass := Array.zipWith (· + ·) mass v
    moment := Array.zipWith (fun x w => x + (i+1 : Rat) * w) moment v
    v := c.advance v
  return ⟨mass, moment⟩

end Chain

end Examples.Studies.OpenRelations
