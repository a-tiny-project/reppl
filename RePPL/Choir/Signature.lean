import RePPL.Choir.Dialect

/-! What a module's program takes and what it answers.

A module's signature follows from its shape. An entry region argument `A`
gives `A` to the program's value. Otherwise a value `arrow A B` gives `A` to
`B`. Otherwise the argument is `unit`. A module holding any `church.loop`
answers `sum unit value`: `inl ()` when a loop exhausted and `inr v` when every
loop accepted, the retry's own type.

The church runtime derives the same signature from the written module
(`choir/src/signature.zig`). A caller names the keys it expects, and the
runtime checks their length before it reads the module and refuses a module
whose signature has other keys, so `Module.admit` checks these keys first.

An atom crosses as one word, its index in the module's table of atoms: the
distinct values of its `church.atom` operations, sorted. The runtime derives
the same table from the written module, and sorting makes it a function of the
set of names alone, so neither side's walk order, nor hoisting, moves an
index. -/

set_option autoImplicit false

namespace RePPL.Choir

open RePPL.Ch

/-- What a program takes and what it answers. -/
structure Signature where
  argument : Ty
  answer : Ty
  deriving DecidableEq, Repr

/-- The signature of a module with no loop and no entry argument whose value
has type `value`: an arrow takes its domain, and anything else takes `unit`. -/
@[reducible] def Signature.closed : Ty → Signature
  | .arrow argument answer => ⟨argument, answer⟩
  | answer => ⟨.unit, answer⟩

/-- A signature's type keys, for a message. -/
def Signature.describe (s : Signature) : String :=
  s!"{typeKey s.argument} to {typeKey s.answer}"

mutual

private def opLoops : Op → Bool
  | .mk mnemonic _ _ _ regions => mnemonic == .loop || regionsLoop regions

private def regionLoops : Region → Bool
  | .mk _ body _ => opsLoop body

private def opsLoop : List Op → Bool
  | [] => false
  | op :: rest => opLoops op || opsLoop rest

private def regionsLoop : List Region → Bool
  | [] => false
  | region :: rest => regionLoops region || regionsLoop rest

end

/-- What a module's program takes, and the type of the value it computes from
it, before a loop's tag: an entry argument and the program's value, or an
arrow's domain and codomain, or `unit` and the value. -/
def Module.parts (module : Module) : Ty × Ty :=
  match module.entry.argument, module.result with
  | some argument, result => (argument, result)
  | none, .arrow argument result => (argument, result)
  | none, result => (.unit, result)

mutual

/-- Add the values of the `church.atom` operations at and under an operation
to `found`. -/
private def opAtoms : Op → List String → List String
  | .mk mnemonic _ _ attributes regions, found =>
      let found := match mnemonic, attributes.lookup "value" with
        | .atom, some (.string value) => value :: found
        | _, _ => found
      regionsAtoms regions found

private def regionAtoms : Region → List String → List String
  | .mk _ body _, found => opsAtoms body found

private def opsAtoms : List Op → List String → List String
  | [], found => found
  | op :: rest, found => opsAtoms rest (opAtoms op found)

private def regionsAtoms : List Region → List String → List String
  | [], found => found
  | region :: rest, found => regionsAtoms rest (regionAtoms region found)

end

/-- The module's table of atoms, as the rule this file opens with states: the
distinct values of its `church.atom` operations, in the order of their bytes.
An atom crosses as its index here. -/
def Module.atoms (module : Module) : Array String :=
  let sorted := (regionAtoms module.entry []).mergeSort fun left right => !(right < left)
  sorted.foldl (init := #[]) fun table name =>
    if table.back? == some name then table else table.push name

/-- A module's signature, by the rule this file opens with. -/
def Module.signature (module : Module) : Signature :=
  let (argument, value) := module.parts
  { argument, answer := if regionLoops module.entry then .sum .unit value else value }

end RePPL.Choir
