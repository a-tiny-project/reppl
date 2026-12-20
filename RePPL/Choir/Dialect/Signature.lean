module

public import RePPL.Api
public import RePPL.Choir.Dialect
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Util.Path
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Util.Path
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! What a module's program takes and what it answers.

A module's signature follows from its shape. An entry region argument `A`
gives `A` to the program's value. Otherwise a value `arrow A B` gives `A` to
`B`. Otherwise the argument is `unit`. A module holding an exhaustion site, an
operation whose mnemonic loops (`Mnemonic.loops`), answers `sum unit value`:
`inl ()` when a site exhausted and `inr v` when none did, the retry's own
type.

The church runtime derives the same signature from the written module
(`runtime/native/src/signature.zig`). A caller names the keys it expects, and the
runtime checks their length before it reads the module and refuses a module
whose signature has other keys, so `Module.admit` checks these keys first.

An atom crosses as one word, its index in the module's table of atoms: the
distinct values of its `church.atom` operations, sorted. The runtime derives
the same table from the written module, and sorting makes it a function of the
set of names alone, so neither side's walk order, nor hoisting, moves an
index. -/

set_option autoImplicit false

namespace RePPL.Choir.Dialect.Signature

open RePPL.Ch RePPL.Ch.Syntax.Type

/-- What a program takes and what it answers. -/
structure _root_.RePPL.Choir.Dialect.Signature where
  argument : Ty
  answer : Ty
  deriving DecidableEq, Repr

/-- The signature of a module with no loop and no entry argument whose value
has type `value`: an arrow takes its domain, and anything else takes `unit`. -/
@[reducible] def closed : Ty → Signature
  | .arrow argument answer => ⟨argument, answer⟩
  | answer => ⟨.unit, answer⟩

/-- A signature's type keys, for a message. -/
def describe (s : Signature) : String := s!"{typeKey s.argument} to {typeKey s.answer}"

/-- Whether this operation requires an exhaustion-wrapped module result,
`sum unit value`. The classification includes state loops, data allocation,
data folds and chains, and positions. It is not a test for source recursion.
`runtime/native/src/signature.zig` reads the same classification from the
generated operation table. Nested regions contribute through `regionLoops`.
A `shapeChain` contributes only the exhaustion sites inside its step. -/
@[simp] def _root_.RePPL.Choir.Dialect.Mnemonic.loops : Mnemonic → Bool
  | .stateLoop | .dataRoll | .dataFold | .dataChain | .positions => true
  | .unit | .boolean | .atom | .natural | .real | .nonnegative | .positive | .interval | .atomEq
    | .indexEq | .indexAdd | .indexSub | .index | .tensor | .pair | .first | .second | .inl | .inr
    | .valueCase | .lam | .app | .select | .realWiden | .realClassify | .realAdd | .realMul
    | .realSub | .realDiv | .realExp | .realLog | .realLgamma | .realLog1p | .realSin | .realCos
    | .realAtan | .realNormalCdf | .realLogNormalCdf | .realTanh | .realLogistic | .realSqrt | .realPi | .natToReal
    | .natFloor | .toNNReal | .natAdd | .natSub | .natMul | .natDiv | .natMod | .natLt | .realNeg | .realLt | .reduceSum
    | .reduceMax | .reduceMin | .reduceProd | .tabulate | .tensorIndex | .dotGeneral | .scatterAdd | .ret | .uniform
    | .requirePositiveTotal | .categorical | .codeCase | .vmap | .dataUnroll | .shapeChain | .fail | .program
    | .yield =>
      false

mutual

def opLoops : Op → Bool
  | .mk mnemonic _ _ _ regions => mnemonic.loops || regionsLoop regions

/-- Whether a region contains an exhaustion site, including inside nested
regions. It tests `Mnemonic.loops` on every operation. A true result for the
module entry requires the signature's `sum unit value` exhaustion wrapper and
permits a bounded result view. This classification does not say that a call
exhausted or that the source contains a state loop. -/
def regionLoops : Region → Bool
  | .mk _ body _ => opsLoop body

def opsLoop : List Op → Bool
  | [] => false
  | op :: rest => opLoops op || opsLoop rest

def regionsLoop : List Region → Bool
  | [] => false
  | region :: rest => regionLoops region || regionsLoop rest

end

/-- What a module's program takes, and the type of the value it computes from
it, before the exhaustion tag: an entry argument and the program's value, or an
arrow's domain and codomain, or `unit` and the value. -/
def _root_.RePPL.Choir.Dialect.Module.parts (module : Module) : Ty × Ty :=
  match module.entry.argument, module.result with
  | some argument, result => (argument, result)
  | none, .arrow argument result => (argument, result)
  | none, result => (.unit, result)

mutual

/-- Add the values of the `church.atom` operations at and under an operation
to `found`. -/
def opAtoms : Op → List String → List String
  | .mk mnemonic _ _ attributes regions, found =>
      let found := match mnemonic, attributes.lookup "value" with
        | .atom, some (.string value) => value :: found
        | _, _ => found
      regionsAtoms regions found

def regionAtoms : Region → List String → List String
  | .mk _ body _, found => opsAtoms body found

def opsAtoms : List Op → List String → List String
  | [], found => found
  | op :: rest, found => opsAtoms rest (opAtoms op found)

def regionsAtoms : List Region → List String → List String
  | [], found => found
  | region :: rest, found => regionsAtoms rest (regionAtoms region found)

end

/-- The module's table of atoms, as the rule this file opens with states: the
distinct values of its `church.atom` operations, in the order of their bytes.
An atom crosses as its index here. -/
def _root_.RePPL.Choir.Dialect.Module.atoms (module : Module) : Array String :=
  let sorted := (regionAtoms module.entry []).mergeSort fun left right => !(right < left)
  sorted.foldl (init := #[]) fun table name =>
    if table.back? == some name then table else table.push name

/-- The table has at most as many atoms as the region mentions, which the
kernel can count without sorting. -/
theorem _root_.RePPL.Choir.Dialect.Module.atoms_size_le (module : Module) :
    module.atoms.size ≤ (regionAtoms module.entry []).length := by
  have step : ∀ (names : List String) (table : Array String),
      (names.foldl (init := table) fun table name =>
          if table.back? == some name then table else table.push name).size ≤
        table.size + names.length := by
    intro names
    induction names with
    | nil => intro table; simp
    | cons name rest ih =>
        intro table
        simp only [List.foldl_cons, List.length_cons]
        split
        · have := ih table; omega
        · have := ih (table.push name); simp only [Array.size_push] at this; omega
  have bound := step ((regionAtoms module.entry []).mergeSort fun left right => !(right < left)) #[]
  rw [List.length_mergeSort] at bound
  exact Nat.le_trans bound (by simp)

/-- A module's signature, by the rule this file opens with. -/
def _root_.RePPL.Choir.Dialect.Module.signature (module : Module) : Signature :=
  let (argument, value) := module.parts
  { argument, answer := if regionLoops module.entry then .sum .unit value else value }

end RePPL.Choir.Dialect.Signature

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
