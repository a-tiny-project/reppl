import RePPL.Ch.Semantics.Substitution
import RePPL.Ch.HigherOrder.Values
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch

/-- A closed pure value synthesized from its type. Empty carriers can refuse. -/
structure Canonical (ty : Ty) where
  value : Val [] ty
  pure : Pure value

namespace Canonical

/-- The first index in row-major order, when the shape has an index. -/
def zeroIndex? : (shape : Shape) → Option (Shape.Index shape)
  | [] => some ()
  | 0 :: _ => none
  | (extent + 1) :: rest => (zeroIndex? rest).map fun tail => (⟨0, Nat.zero_lt_succ extent⟩, tail)

/-- Literal entry carriers are read from the type, without choosing entries. -/
def literalType? : (ty : Ty) → Option (LiteralType ty)
  | .bool => some .bool
  | .nat => some .nat
  | .real => some .real
  | .nnreal => some .nnreal
  | .positive => some .positive
  | .unitInterval => some .unitInterval
  | .index shape => some (.index shape)
  | .product left right => do return .product (← literalType? left) (← literalType? right)
  | .tensor shape element => (literalType? element).map (.tensor shape)
  | _ => none

/-- An empty literal tensor needs no value of its element type. -/
def emptyEntries? {element : Type} : (shape : Shape) → Option (Shape.Curried shape element)
  | [] => none
  | 0 :: _ => some fun index => index.elim0
  | (_ + 1) :: rest => (emptyEntries? rest).map fun entries _ => entries

/-- Synthesize deterministic syntax. Sums prefer the left supported arm. -/
def candidate? : (ty : Ty) → Option (Val [] ty)
  | .unit => some .unit
  | .bool => some (.bool false)
  | .atom => some (.atom "")
  | .nat => some (.nat 0)
  | .real => some (.real 0)
  | .nnreal => some (.nnrat 0)
  | .positive => some (.positive ⟨1, by decide⟩)
  | .unitInterval => some (.interval ⟨0, by decide⟩)
  | .index shape => (zeroIndex? shape).map (.literal (.index shape))
  | .product left right => do return .pair (← candidate? left) (← candidate? right)
  | .sum left right =>
      match candidate? left with
      | some value => some (.inl value)
      | none => (candidate? right).map .inr
  | .tensor shape element =>
      match candidate? element with
      | some value => some (.tabulate (value.weaken _))
      | none => do
          let kind ← literalType? element
          let entries ← emptyEntries? (element := kind.Carrier) shape
          return .literal (.tensor shape kind) entries
  | .list _ => some .listNil
  | .arrow argument result => (candidate? result).map fun value => .lam (value.weaken argument)
  | .thunk _ _ => none

/-- Check purity as part of synthesis, including totality of unused sum arms. -/
@[trust_claim] def synthesize? (ty : Ty) : Option (Canonical ty) := do
  let value ← candidate? ty
  if pure : Pure value then some ⟨value, pure⟩ else none

/-- Synthesis also supplies interpretation evidence without a caller premise. -/
theorem interpretable {ty : Ty} (canonical : Canonical ty) :
    HigherOrder.Interpretable canonical.value :=
  HigherOrder.Interpretable.of_pure canonical.pure

/-- A closed value beneath any context. -/
def inContext {ty : Ty} (canonical : Canonical ty) (context : Ctx) : Val context ty :=
  canonical.value.rename (fun boundVar => nomatch boundVar)

theorem inContext_pure {ty : Ty} (canonical : Canonical ty) (context : Ctx) :
    Pure (canonical.inContext context) :=
  (canonical.value.admitted_rename _).trans canonical.pure

/-- A closed value is measurable on the one-point environment, then renamed. -/
@[trust_claim] theorem inContext_measurable {ty : Ty} (canonical : Canonical ty)
    {context : Ctx} (environment : Semantics.FirstOrderContext context)
    (result : Semantics.FirstOrder ty) :
    Semantics.ValueMeasurable environment result (canonical.inContext context) (canonical.inContext_pure context) :=
  Semantics.ValueMeasurable.rename
    (source := []) (sourceEnvironment := (True.intro : Semantics.FirstOrderContext []))
    (Problib.Measure.MeasurableMap.from_discrete result.space (canonical.value.eval Semantics.base canonical.pure))
    environment _

end Canonical
end RePPL.Ch
