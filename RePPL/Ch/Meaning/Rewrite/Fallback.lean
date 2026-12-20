module

public import RePPL.Ch.Meaning.Rewrite.Total
public import RePPL.Ch.Surface.Canonical
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

/-! # A fallback for a total promote

`total body fallback` needs a probability code at the body's result type that
is safe everywhere; what it is never matters where the promote is safe
(`total_fallback_irrelevant`). `fallback? context ty` returns one, `ret v` for
a value `v` that `value?` finds by recursion on the type, safe on every region
by construction.

The search reads the variables in scope, so a function whose argument has no
closed value can still return its argument (`λ i ↦ i` at `index [0] → index
[0]`). Each step of the search spends a unit of fuel, so it is structural
and a proof runs it by reduction; `budget` is the fuel it starts with.
-/

namespace RePPL.Ch.Meaning.Rewrite.Fallback

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type

/-- A value with its safety on every region. -/
abbrev Safe (context : Ctx) (ty : Ty) : Type :=
  { value : Val context ty // ∀ region, Meaning.Safe value region }

/-- The innermost variable of a type in a context. -/
def find? : (context : Ctx) → (ty : Ty) → Option (Var context ty)
  | [], _ => none
  | head :: rest, ty =>
      if same : head = ty then some (same ▸ .head) else (find? rest ty).map .tail

/-- A rational in each domain. -/
def rational : (domain : Domain) → Domain.RatIn domain
  | .all => ⟨0, by decide⟩
  | .nonneg => ⟨0, by decide⟩
  | .positive => ⟨1, by decide⟩
  | .nonzero => ⟨1, by decide⟩
  | .aboveMinusOne => ⟨0, by decide⟩
  | .unitInterval => ⟨0, by decide⟩

/-- A value of a type in a context, by the type's formers: a variable of the
type when one is in scope, else the former's value from its parts'. -/
def value? : (fuel : Nat) → (context : Ctx) → (ty : Ty) → Option (Safe context ty)
  | 0, _, _ => none
  | fuel + 1, context, ty =>
      match find? context ty with
      | some boundVar => some ⟨.var boundVar, fun _ => Meaning.Safe.var boundVar⟩
      | none =>
          match ty with
          | .unit => some ⟨.unit, fun _ => Meaning.Safe.unit⟩
          | .bool => some ⟨.literal .bool false, fun _ => Meaning.Safe.literal _ _⟩
          | .atom => some ⟨.literal .atom "", fun _ => Meaning.Safe.literal _ _⟩
          | .nat => some ⟨.literal .nat 0, fun _ => Meaning.Safe.literal _ _⟩
          | .real domain =>
              some ⟨.literal (.real domain) (rational domain), fun _ => Meaning.Safe.literal _ _⟩
          | .index shape => (Measurable.Canonical.zeroIndex? shape).map fun index =>
              ⟨.literal (.index shape) index, fun _ => Meaning.Safe.literal _ _⟩
          | .product left right =>
              match value? fuel context left, value? fuel context right with
              | some first, some second =>
                  some ⟨.pair first.val second.val, fun _ =>
                    Meaning.Safe.pair (first.property _) (second.property _)⟩
              | _, _ => none
          | .sum left right =>
              match value? fuel context left with
              | some first => some ⟨.inl first.val, fun _ => Meaning.Safe.inl (first.property _)⟩
              | none => (value? fuel context right).map fun second =>
                  ⟨.inr second.val, fun _ => Meaning.Safe.inr (second.property _)⟩
          | .arrow argument result => (value? fuel (argument :: context) result).map fun body =>
              ⟨.lam body.val, fun _ => Meaning.Safe.lamOn (body.property _)⟩
          | .tensor shape element => (value? fuel (.index shape :: context) element).map fun body =>
              ⟨.tabulate body.val, fun _ => Meaning.Safe.tabulateOn (body.property _)⟩
          | .thunk .sfin _ => some ⟨.thunk .fail, fun _ => Meaning.Safe.thunk Meaning.Safe.failOn⟩
          | .thunk .prob result => (value? fuel context result).map fun body =>
              ⟨.thunk (.ret body.val), fun _ => Meaning.Safe.thunk (Meaning.Safe.ret (body.property _))⟩
          | .data children fields sort =>
              (value? fuel context (Ty.layer children fields sort)).map fun layer =>
                ⟨.roll layer.val, fun _ => Meaning.Safe.roll (layer.property _)⟩

mutual
/-- The formers of a type, its declarations' field types counted once. -/
def formers : Ty → Nat
  | .unit | .bool | .atom | .nat | .real _ | .index _ => 1
  | .product left right | .sum left right | .arrow left right => formers left + formers right + 1
  | .tensor _ element | .thunk _ element => formers element + 1
  | .data children fields _ => children.length + fieldsFormers fields + 1

def fieldsFormers {children : Children} : Fields children → Nat
  | .nil => 0
  | .cons head rest => fieldListFormers head + fieldsFormers rest

def fieldListFormers {ctors : List (List Nat)} : FieldList ctors → Nat
  | .nil => 0
  | .cons field rest => formers field + fieldListFormers rest
end

/-- The search's fuel at a type: each declaration's layer at most the type's
formers deep, and at most one layer per sort on the way to a value. -/
def budget (ty : Ty) : Nat :=
  formers ty * (formers ty + 1)

/-- A closed value of a type, when the search finds one. -/
def closedValue? (ty : Ty) : Option (Safe [] ty) :=
  value? (budget ty) [] ty

/-- A fallback of a total promote at a result type in a context, safe everywhere. -/
abbrev Code (context : Ctx) (ty : Ty) : Type :=
  { code : Syntax.Core.Code (.sum .unit .unit :: Normalized ty :: context) .prob ty // ∀ region, Meaning.Safe code region }

/-- The fallback of a total promote at a result type in a context: a value of
the type returned, safe everywhere. -/
def fallback? (context : Ctx) (ty : Ty) : Option (Code context ty) :=
  (value? (budget ty) (.sum .unit .unit :: Normalized ty :: context) ty).map fun found =>
    ⟨.ret found.val, fun _ => Meaning.Safe.ret (found.property _)⟩

end RePPL.Ch.Meaning.Rewrite.Fallback

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
