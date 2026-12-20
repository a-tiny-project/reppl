module

public import RePPL.Ch.Syntax.Type

@[expose] public section

set_option autoImplicit false

/-!
# Effects at arrows and thunks

Store passing realizes one memo table as a store that code threads. A value
whose evaluation reads the table, by applying it or a closure over it, then
needs the store, and so does code that forces a thunk whose code reads.
`Effect` says whether applying an arrow, or forcing a thunk, reads that table.

`Latent carrier ty` places a `carrier` at each arrow and thunk of `ty`,
following its shape. A refined type is a type with a latent, and erasing the
refinement forgets the latent. A declaration's fields carry no effects, so a
declaration's trees, lists among them, hold no reading arrow. Another carrier
gives the same positions, such as the effect variables of an inference.

Subtyping lets a pure arrow or thunk stand where a reading one is expected.
It is covariant in results and contravariant in arguments. A tensor's
elements must agree, since a coercion inside a tensor would map over it.
`flow` and `bound` state subtyping and its bounds once, for any `Discipline`:
checking effects, or generating constraints over effect variables. `le`,
`join` and `meet` are the checked readings.

`passing store latent` is the type a value has once store passing threads
`store` through its reads. A reading arrow takes the store with its argument
and returns it with its result, from probability code, since a read may draw.
A reading thunk becomes a function of the store at its own grade, since
probability is the least grade. A stable latent reads nowhere, and its type is
unchanged.
-/

namespace RePPL.Ch.Syntax.Type

/-- Whether applying an arrow, or forcing a thunk, reads the table that store
passing realizes. -/
inductive Effect where
  | pure
  | reads
  deriving DecidableEq, Repr, Inhabited

namespace Effect

/-- The join of the two effects, ordered `pure ≤ reads`. -/
def join : Effect → Effect → Effect
  | .pure, effect => effect
  | .reads, _ => .reads

/-- The meet of the two effects. -/
def meet : Effect → Effect → Effect
  | .pure, _ => .pure
  | .reads, effect => effect

end Effect

/-- What a type-and-effect discipline needs of the effects it tracks: the effect
of what reads nothing, joins and meets, and a demand that one effect lie below
another, at a named site. Checking effects is one discipline, and generating
constraints over effect variables is another, so each rule is written once. -/
structure Discipline (carrier : Type) (m : Type → Type) where
  bottom : carrier
  join : carrier → carrier → m carrier
  meet : carrier → carrier → m carrier
  below : String → carrier → carrier → m Unit

/-- Effects checked: a read where a pure value is expected is refused, naming
its site. -/
def Effect.discipline : Discipline Effect (Except String) where
  bottom := .pure
  join left right := .ok (left.join right)
  meet left right := .ok (left.meet right)
  below site lower upper :=
    if lower.join upper = upper then .ok ()
    else .error s!"a read reaches {site}, which must be pure"

/-- A `carrier` at each arrow and thunk of a type, following its shape. An
arrow's comes before its argument's and its result's, and a thunk's before its
result's. A declaration's fields carry none. It is reducible, so a latent written
as a tuple has its type's instances. -/
@[reducible] def Latent (carrier : Type) : Ty → Type
  | .product left right | .sum left right => Latent carrier left × Latent carrier right
  | .arrow argument result => carrier × Latent carrier argument × Latent carrier result
  | .tensor _ element => Latent carrier element
  | .thunk _ result => carrier × Latent carrier result
  | .unit | .bool | .atom | .nat | .real _ | .index _ | .data .. => Unit
termination_by structural ty => ty

namespace Latent

variable {carrier : Type}

/-- Equality of latents is decidable where equality of their carrier is. -/
def decEq [DecidableEq carrier] : (ty : Ty) → DecidableEq (Latent carrier ty)
  | .product left right, x, y | .sum left right, x, y =>
      @instDecidableEqProd _ _ (decEq left) (decEq right) x y
  | .arrow argument result, x, y =>
      @instDecidableEqProd _ _ _ (@instDecidableEqProd _ _ (decEq argument) (decEq result)) x y
  | .tensor _ element, x, y => decEq element x y
  | .thunk _ result, x, y => @instDecidableEqProd _ _ _ (decEq result) x y
  | .unit, _, _ | .bool, _, _ | .atom, _, _ | .nat, _, _ | .real _, _, _ | .index _, _, _
  | .data .., _, _ => isTrue rfl

instance [DecidableEq carrier] {ty : Ty} : DecidableEq (Latent carrier ty) := decEq ty

/-- The latent with `value` at every position. -/
def fill (value : carrier) : (ty : Ty) → Latent carrier ty
  | .product left right | .sum left right => (fill value left, fill value right)
  | .arrow argument result => (value, fill value argument, fill value result)
  | .tensor _ element => fill value element
  | .thunk _ result => (value, fill value result)
  | .unit | .bool | .atom | .nat | .real _ | .index _ | .data .. => ()
termination_by structural ty => ty

/-- A latent with each position mapped. -/
def map {image : Type} (function : carrier → image) :
    {ty : Ty} → Latent carrier ty → Latent image ty
  | .product _ _, latent | .sum _ _, latent => (map function latent.1, map function latent.2)
  | .arrow _ _, latent => (function latent.1, map function latent.2.1, map function latent.2.2)
  | .tensor _ element, latent => map function (ty := element) latent
  | .thunk _ _, latent => (function latent.1, map function latent.2)
  | .unit, _ | .bool, _ | .atom, _ | .nat, _ | .real _, _ | .index _, _ | .data .., _ => ()
termination_by structural ty _ => ty

variable {m : Type → Type} [Monad m]

/-- A latent with a position drawn at each, in its order. -/
def draw (position : m carrier) : (ty : Ty) → m (Latent carrier ty)
  | .product left right | .sum left right => do
      return (← draw position left, ← draw position right)
  | .arrow argument result => do
      return (← position, ← draw position argument, ← draw position result)
  | .tensor _ element => draw position element
  | .thunk _ result => do return (← position, ← draw position result)
  | .unit | .bool | .atom | .nat | .real _ | .index _ | .data .. => pure ()
termination_by structural ty => ty

/-- That a value at `lower` can stand where `upper` is expected: covariant in
results, contravariant in arguments, and invariant in a tensor's elements. -/
def flow (discipline : Discipline carrier m) (site : String) :
    {ty : Ty} → Latent carrier ty → Latent carrier ty → m Unit
  | .product _ _, lower, upper | .sum _ _, lower, upper => do
      flow discipline site lower.1 upper.1
      flow discipline site lower.2 upper.2
  | .arrow _ _, lower, upper => do
      discipline.below site lower.1 upper.1
      flow discipline site upper.2.1 lower.2.1
      flow discipline site lower.2.2 upper.2.2
  | .tensor _ element, lower, upper => do
      flow discipline site (ty := element) lower upper
      flow discipline site (ty := element) upper lower
  | .thunk _ _, lower, upper => do
      discipline.below site lower.1 upper.1
      flow discipline site lower.2 upper.2
  | .unit, _, _ | .bool, _, _ | .atom, _, _ | .nat, _, _ | .real _, _, _ | .index _, _, _
  | .data .., _, _ => pure ()
termination_by structural ty _ _ => ty

/-- The least upper bound of two latents where `upper` holds, and their greatest
lower bound where it does not. An argument takes the opposite bound, since
subtyping is contravariant there, and a tensor's elements must agree. -/
def bound (discipline : Discipline carrier m) (site : String) : (upper : Bool) → {ty : Ty} →
    Latent carrier ty → Latent carrier ty → m (Latent carrier ty)
  | upper, .product _ _, left, right | upper, .sum _ _, left, right => do
      return (← bound discipline site upper left.1 right.1,
        ← bound discipline site upper left.2 right.2)
  | upper, .arrow _ _, left, right => do
      return (← (if upper then discipline.join else discipline.meet) left.1 right.1,
        ← bound discipline site (!upper) left.2.1 right.2.1,
        ← bound discipline site upper left.2.2 right.2.2)
  | _, .tensor _ element, left, right => do
      flow discipline site (ty := element) left right
      flow discipline site (ty := element) right left
      return left
  | upper, .thunk _ _, left, right => do
      return (← (if upper then discipline.join else discipline.meet) left.1 right.1,
        ← bound discipline site upper left.2 right.2)
  | _, .unit, left, _ | _, .bool, left, _ | _, .atom, left, _ | _, .nat, left, _
  | _, .real _, left, _ | _, .index _, left, _ | _, .data .., left, _ => pure left
termination_by structural _ ty _ _ => ty

/-- That a value at the latent can stand where a stable one is expected, as at a
declaration's fields: no read reaches a result, though an argument may read. -/
def requirePure (discipline : Discipline carrier m) (site : String) {ty : Ty}
    (latent : Latent carrier ty) : m Unit :=
  flow discipline site latent (fill discipline.bottom ty)

/-- The effects of the arrows a latent holds at the top of its products, as a
fold's algebra holds one arrow per sort. -/
def heads : {ty : Ty} → Latent carrier ty → List carrier
  | .product _ _, latent => heads latent.1 ++ heads latent.2
  | .arrow _ _, latent => [latent.1]
  | _, _ => []
termination_by structural ty _ => ty

/-- The latent with `value` everywhere, except that each arrow at the top of its
products keeps the effect `latent` gives it. -/
def heading (value : carrier) : {ty : Ty} → Latent carrier ty → Latent carrier ty
  | .product _ _, latent => (heading value latent.1, heading value latent.2)
  | .arrow argument result, latent => (latent.1, fill value argument, fill value result)
  | ty, _ => fill value ty
termination_by structural ty _ => ty

/-- The least upper bound of two latents, if it exists. -/
def join {ty : Ty} (left right : Latent Effect ty) : Option (Latent Effect ty) :=
  (bound Effect.discipline "" true left right).toOption

/-- The greatest lower bound of two latents, if it exists. -/
def meet {ty : Ty} (left right : Latent Effect ty) : Option (Latent Effect ty) :=
  (bound Effect.discipline "" false left right).toOption

/-- Subtyping: a value at `lower` can stand where `upper` is expected. -/
def le {ty : Ty} (lower upper : Latent Effect ty) : Bool :=
  (flow Effect.discipline "" lower upper).toBool

/-- Whether no arrow or thunk of the type reads. -/
def stable : {ty : Ty} → Latent Effect ty → Bool
  | .product _ _, latent | .sum _ _, latent => stable latent.1 && stable latent.2
  | .arrow _ _, latent => latent.1 == .pure && stable latent.2.1 && stable latent.2.2
  | .tensor _ element, latent => stable (ty := element) latent
  | .thunk _ _, latent => latent.1 == .pure && stable latent.2
  | .unit, _ | .bool, _ | .atom, _ | .nat, _ | .real _, _ | .index _, _ | .data .., _ => true
termination_by structural ty _ => ty

/-- The type a value of the latent's type has once store passing threads
`store` through its reads. -/
@[implicit_reducible] def passing (store : Ty) : {ty : Ty} → Latent Effect ty → Ty
  | .product _ _, latent => .product (passing store latent.1) (passing store latent.2)
  | .sum _ _, latent => .sum (passing store latent.1) (passing store latent.2)
  | .arrow _ _, latent =>
      match latent.1 with
      | .pure => .arrow (passing store latent.2.1) (passing store latent.2.2)
      | .reads =>
          .arrow (.product (passing store latent.2.1) store)
            (.thunk .prob (.product (passing store latent.2.2) store))
  | .tensor shape element, latent => .tensor shape (passing store (ty := element) latent)
  | .thunk grade _, latent =>
      match latent.1 with
      | .pure => .thunk grade (passing store latent.2)
      | .reads => .arrow store (.thunk grade (.product (passing store latent.2) store))
  | .unit, _ => .unit
  | .bool, _ => .bool
  | .atom, _ => .atom
  | .nat, _ => .nat
  | .real domain, _ => .real domain
  | .index shape, _ => .index shape
  | .data children fields sort, _ => .data children fields sort
termination_by structural ty _ => ty

/-- A stable latent's type is unchanged by store passing. -/
theorem passing_of_stable (store : Ty) : {ty : Ty} → (latent : Latent Effect ty) →
    latent.stable = true → passing store latent = ty
  | .product _ _, latent, holds => by
      simp only [stable, Bool.and_eq_true] at holds
      simp only [passing, passing_of_stable store latent.1 holds.1,
        passing_of_stable store latent.2 holds.2]
  | .sum _ _, latent, holds => by
      simp only [stable, Bool.and_eq_true] at holds
      simp only [passing, passing_of_stable store latent.1 holds.1,
        passing_of_stable store latent.2 holds.2]
  | .arrow _ _, latent, holds => by
      obtain ⟨effect, argument, result⟩ := latent
      cases effect
      · simp [stable] at holds
        simp only [passing, passing_of_stable store argument holds.1,
          passing_of_stable store result holds.2]
      · simp [stable] at holds
  | .tensor _ element, latent, holds => by
      simp only [stable] at holds
      simp only [passing, passing_of_stable store (ty := element) latent holds]
  | .thunk _ _, latent, holds => by
      obtain ⟨effect, result⟩ := latent
      cases effect
      · simp [stable] at holds
        simp only [passing, passing_of_stable store result holds]
      · simp [stable] at holds
  | .unit, _, _ | .bool, _, _ | .atom, _, _ | .nat, _, _ | .real _, _, _ | .index _, _, _
  | .data .., _, _ => rfl
termination_by structural ty _ _ => ty

theorem stable_fill_pure : (ty : Ty) → (fill Effect.pure ty).stable = true
  | .product left right | .sum left right => by
      change (stable (fill .pure left) && stable (fill .pure right)) = true
      rw [stable_fill_pure left, stable_fill_pure right]
      rfl
  | .arrow argument result => by
      change (true && stable (fill .pure argument) && stable (fill .pure result)) = true
      rw [stable_fill_pure argument, stable_fill_pure result]
      rfl
  | .tensor _ element => stable_fill_pure element
  | .thunk _ result => by
      change (true && stable (fill .pure result)) = true
      rw [stable_fill_pure result]
      rfl
  | .unit | .bool | .atom | .nat | .real _ | .index _ | .data .. => rfl
termination_by structural ty => ty

theorem passing_fill_pure (store : Ty) (ty : Ty) : passing store (fill .pure ty) = ty :=
  passing_of_stable store _ (stable_fill_pure ty)

end Latent

end RePPL.Ch.Syntax.Type
