import RePPL.Choir.BoundedList.Open
import RePPL.Choir.Writer

/-! Writing a module's list capacity only once the checker accepts it.

`writeLists` declares a capacity in the container and checks nothing about the
module's lists. `admitLists` writes the same bytes, and only for a module
`Analysis.module` accepts at that capacity and declared bound. Bytes from it
therefore carry the bound: no list in the module's tagged run, and no list in
a row of its measure, is longer than the capacity written.

Nothing here reads the bytes back, and nothing relates a native checker's
verdict to this one.
-/

set_option autoImplicit false

namespace RePPL.Choir.BoundedList

open RePPL.Ch Reach

/-- A value a finished block holds was in the store it started from, or is the
result of a step the block took, or is the marker of a draw. -/
theorem held_occurs {level : Nat} {tagged : Tagged} : (ops : List Op) →
    ∀ {store finished : TaggedStore} {next : Nat}, CompleteBlock store next ops finished →
      finished level = some tagged →
      store level = some tagged ∨ OccursBlock store next ops tagged ∨
        tagged = (⟨.unit, ()⟩, .draw)
  | [], _, _, _, done, held => by
      cases done
      exact .inl held
  | _ :: rest, _, _, next, done, held => by
      cases done with
      | cons first others =>
          rcases held_occurs rest others held with inside | later | marker
          · by_cases same : level = next
            · subst same
              simp only [TaggedStore.set, ↓reduceIte, Option.some.injEq] at inside
              subst inside
              exact .inr (.inl (.here (.result first)))
            · simp only [TaggedStore.set, same, ↓reduceIte] at inside
              exact .inl inside
          · exact .inr (.inl (.later first later))
          · exact .inr (.inr marker)
      | draw others =>
          rcases held_occurs rest others held with inside | later | marker
          · by_cases same : level = next
            · subst same
              simp only [TaggedStore.set, ↓reduceIte, Option.some.injEq] at inside
              exact .inr (.inr inside.symm)
            · simp only [TaggedStore.set, same, ↓reduceIte] at inside
              exact .inl inside
          · exact .inr (.inl (.draw later))
          · exact .inr (.inr marker)

/-- Every value the measure of a closed module the checker accepts carries is
within the capacity. A row of weight zero is still a row, and is bounded too. -/
@[trust_claim] theorem rows_within {fuel capacity : Nat} {declared : Option Nat}
    {source : Module} {summary : Analysis.Summary} {result : Ty}
    {table : Finite.Table (Value result)} {answer : Value result}
    (checked : Analysis.module fuel capacity declared source = some summary)
    (bound : source.entry.argument = none) (ran : runModule result source = some table)
    (row : Supported table answer) : Within capacity result answer := by
  obtain ⟨finished, origin, done, yielded, -⟩ := module_rows checked bound ran row
  obtain ⟨depth, environment, final, onBody, related, -⟩ := closed_entered checked bound
  rcases held_occurs _ done yielded with initial | occurs | marker
  · cases initial
  · exact (operations_preserve onBody related).2 _ occurs
  · obtain ⟨entry, -⟩ := Prod.mk.inj marker
    cases entry
    trivial

/-- The fuel the list checker runs on when a caller names none: three for
each level of the module, and the capacity. A level pays for the block, the
operation and the region that reach it. A fold or an iterate spends one more
for each element of its bound, and a bound past the capacity is refused, so one
over a list of the capacity's length is paid by the capacity term. It is a
stated default and no bound. A module with nested folds or iterates, or with
closures applied through closures, may need more, and is then refused where a
larger fuel accepts it. -/
def listFuel (capacity : Nat) (source : Module) : Nat :=
  3 * source.entry.levels + capacity

/-- Write a module with its list capacity, once the checker accepts it at that
capacity and declared input bound. -/
def admitLists (fuel capacity : Nat) (inputBound : Option Nat) (source : Module) :
    Option (List UInt8) :=
  if (Analysis.module fuel capacity inputBound source).isSome then
    writeLists source capacity inputBound
  else none

/-- `admitLists` gives bytes exactly when the checker accepts the module and
`writeLists` gives those bytes. The checker's verdict alone gives none: the
writer still refuses a literal or a capacity the container cannot hold. -/
@[trust_claim] theorem admitted_checked {fuel capacity : Nat} {inputBound : Option Nat}
    {source : Module} {bytes : List UInt8} :
    admitLists fuel capacity inputBound source = some bytes ↔
      (∃ summary, Analysis.module fuel capacity inputBound source = some summary) ∧
        writeLists source capacity inputBound = some bytes := by
  unfold admitLists
  constructor
  · intro written
    split at written
    · rename_i accepted
      exact ⟨Option.isSome_iff_exists.mp accepted, written⟩
    · cases written
  · rintro ⟨⟨summary, checked⟩, written⟩
    simp only [checked, Option.isSome_some, ↓reduceIte, written]

/-- A module `admitLists` wrote holds no list past the written capacity
anywhere in its tagged run, at an argument within the declared bound. -/
@[trust_claim] theorem admitted_bounded {fuel capacity : Nat} {inputBound : Option Nat}
    {source : Module} {bytes : List UInt8} {argument : Entry} {tagged : Tagged}
    (written : admitLists fuel capacity inputBound source = some bytes)
    (initial : ∀ ty bound, argumentType source = some ty → inputBound = some bound →
      argument.ty = ty ∧ Within bound argument.ty argument.value)
    (occurs : EntryOccurs source argument tagged) :
    Within capacity tagged.1.ty tagged.1.value := by
  obtain ⟨⟨summary, checked⟩, -⟩ := admitted_checked.mp written
  exact module_reached_bound checked initial occurs

/-- A closed module `admitLists` wrote carries no list past the written
capacity in any row of its measure. -/
@[trust_claim] theorem admitted_rows {fuel capacity : Nat} {inputBound : Option Nat}
    {source : Module} {bytes : List UInt8} {result : Ty}
    {table : Finite.Table (Value result)} {answer : Value result}
    (written : admitLists fuel capacity inputBound source = some bytes)
    (bound : source.entry.argument = none) (ran : runModule result source = some table)
    (row : Supported table answer) : Within capacity result answer := by
  obtain ⟨⟨summary, checked⟩, -⟩ := admitted_checked.mp written
  exact rows_within checked bound ran row

end RePPL.Choir.BoundedList
