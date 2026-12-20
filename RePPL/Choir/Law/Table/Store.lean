module

public import RePPL.Choir.Law
public import RePPL.Choir.Law.Table.Relation
public import RePPL.Choir.Law.Table.Value

@[expose] public section

/-! # A partial store at the law's live slots

A draw leaves its level absent. Every entry that is present has the live slot's
type and agrees with its point. A slot's recorded natural is stronger: it must
be present with that value, because the law uses the constant to form indices.
Fresh allocation and the live-slot bound keep those readings unchanged.
-/

set_option autoImplicit false

namespace RePPL.Choir.Law.Table.Store

open RePPL.Ch RePPL.Ch.Syntax.Type

/-- A present entry has the slot's type and agrees with its point. -/
def SlotAgrees (slot : Slot) (store : Dialect.Value.Store)
    (point : (Meaning.Space.Types.space slot.ty).Carrier) : Prop :=
  (∀ entry,
      store slot.level = some entry →
        ∃ value, entry = ⟨slot.ty, value⟩ ∧ Relation.Agrees slot.ty value point) ∧
    (∀ value, slot.natural = some value → store.read slot.level .nat = some value)

/-- Each live slot agrees, including slots whose draw is absent from the store. -/
def StoresAgree :
    (slots : Slots) →
      Dialect.Value.Store →
      (Meaning.Space.Types.environment (context slots)).Carrier →
      Prop
  | [], _, _ => True
  | slot :: rest, store, point => SlotAgrees slot store point.1 ∧ StoresAgree rest store point.2

/-- Every live slot was allocated before the next operation's counter. -/
def SlotsBelow (slots : Slots) (next : Nat) : Prop := ∀ slot ∈ slots, slot.level < next

theorem StoresAgree.empty (store : Dialect.Value.Store) : StoresAgree [] store () := trivial

theorem SlotsBelow.mono {slots : Slots} {next later : Nat} (bounded : SlotsBelow slots next)
    (grows : next ≤ later) : SlotsBelow slots later :=
  fun slot member => Nat.lt_of_lt_of_le (bounded slot member) grows

/-- Agreement depends only on the levels live slots name. -/
theorem StoresAgree.frame :
    (slots : Slots) →
      {store final : Dialect.Value.Store} →
      {point : (Meaning.Space.Types.environment (context slots)).Carrier} →
      StoresAgree slots store point →
      (∀ slot ∈ slots, final slot.level = store slot.level) →
      StoresAgree slots final point
  | [], _, _, _, _, _ => trivial
  | slot :: rest, store, final, point, agrees, same => by
      refine ⟨⟨?_, ?_⟩, StoresAgree.frame rest agrees.2 ?_⟩
      · intro entry found
        exact agrees.1.1 entry ((same slot (List.mem_cons_self ..)) ▸ found)
      · intro value recorded
        change (match final slot.level with
          | none => none
          | some entry => if equal : entry.ty = Ty.nat then some (equal ▸ entry.value) else none) = _
        rw [same slot (List.mem_cons_self ..)]
        exact agrees.1.2 value recorded
      · intro old member
        exact same old (List.mem_cons_of_mem _ member)

/-- Defining the fresh counter preserves every older slot. -/
theorem StoresAgree.set_old {slots : Slots} {store : Dialect.Value.Store} {next : Nat}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : StoresAgree slots store point) (bounded : SlotsBelow slots next)
    (entry : Dialect.Value.Entry) : StoresAgree slots (store.set next entry) point :=
  StoresAgree.frame slots agrees
    fun slot member => by
      simp only [Dialect.Value.Store.set, ite_eq_right (Nat.ne_of_lt (bounded slot member))]

/-- An absent level can represent every semantic draw point. -/
theorem SlotAgrees.absent {slot : Slot} {store : Dialect.Value.Store}
    (absent : store slot.level = none) (unrecorded : slot.natural = none)
    (point : (Meaning.Space.Types.space slot.ty).Carrier) : SlotAgrees slot store point := by
  constructor
  · intro entry found
    rw [absent] at found
    cases found
  · intro value recorded
    rw [unrecorded] at recorded
    cases recorded

/-- Inserting the related answer at a fresh level extends the live environment. -/
theorem StoresAgree.cons_set {slots : Slots} {store : Dialect.Value.Store} {next : Nat} {ty : Ty}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : StoresAgree slots store point) (bounded : SlotsBelow slots next)
    (value : Dialect.Value ty) (answer : (Meaning.Space.Types.space ty).Carrier)
    (related : Relation.Agrees ty value answer) :
    StoresAgree (⟨next, ty, none⟩ :: slots) (store.set next ⟨ty, value⟩) (answer, point) := by
  refine ⟨⟨?_, ?_⟩, agrees.set_old bounded _⟩
  · intro entry found
    simp only [Dialect.Value.Store.set, ↓reduceIte, Option.some.injEq] at found
    exact ⟨value, found.symm, related⟩
  · intro value recorded
    cases recorded

/-- The new slot and all previous live slots are below the advanced counter. -/
theorem SlotsBelow.cons {slots : Slots} {next later : Nat} (bounded : SlotsBelow slots next)
    (grows : next < later) (ty : Ty) (natural : Option Nat) :
    SlotsBelow (⟨next, ty, natural⟩ :: slots) later := by
  intro slot member
  rcases List.mem_cons.mp member with rfl | old
  · exact grows
  · exact Nat.lt_trans (bounded slot old) grows

/-- A fresh uniform slot admits every draw point without storing that point. -/
theorem StoresAgree.uniform {slots : Slots} {store : Dialect.Value.Store} {next : Nat}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : StoresAgree slots store point) (fresh : Value.Fresh store next)
    (draw : (Meaning.Space.Types.space (.real .unitInterval)).Carrier) :
    StoresAgree (⟨next, .real .unitInterval, none⟩ :: slots) store (draw, point) :=
  ⟨SlotAgrees.absent (slot := ⟨next, .real .unitInterval, none⟩) (store := store)
      (fresh next (Nat.le_refl _)) rfl draw,
    agrees⟩

/-- A successful typed read at a live slot observes its agreed point. -/
theorem SlotAgrees.read {slot : Slot} {store : Dialect.Value.Store}
    {point : (Meaning.Space.Types.space slot.ty).Carrier} (agrees : SlotAgrees slot store point)
    {value : Dialect.Value slot.ty} (read : store.read slot.level slot.ty = some value) :
    Relation.Agrees slot.ty value point := by
  cases found : store slot.level with
  | none => simp only [Dialect.Value.Store.read, found] at read; cases read
  | some entry =>
      obtain ⟨stored, rfl, related⟩ := agrees.1 entry found
      have equal : stored = value := by simpa [Dialect.Value.Store.read, found] using read
      exact equal ▸ related

/-- A natural recorded by the law is the actual stored natural. -/
theorem StoresAgree.natural :
    (slots : Slots) →
      {store : Dialect.Value.Store} →
      {point : (Meaning.Space.Types.environment (context slots)).Carrier} →
      {level value : Nat} →
      StoresAgree slots store point →
      natural slots level = some value →
      store.read level .nat = some value
  | [], _, _, _, _, _, recorded => by
      change (none : Option Nat) = some _ at recorded
      cases recorded
  | slot :: rest, store, point, level, value, agrees, recorded => by
      by_cases same : slot.level = level
      · have atHead : slot.natural = some value := by
          simpa [Law.natural, List.find?, same, beq_iff_eq.mpr same] using recorded
        simpa only [same] using agrees.1.2 value atHead
      · apply StoresAgree.natural rest agrees.2
        simpa [Law.natural, List.find?, beq_eq_false_iff_ne.mpr same] using recorded

end RePPL.Choir.Law.Table.Store
