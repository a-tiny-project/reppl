module

public import RePPL.Choir.Law.Symbolic.Convert
public import RePPL.Choir.Law.Table.Store

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law.Symbolic.Store

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type Choir.Law Probability.QuasiBorel

noncomputable def EntryAgrees (sample : Probability.Measure.Real.Carrier) (ty : Ty)
    (entry : Semantics.Symbolic.Value.Entry) (point : (Meaning.Space.Types.space ty).Carrier) :
    Prop :=
  ∃ value, entry = ⟨ty, value⟩ ∧ Agrees sample ty value point

noncomputable def SlotAgrees (sample : Probability.Measure.Real.Carrier) (slot : Choir.Law.Slot)
    (store : Semantics.Symbolic.Value.Store) (point : (Meaning.Space.Types.space slot.ty).Carrier) :
    Prop :=
  (∀ entry,
      store slot.level = some entry →
        ∃ value, entry = ⟨slot.ty, value⟩ ∧ Agrees sample slot.ty value point) ∧
    (∀ value, slot.natural = some value → store.read slot.level .nat = some value)

noncomputable def StoresAgree (sample : Probability.Measure.Real.Carrier) :
    (slots : Choir.Law.Slots) →
      Semantics.Symbolic.Value.Store →
      (Meaning.Space.Types.environment (Choir.Law.context slots)).Carrier →
      Prop
  | [], _, _ => True
  | slot :: rest, store, point =>
      SlotAgrees sample slot store point.1 ∧ StoresAgree sample rest store point.2

noncomputable def StoresAgreeAll (slots : Choir.Law.Slots) (store : Semantics.Symbolic.Value.Store)
    (point : (Meaning.Space.Types.environment (Choir.Law.context slots)).Carrier) : Prop :=
  ∀ sample, StoresAgree sample slots store point

def Fresh (store : Semantics.Symbolic.Value.Store) (next : Nat) : Prop :=
  ∀ level, next ≤ level → store level = none

theorem Fresh.empty : Fresh Semantics.Symbolic.Value.Store.empty 0 := fun _ _ => rfl

theorem Fresh.mono {store : Semantics.Symbolic.Value.Store} {next later : Nat}
    (fresh : Fresh store next) (grows : next ≤ later) : Fresh store later :=
  fun level high => fresh level (Nat.le_trans grows high)

theorem Fresh.set {store : Semantics.Symbolic.Value.Store} {next later : Nat}
    (fresh : Fresh store next) (entry : Semantics.Symbolic.Value.Entry) (grows : next < later) :
    Fresh (store.set next entry) later := by
  intro level high
  simp only [Semantics.Symbolic.Value.Store.set, ite_eq_right (show level ≠ next by omega)]
  exact fresh level (by omega)

theorem StoresAgree.empty (sample : Probability.Measure.Real.Carrier)
    (store : Semantics.Symbolic.Value.Store) : StoresAgree sample [] store () :=
  trivial

theorem StoresAgree.frame (sample : Probability.Measure.Real.Carrier) :
    (slots : Choir.Law.Slots) →
      {store final : Semantics.Symbolic.Value.Store} →
      {point : (Meaning.Space.Types.environment (Choir.Law.context slots)).Carrier} →
      StoresAgree sample slots store point →
      (∀ slot ∈ slots, final slot.level = store slot.level) →
      StoresAgree sample slots final point
  | [], _, _, _, _, _ => trivial
  | slot :: rest, store, final, point, agrees, same => by
      refine ⟨⟨?_, ?_⟩, StoresAgree.frame sample rest agrees.2 ?_⟩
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

theorem StoresAgree.set_old {sample : Probability.Measure.Real.Carrier} {slots : Choir.Law.Slots}
    {store : Semantics.Symbolic.Value.Store} {next : Nat}
    {point : (Meaning.Space.Types.environment (Choir.Law.context slots)).Carrier}
    (agrees : StoresAgree sample slots store point) (bounded : Table.Store.SlotsBelow slots next)
    (entry : Semantics.Symbolic.Value.Entry) :
    StoresAgree sample slots (store.set next entry) point :=
  StoresAgree.frame sample slots agrees
    fun slot member => by
      simp only [Semantics.Symbolic.Value.Store.set,
        ite_eq_right (Nat.ne_of_lt (bounded slot member))]

theorem StoresAgree.cons_set {sample : Probability.Measure.Real.Carrier} {slots : Choir.Law.Slots}
    {store : Semantics.Symbolic.Value.Store} {next : Nat} {ty : Ty}
    {point : (Meaning.Space.Types.environment (Choir.Law.context slots)).Carrier}
    (agrees : StoresAgree sample slots store point) (bounded : Table.Store.SlotsBelow slots next)
    (value : Semantics.Symbolic.Value ty) (answer : (Meaning.Space.Types.space ty).Carrier)
    (related : Agrees sample ty value answer) :
    StoresAgree sample (⟨next, ty, none⟩ :: slots) (store.set next ⟨ty, value⟩)
      (answer, point) := by
  refine ⟨⟨?_, ?_⟩, agrees.set_old bounded _⟩
  · intro entry found
    simp only [Semantics.Symbolic.Value.Store.set, ↓reduceIte, Option.some.injEq] at found
    exact ⟨value, found.symm, related⟩
  · intro value recorded
    cases recorded

theorem SlotAgrees.read {sample : Probability.Measure.Real.Carrier} {slot : Choir.Law.Slot}
    {store : Semantics.Symbolic.Value.Store} {point : (Meaning.Space.Types.space slot.ty).Carrier}
    (agrees : SlotAgrees sample slot store point) {value : Semantics.Symbolic.Value slot.ty}
    (read : store.read slot.level slot.ty = some value) : Agrees sample slot.ty value point := by
  cases found : store slot.level with
  | none => simp only [Semantics.Symbolic.Value.Store.read, found] at read; cases read
  | some entry =>
      obtain ⟨stored, rfl, related⟩ := agrees.1 entry found
      have equal : stored = value := by
        simpa [Semantics.Symbolic.Value.Store.read, found] using read
      exact equal ▸ related

theorem _root_.RePPL.Choir.Semantics.Symbolic.Value.Store.read_reify
    {store : Semantics.Symbolic.Value.Store} {level : Nat} {ty : Ty}
    {value : Semantics.Symbolic.Value ty} (read : store.read level ty = some value)
    {concrete : Dialect.Value ty}
    (converted : Semantics.Symbolic.Convert.reify ty value = some concrete) :
    store.reify.read level ty = some concrete := by
  cases found : store level with
  | none => simp only [Semantics.Symbolic.Value.Store.read, found] at read; cases read
  | some entry =>
      rcases entry with ⟨storedTy, storedValue⟩
      simp only [Semantics.Symbolic.Value.Store.read, found] at read
      split at read
      · rename_i same
        cases same
        cases Option.some.inj read
        change (match (store level).bind Semantics.Symbolic.Value.Entry.reify with
          | none => none
          | some entry => if same : entry.ty = ty then some (same ▸ entry.value) else none) = _
        rw [found]
        simp only [Option.bind_some, Semantics.Symbolic.Value.Entry.reify, converted,
          Option.map_some, ↓reduceDIte]
      · cases read

theorem SlotAgrees.reify {sample : Probability.Measure.Real.Carrier} {slot : Choir.Law.Slot}
    {store : Semantics.Symbolic.Value.Store} {point : (Meaning.Space.Types.space slot.ty).Carrier}
    (agrees : SlotAgrees sample slot store point) :
    Table.Store.SlotAgrees slot store.reify point := by
  constructor
  · intro entry found
    obtain ⟨symbolicEntry, entryFound, reified⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨symbolicValue, rfl, related⟩ := agrees.1 symbolicEntry entryFound
    obtain ⟨concrete, concreteFound, same⟩ := Option.map_eq_some_iff.mp reified
    cases same
    exact ⟨concrete, rfl, Convert.reify_agrees related concreteFound⟩
  · intro value recorded
    exact Semantics.Symbolic.Value.Store.read_reify (agrees.2 value recorded) rfl

theorem StoresAgree.reify (sample : Probability.Measure.Real.Carrier) :
    (slots : Choir.Law.Slots) →
      {store : Semantics.Symbolic.Value.Store} →
      {point : (Meaning.Space.Types.environment (Choir.Law.context slots)).Carrier} →
      StoresAgree sample slots store point →
      Table.Store.StoresAgree slots store.reify point
  | [], _, _, _ => trivial
  | _slot :: rest, _store, _point, agrees =>
      ⟨agrees.1.reify, StoresAgree.reify sample rest agrees.2⟩

theorem StoresAgree.entry (sample : Probability.Measure.Real.Carrier) :
    (slots : Slots) →
      {store : Semantics.Symbolic.Value.Store} →
      {point : (Meaning.Space.Types.environment (context slots)).Carrier} →
      {level : Nat} →
      {ty : Ty} →
      {bound : Var (context slots) ty} →
      StoresAgree sample slots store point →
      entry slots level = some ⟨ty, bound⟩ →
      {value : Semantics.Symbolic.Value ty} →
      store.read level ty = some value →
      Agrees sample ty value (Meaning.Space.Types.lookup bound point)
  | [], _, _, _, _, _, _, found, _, _ => by cases found
  | slot :: rest, store, point, level, ty, bound, agrees, found, value, observed => by
      by_cases same : level = slot.level
      · subst level
        simp only [Law.entry, ↓reduceIte, Option.some.injEq] at found
        cases found
        exact agrees.1.read observed
      · rw [Law.entry, ite_eq_right same] at found
        obtain ⟨⟨storedTy, storedVar⟩, existed, equal⟩ := Option.map_eq_some_iff.mp found
        cases equal
        exact StoresAgree.entry sample rest agrees.2 existed observed

theorem StoresAgree.lookup {sample : Probability.Measure.Real.Carrier} {slots : Slots}
    {store : Semantics.Symbolic.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : StoresAgree sample slots store point) {level : Nat} {ty : Ty}
    {bound : Var (context slots) ty} (found : find slots level ty = some bound)
    {value : Semantics.Symbolic.Value ty} (read : store.read level ty = some value) :
    Agrees sample ty value (Meaning.Space.Types.lookup bound point) := by
  unfold find at found
  obtain ⟨⟨storedTy, storedVar⟩, existed, typed⟩ := Option.bind_eq_some_iff.mp found
  split at typed
  · rename_i same
    cases same
    cases typed
    exact StoresAgree.entry sample slots agrees existed read
  · cases typed

theorem StoresAgree.read {sample : Probability.Measure.Real.Carrier} {slots : Slots}
    {store : Semantics.Symbolic.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : StoresAgree sample slots store point) {level : Nat} {ty : Ty}
    {observer : Probability.QuasiBorel.Hom (Meaning.Space.Types.environment (context slots))
      (Meaning.Space.Types.space ty)}
    (found : Law.read slots level ty = some observer) {value : Semantics.Symbolic.Value ty}
    (read : store.read level ty = some value) : Agrees sample ty value (observer point) := by
  cases located : find slots level ty with
  | none =>
      simp only [Law.read, located, Option.map_none] at found
      cases found
  | some bound =>
      have equal : Meaning.Space.Types.lookup bound = observer := by
        simpa only [Law.read, located, Option.map_some, Option.some.injEq] using found
      rw [← equal]
      exact agrees.lookup located read

theorem StoresAgree.entry_raw (sample : Probability.Measure.Real.Carrier) :
    (slots : Slots) →
      {store : Semantics.Symbolic.Value.Store} →
      {point : (Meaning.Space.Types.environment (context slots)).Carrier} →
      {level : Nat} →
      {ty : Ty} →
      {bound : Var (context slots) ty} →
      StoresAgree sample slots store point →
      Law.entry slots level = some ⟨ty, bound⟩ →
      {entry : Semantics.Symbolic.Value.Entry} →
      store level = some entry →
      EntryAgrees sample ty entry (Meaning.Space.Types.lookup bound point)
  | [], _, _, _, _, _, _, found, _, _ => by cases found
  | slot :: rest, store, point, level, ty, bound, agrees, found, entry, present => by
      by_cases same : level = slot.level
      · subst level
        simp only [Law.entry, ↓reduceIte, Option.some.injEq] at found
        cases found
        exact agrees.1.1 entry present
      · rw [Law.entry, ite_eq_right same] at found
        obtain ⟨⟨storedTy, storedVar⟩, existed, equal⟩ := Option.map_eq_some_iff.mp found
        cases equal
        exact StoresAgree.entry_raw sample rest agrees.2 existed present

theorem StoresAgree.readEntry {sample : Probability.Measure.Real.Carrier} {slots : Slots}
    {store : Semantics.Symbolic.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : StoresAgree sample slots store point) {level : Nat} {ty : Ty}
    {observer : Hom (Meaning.Space.Types.environment (context slots))
      (Meaning.Space.Types.space ty)}
    (found : Law.read slots level ty = some observer) {entry : Semantics.Symbolic.Value.Entry}
    (present : store level = some entry) : EntryAgrees sample ty entry (observer point) := by
  cases located : find slots level ty with
  | none =>
      simp only [Law.read, located, Option.map_none] at found
      cases found
  | some bound =>
      have equal : Meaning.Space.Types.lookup bound = observer := by
        simpa only [Law.read, located, Option.map_some, Option.some.injEq] using found
      rw [← equal]
      unfold find at located
      obtain ⟨⟨storedTy, storedVar⟩, existed, typed⟩ := Option.bind_eq_some_iff.mp located
      split at typed
      · rename_i same
        cases same
        cases typed
        exact StoresAgree.entry_raw sample slots agrees existed present
      · cases typed

end RePPL.Choir.Law.Symbolic.Store
