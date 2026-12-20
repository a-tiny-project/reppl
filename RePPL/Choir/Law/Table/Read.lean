module

public import RePPL.Choir.Law.Table.Store

@[expose] public section

/-! # Observations through live slots

The law locates a variable through its newest slot. When the reference also
reads that level successfully, store agreement relates the result to that
variable's point. An absent draw need not supply a value.
-/

set_option autoImplicit false

namespace RePPL.Choir.Law.Table.Read

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type Probability.QuasiBorel

/-- A successful entry has the declared type and agrees with the law's point. -/
def EntryAgrees (ty : Ty) (entry : Dialect.Value.Entry)
    (point : (Meaning.Space.Types.space ty).Carrier) : Prop :=
  ∃ value, entry = ⟨ty, value⟩ ∧ Relation.Agrees ty value point

/-- A successful read agrees with the variable the newest slot names. -/
theorem _root_.RePPL.Choir.Law.Table.Store.StoresAgree.entry :
    (slots : Slots) →
      {store : Dialect.Value.Store} →
      {point : (Meaning.Space.Types.environment (context slots)).Carrier} →
      {level : Nat} →
      {ty : Ty} →
      {bound : Var (context slots) ty} →
      Store.StoresAgree slots store point →
      entry slots level = some ⟨ty, bound⟩ →
      {value : Dialect.Value ty} →
      store.read level ty = some value →
      Relation.Agrees ty value (Meaning.Space.Types.lookup bound point)
  | [], _, _, _, _, _, _, found, _, _ => by cases found
  | slot :: rest, store, point, level, ty, bound, agrees, found, value, read => by
      by_cases same : level = slot.level
      · subst level
        simp only [Law.entry, ↓reduceIte, Option.some.injEq] at found
        cases found
        exact agrees.1.read read
      · rw [Law.entry, ite_eq_right same] at found
        obtain ⟨⟨storedTy, storedVar⟩, existed, equal⟩ := Option.map_eq_some_iff.mp found
        cases equal
        exact Store.StoresAgree.entry rest agrees.2 existed read

/-- Type checking a live variable preserves the agreement of a successful read. -/
theorem _root_.RePPL.Choir.Law.Table.Store.StoresAgree.lookup {slots : Slots}
    {store : Dialect.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree slots store point) {level : Nat} {ty : Ty}
    {bound : Var (context slots) ty} (found : find slots level ty = some bound)
    {value : Dialect.Value ty} (read : store.read level ty = some value) :
    Relation.Agrees ty value (Meaning.Space.Types.lookup bound point) := by
  unfold find at found
  obtain ⟨⟨storedTy, storedVar⟩, existed, typed⟩ := Option.bind_eq_some_iff.mp found
  split at typed
  · rename_i same
    cases same
    cases typed
    exact Store.StoresAgree.entry slots agrees existed read
  · cases typed

/-- The law's read morphism observes the same point as a successful store read. -/
theorem _root_.RePPL.Choir.Law.Table.Store.StoresAgree.read {slots : Slots}
    {store : Dialect.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree slots store point) {level : Nat} {ty : Ty}
    {observer : Probability.QuasiBorel.Hom (Meaning.Space.Types.environment (context slots))
      (Meaning.Space.Types.space ty)}
    (found : Law.read slots level ty = some observer) {value : Dialect.Value ty}
    (read : store.read level ty = some value) : Relation.Agrees ty value (observer point) := by
  cases located : find slots level ty with
  | none =>
      simp only [Law.read, located, Option.map_none] at found
      cases found
  | some bound =>
      have equal : Meaning.Space.Types.lookup bound = observer := by
        simpa only [Law.read, located, Option.map_some, Option.some.injEq] using found
      rw [← equal]
      exact agrees.lookup located read

/-- Raw presence at the live variable proves its stored type as well as its
point. This is needed before dispatching a stored function by its type. -/
theorem _root_.RePPL.Choir.Law.Table.Store.StoresAgree.entry_raw :
    (slots : Slots) →
      {store : Dialect.Value.Store} →
      {point : (Meaning.Space.Types.environment (context slots)).Carrier} →
      {level : Nat} →
      {ty : Ty} →
      {bound : Var (context slots) ty} →
      Store.StoresAgree slots store point →
      Law.entry slots level = some ⟨ty, bound⟩ →
      {entry : Dialect.Value.Entry} →
      store level = some entry →
      EntryAgrees ty entry (Meaning.Space.Types.lookup bound point)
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
        exact Store.StoresAgree.entry_raw rest agrees.2 existed present

/-- A successful law lookup and an actually present entry agree at that type. -/
theorem _root_.RePPL.Choir.Law.Table.Store.StoresAgree.readEntry {slots : Slots}
    {store : Dialect.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree slots store point) {level : Nat} {ty : Ty}
    {observer : Hom (Meaning.Space.Types.environment (context slots))
      (Meaning.Space.Types.space ty)}
    (found : Law.read slots level ty = some observer) {entry : Dialect.Value.Entry}
    (present : store level = some entry) : EntryAgrees ty entry (observer point) := by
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
        exact Store.StoresAgree.entry_raw slots agrees existed present
      · cases typed

end RePPL.Choir.Law.Table.Read
