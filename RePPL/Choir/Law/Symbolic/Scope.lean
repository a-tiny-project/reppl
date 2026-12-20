module
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Choir.Semantics.Symbolic.Run
public import RePPL.Choir.Law.Symbolic.Stable

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Symbolic

open RePPL.Ch RePPL.Ch.Syntax.Type Choir.Law Probability.QuasiBorel

theorem _root_.RePPL.Choir.Semantics.Symbolic.Value.Store.freeze_read_nat
    {prior current : Semantics.Symbolic.Value.Store} {next level value : Nat} (high : next ≤ level)
    (read : current.read level .nat = some value) :
    (prior.freeze current next).read level .nat = some value := by
  cases found : current level with
  | none => simp only [Semantics.Symbolic.Value.Store.read, found] at read; cases read
  | some entry =>
      rcases entry with ⟨ty, stored⟩
      simp only [Semantics.Symbolic.Value.Store.read, found] at read
      split at read
      · rename_i same
        cases same
        cases Option.some.inj read
        simp only [Semantics.Symbolic.Value.Store.read, Semantics.Symbolic.Value.Store.freeze,
          ite_eq_right (Nat.not_lt.mpr high), found, Option.bind_some,
          Semantics.Symbolic.Value.Entry.reify, Semantics.Symbolic.Convert.reify, ty_walk,
          Semantics.Symbolic.Convert.codecAlgebra, Option.map_some,
          Semantics.Symbolic.Value.Entry.embed, Semantics.Symbolic.Convert.embed,
          dite_eq_left trivial]
      · cases read

theorem _root_.RePPL.Choir.Law.Symbolic.Store.SlotAgrees.freeze_new
    {sample : Probability.Measure.Real.Carrier} {slot : Choir.Law.Slot}
    {prior current : Semantics.Symbolic.Value.Store} {next : Nat}
    {point : (Meaning.Space.Types.space slot.ty).Carrier}
    (agrees : Symbolic.Store.SlotAgrees sample slot current point) (high : next ≤ slot.level)
    (future : Probability.Measure.Real.Carrier) :
    Symbolic.Store.SlotAgrees future slot (prior.freeze current next) point := by
  constructor
  · intro entry found
    simp only [Semantics.Symbolic.Value.Store.freeze, ite_eq_right (Nat.not_lt.mpr high)] at found
    obtain ⟨initial, initialAt, converted⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨stored, rfl, related⟩ := agrees.1 initial initialAt
    obtain ⟨concreteEntry, reifiedEntry, embeddedEntry⟩ := Option.bind_eq_some_iff.mp converted
    change (Semantics.Symbolic.Convert.reify slot.ty stored).map (fun value => (⟨slot.ty, value⟩ : Dialect.Value.Entry)) =
      some concreteEntry at reifiedEntry
    obtain ⟨concrete, reifiedValue, rfl⟩ := Option.map_eq_some_iff.mp reifiedEntry
    change (Semantics.Symbolic.Convert.embed slot.ty concrete).map (fun value => (⟨slot.ty, value⟩ : Semantics.Symbolic.Value.Entry)) =
      some entry at embeddedEntry
    obtain ⟨symbolic, embeddedValue, rfl⟩ := Option.map_eq_some_iff.mp embeddedEntry
    exact ⟨symbolic, rfl,
      Symbolic.Convert.reify_embed_agrees related reifiedValue embeddedValue future⟩
  · intro value recorded
    exact Semantics.Symbolic.Value.Store.freeze_read_nat high (agrees.2 value recorded)

theorem _root_.RePPL.Choir.Law.Symbolic.Store.StoresAgree.freeze
    {sample : Probability.Measure.Real.Carrier} {next : Nat} :
    (slots : Choir.Law.Slots) →
      {prior current : Semantics.Symbolic.Value.Store} →
      {point : (Meaning.Space.Types.environment (Choir.Law.context slots)).Carrier} →
      Symbolic.Store.StoresAgree sample slots current point →
      Symbolic.Stable.StableBelow next slots prior point →
      Symbolic.Store.StoresAgreeAll slots (prior.freeze current next) point
  | [], _, _, _, _, _ => fun _ => trivial
  | slot :: rest, prior, current, point, agrees, stable => by
      intro future
      refine ⟨?_, Law.Symbolic.Store.StoresAgree.freeze rest agrees.2 stable.2 future⟩
      by_cases low : slot.level < next
      · have old := stable.1 low future
        constructor
        · intro entry found
          apply old.1 entry
          simpa only [Semantics.Symbolic.Value.Store.freeze, ite_eq_left low] using found
        · intro value recorded
          change (match (prior.freeze current next) slot.level with
            | none => none
            | some entry => if same : entry.ty = Ty.nat then some (same ▸ entry.value) else none) = _
          simp only [Semantics.Symbolic.Value.Store.freeze, ite_eq_left low]
          exact old.2 value recorded
      · exact agrees.1.freeze_new (Nat.le_of_not_gt low) future

theorem _root_.RePPL.Choir.Law.Symbolic.Store.Fresh.freeze
    {prior current : Semantics.Symbolic.Value.Store} {next later : Nat}
    (fresh : Symbolic.Store.Fresh current later) (high : next ≤ later) :
    Symbolic.Store.Fresh (prior.freeze current next) later := by
  intro level above
  simp only [Semantics.Symbolic.Value.Store.freeze,
    ite_eq_right (Nat.not_lt.mpr (Nat.le_trans high above)), fresh level above, Option.bind_none]

end RePPL.Choir.Symbolic
