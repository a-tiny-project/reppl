module

public import RePPL.Choir.Law.Symbolic.Store

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law.Symbolic.Stable

open RePPL.Ch RePPL.Ch.Syntax.Type Choir.Law Probability.QuasiBorel

noncomputable def StableBelow (next : Nat) :
    (slots : Choir.Law.Slots) →
      Semantics.Symbolic.Value.Store →
      (Meaning.Space.Types.environment (Choir.Law.context slots)).Carrier →
      Prop
  | [], _, _ => True
  | slot :: rest, store, point =>
      (slot.level < next → ∀ sample, Store.SlotAgrees sample slot store point.1) ∧
        StableBelow next rest store point.2

theorem _root_.RePPL.Choir.Law.Symbolic.Store.StoresAgreeAll.stableBelow {next : Nat} :
    (slots : Choir.Law.Slots) →
      {store : Semantics.Symbolic.Value.Store} →
      {point : (Meaning.Space.Types.environment (Choir.Law.context slots)).Carrier} →
      Store.StoresAgreeAll slots store point →
      StableBelow next slots store point
  | [], _, _, _ => trivial
  | _ :: rest, _, _, agrees =>
      ⟨fun _ sample => (agrees sample).1,
        Store.StoresAgreeAll.stableBelow rest fun sample => (agrees sample).2⟩

theorem StableBelow.cons {next level : Nat} {ty : Ty} {natural : Option Nat}
    {slots : Choir.Law.Slots} {store : Semantics.Symbolic.Value.Store}
    {point : (Meaning.Space.Types.environment (Choir.Law.context slots)).Carrier}
    (stable : StableBelow next slots store point) (high : next ≤ level)
    (value : (Meaning.Space.Types.space ty).Carrier) :
    StableBelow next (⟨level, ty, natural⟩ :: slots) store (value, point) :=
  ⟨fun low => False.elim (Nat.not_lt.mpr high low), stable⟩

end RePPL.Choir.Law.Symbolic.Stable
