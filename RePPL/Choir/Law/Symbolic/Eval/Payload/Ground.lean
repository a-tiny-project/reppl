module

public import RePPL.Choir.Law.Symbolic.Eval.Interface
public import RePPL.Choir.Law.Table.Pure

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law.Symbolic.Eval.Payload.Ground

open RePPL.Ch RePPL.Ch.Syntax.Type Choir.Law Probability.QuasiBorel

theorem ground_agrees {sample : Probability.Measure.Real.Carrier} {slots : Slots}
    {store : Semantics.Symbolic.Value.Store} {mnemonic : Dialect.Mnemonic} {operands : List Nat}
    {result : Ty} {attributes : List (String × Dialect.Attr)} {regions : List Dialect.Region}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    {value : Hom (Meaning.Space.Types.environment (context slots))
      (Meaning.Space.Types.space result)}
    {tree : Semantics.Draw.Decision Semantics.Symbolic.Value.Entry}
    (agrees : Store.StoresAgree sample slots store point)
    (lawful : Choir.Law.pureValue slots mnemonic operands result attributes regions = some value)
    (ran : Semantics.Symbolic.Eval.ground store (.mk mnemonic operands result attributes regions) =
      some tree) : Store.EntryAgrees sample result (tree.at sample) (value point) := by
  obtain ⟨symbolicEntry, symbolicRan, same⟩ := Option.map_eq_some_iff.mp ran
  cases same
  obtain ⟨concreteEntry, concreteRan, embedded⟩ := Option.bind_eq_some_iff.mp symbolicRan
  have concreteAgrees := Table.Pure.pureValue_agrees slots store.reify mnemonic operands result
    attributes regions point value concreteEntry (Store.StoresAgree.reify sample slots agrees)
    lawful concreteRan
  obtain ⟨concreteValue, rfl, related⟩ := concreteAgrees
  obtain ⟨symbolicValue, valueEmbedded, same⟩ := Option.map_eq_some_iff.mp embedded
  cases same
  exact ⟨symbolicValue, rfl, Convert.embed_agrees related valueEmbedded⟩

end RePPL.Choir.Law.Symbolic.Eval.Payload.Ground
