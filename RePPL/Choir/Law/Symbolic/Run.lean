module

public import RePPL.Choir.Law.Symbolic.Run.Simulation
public import RePPL.Choir.Law.Symbolic.Uniform

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law.Symbolic.Run

open RePPL.Ch RePPL.Ch.Syntax.Type Probability.QuasiBorel Meaning.Space.Monad Meaning.Space.Types

theorem runOps_simulates (operations : List Dialect.Op) {slots : Law.Slots}
    {store : Semantics.Symbolic.Value.Store} {next : Nat}
    {point : (environment (Law.context slots)).Carrier}
    (agrees : Store.StoresAgreeAll slots store point) (bounded : Table.Store.SlotsBelow slots next)
    (fresh : Store.Fresh store next) {α : Type} {target : Space SFinite.realSource}
    {related : α → target.Carrier → Prop}
    (consume : Semantics.Symbolic.Value.Store → Option (Exact.Table α))
    (continuation : (final : Law.Slots) →
      Nat →
      Option (Hom (environment (Law.context final)) (laws .sfin target)))
    (each : ∀ final level stored semantic law,
      Store.StoresAgreeAll final stored semantic →
        continuation final level = some law →
        Table.Product.PartialObserves related (consume stored) (law semantic))
    {law : Hom (environment (Law.context slots)) (laws .sfin target)}
    (lawful : Law.opsLaw .sfin slots next operations continuation = some law)
    (cut : Semantics.Control.UniformCut := .first) :
    Table.Product.PartialObserves related
      (Exact.Table.Algebra.tableBind (Semantics.Symbolic.Run.runOps (cut := cut) store next operations) consume)
      (law point) :=
  Simulation.runOps_simulates Eval.Payload.payload_correct Eval.Payload.recorded_correct
    Uniform.uniform_prefix_correct cut operations agrees bounded fresh consume continuation each lawful

theorem runRegion_simulates (region : Dialect.Region) {slots : Law.Slots}
    {store : Semantics.Symbolic.Value.Store} {next : Nat} {argument result : Ty}
    {point : (environment (Law.context slots)).Carrier}
    (agrees : Store.StoresAgreeAll slots store point) (bounded : Table.Store.SlotsBelow slots next)
    (fresh : Store.Fresh store next) {stored : Semantics.Symbolic.Value argument}
    {semantic : (space argument).Carrier}
    (related : Control.Symbolic.AgreesAll argument stored semantic)
    {law : Hom (environment (argument :: Law.context slots)) (laws .sfin (space result))}
    (lawful : Law.regionLaw .sfin slots next region argument result = some law)
    (cut : Semantics.Control.UniformCut := .first) :
    Table.Product.PartialObserves (Control.Symbolic.AgreesAll result)
      (Semantics.Symbolic.Run.runRegion (cut := cut) store next region ⟨argument, stored⟩ result)
      (law (semantic, point)) :=
  Simulation.runRegion_simulates Eval.Payload.payload_correct Eval.Payload.recorded_correct
    Uniform.uniform_prefix_correct cut region agrees bounded fresh related lawful

end RePPL.Choir.Law.Symbolic.Run
