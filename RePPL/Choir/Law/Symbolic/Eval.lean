module

public import RePPL.Choir.Law.Symbolic.Eval.Simulation
public import RePPL.Choir.Law.Symbolic.Eval.Payload

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law.Symbolic.Eval

open RePPL.Ch RePPL.Ch.Syntax.Type Choir.Law Choir.Law.Table.Store Probability.QuasiBorel

theorem opValue_simulates (operation : Dialect.Op) {sample : Probability.Measure.Real.Carrier}
    {slots : Slots} {store : Semantics.Symbolic.Value.Store} {next : Nat}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree sample slots store point) (bounded : SlotsBelow slots next)
    (fresh : Store.Fresh store next)
    {value : Hom (Meaning.Space.Types.environment (context slots))
      (Meaning.Space.Types.space operation.result)}
    (lawful : opValue slots next operation = some value)
    {tree : Semantics.Draw.Decision Semantics.Symbolic.Value.Entry}
    (ran : Semantics.Symbolic.Eval.evalOp store next operation = some tree) :
    Interface.StepAgrees sample operation (tree.at sample) (value point) :=
  Simulation.opValue_simulates Payload.payload_correct Payload.recorded_correct operation agrees
    bounded fresh lawful ran

theorem regionValue_simulates (region : Dialect.Region) {sample : Probability.Measure.Real.Carrier}
    {slots : Slots} {store : Semantics.Symbolic.Value.Store} {next : Nat} {argument result : Ty}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree sample slots store point) (bounded : SlotsBelow slots next)
    (fresh : Store.Fresh store next) {storedArgument : Semantics.Symbolic.Value argument}
    {semanticArgument : (Meaning.Space.Types.space argument).Carrier}
    (argumentAgrees : Agrees sample argument storedArgument semanticArgument)
    {value : Hom (Meaning.Space.Types.environment (argument :: context slots))
      (Meaning.Space.Types.space result)}
    (lawful : regionValue slots next region argument result = some value)
    {tree : Semantics.Draw.Decision Semantics.Symbolic.Value.Entry}
    (ran : Semantics.Symbolic.Eval.evalRegion store next region ⟨argument, storedArgument⟩ =
      some tree)
    {answer : Semantics.Symbolic.Value result}
    (observed : (tree.at sample).read result = some answer) :
    Agrees sample result answer (value (semanticArgument, point)) :=
  Simulation.regionValue_simulates Payload.payload_correct Payload.recorded_correct region agrees
    bounded fresh argumentAgrees lawful ran observed

theorem opsValue_simulates (operations : List Dialect.Op)
    {sample : Probability.Measure.Real.Carrier} {slots : Slots}
    {store : Semantics.Symbolic.Value.Store} {next : Nat}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree sample slots store point) (bounded : SlotsBelow slots next)
    (fresh : Store.Fresh store next) {codomain : Space Meaning.Space.Types.randomSource}
    {continuation : (final : Slots) →
      Nat →
      Option (Hom (Meaning.Space.Types.environment (context final)) codomain)}
    {value : Hom (Meaning.Space.Types.environment (context slots)) codomain}
    (lawful : opsValue slots next operations continuation = some value)
    {final : Semantics.Draw.Decision Semantics.Symbolic.Value.Store}
    (ran : Semantics.Symbolic.Eval.evalOps store next operations = some final) :
    ∃ (finalSlots : Slots) (finalNext : Nat)
      (finalPoint : (Meaning.Space.Types.environment (context finalSlots)).Carrier)
      (continued : Hom (Meaning.Space.Types.environment (context finalSlots)) codomain),
      continuation finalSlots finalNext = some continued ∧
        value point = continued finalPoint ∧
        Store.StoresAgree sample finalSlots (final.at sample) finalPoint ∧
        SlotsBelow finalSlots finalNext ∧
        Store.Fresh (final.at sample) finalNext ∧
        finalNext = next + Dialect.Op.levelsOf operations ∧
        ∀ (cutoff : Nat) (prior : Semantics.Symbolic.Value.Store),
          cutoff ≤ next →
            Stable.StableBelow cutoff slots prior point →
            Stable.StableBelow cutoff finalSlots prior finalPoint :=
  Simulation.opsValue_simulates Payload.payload_correct Payload.recorded_correct operations agrees
    bounded fresh lawful ran

end RePPL.Choir.Law.Symbolic.Eval
