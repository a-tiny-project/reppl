module

public import RePPL.Choir.Law.Symbolic.Eval.Outcome
public import RePPL.Choir.Law.Symbolic.Store

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law.Symbolic.Eval.Interface

open RePPL.Ch RePPL.Ch.Syntax.Type Choir.Law Probability.QuasiBorel

noncomputable def PayloadCorrect : Prop :=
  ∀ (sample : Probability.Measure.Real.Carrier) (slots : Slots)
    (store : Semantics.Symbolic.Value.Store) (mnemonic : Dialect.Mnemonic) (operands : List Nat)
    (result : Ty) (attributes : List (String × Dialect.Attr)) (regions : List Dialect.Region)
    (point : (Meaning.Space.Types.environment (context slots)).Carrier)
    (value : Hom (Meaning.Space.Types.environment (context slots))
      (Meaning.Space.Types.space result))
    (tree : Semantics.Draw.Decision Semantics.Symbolic.Value.Entry),
    Store.StoresAgree sample slots store point →
      Choir.Law.pureValue slots mnemonic operands result attributes regions = some value →
      Semantics.Symbolic.Eval.evalPayload store (.mk mnemonic operands result attributes regions) =
        some tree →
      Store.EntryAgrees sample result (tree.at sample) (value point)

def RecordedCorrect : Prop :=
  ∀ (sample : Probability.Measure.Real.Carrier) (store : Semantics.Symbolic.Value.Store)
    (operation : Dialect.Op) (natural : Nat)
    (tree : Semantics.Draw.Decision Semantics.Symbolic.Value.Entry),
    Slot.natural? operation = some natural →
      Semantics.Symbolic.Eval.evalPayload store operation = some tree →
      (tree.at sample).read .nat = some natural

noncomputable def StepAgrees (sample : Probability.Measure.Real.Carrier) (operation : Dialect.Op)
    (entry : Semantics.Symbolic.Value.Entry)
    (point : (Meaning.Space.Types.space operation.result).Carrier) : Prop :=
  Store.EntryAgrees sample operation.result entry point ∧
    ∀ natural, Slot.natural? operation = some natural → entry.read .nat = some natural

end RePPL.Choir.Law.Symbolic.Eval.Interface
