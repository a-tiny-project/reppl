module

public import RePPL.Choir.Semantics.Symbolic.Run
public import RePPL.Choir.Law.Symbolic.Store

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law.Symbolic.Uniform.Interface

open RePPL.Ch Choir.Law Choir.Law.Table.Store Probability.QuasiBorel RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.Space.Types

noncomputable def UniformPrefixCorrect : Prop :=
  ∀ (slots : Slots) (store : Semantics.Symbolic.Value.Store) (next : Nat)
    (point : (environment (context slots)).Carrier),
    Store.StoresAgreeAll slots store point →
      SlotsBelow slots next →
      Store.Fresh store next →
      ∀ (before : List Dialect.Op) (terminator : Dialect.Op) (after : List Dialect.Op),
        terminator.mnemonic = .ret →
          ∀ (tree ended : Semantics.Draw.Decision Semantics.Symbolic.Value.Store),
            Semantics.Symbolic.Eval.evalOps
                  (store.set next ⟨.real .unitInterval, .inr Semantics.Draw.Affine.draw⟩) (next + 1)
                  before = some tree →
              tree.bindM (fun current =>
                  (Semantics.Symbolic.Eval.evalOp current (next + 1 + Dialect.Op.levelsOf before)
                      terminator).map
                    fun answers =>
                      answers.map fun entry =>
                        current.set (next + 1 + Dialect.Op.levelsOf before) entry) = some ended →
              ∀ (target : Space randomSource)
                (continuation : (final : Slots) →
                  Nat →
                  Option (Hom (environment (context final)) (laws .sfin target)))
                (value : Hom (environment ((.real .unitInterval) :: context slots))
                  (laws .sfin target)),
                opsLaw .sfin (⟨next, .real .unitInterval, none⟩ :: slots) (next + 1)
                      (before ++ terminator :: after) continuation = some value →
                  ∀ sample : (space (.real .unitInterval)).Carrier,
                    ∃ (finalSlots : Slots) (finalPoint : (environment (context finalSlots)).Carrier)
                      (later : Hom (environment (context finalSlots)) (laws .sfin target)),
                      opsLaw .sfin finalSlots (next + 1 + Dialect.Op.levelsOf before + 1) after
                            continuation = some later ∧
                        value (sample, point) = later finalPoint ∧
                        Store.StoresAgreeAll finalSlots
                          ((ended.map fun current => store.freeze current next).at sample.val)
                          finalPoint ∧
                        SlotsBelow finalSlots (next + 1 + Dialect.Op.levelsOf before + 1) ∧
                        Store.Fresh
                          ((ended.map fun current => store.freeze current next).at sample.val)
                          (next + 1 + Dialect.Op.levelsOf before + 1)

end RePPL.Choir.Law.Symbolic.Uniform.Interface
