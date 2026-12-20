module
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Choir.Law.Symbolic.Eval.Interface
public import RePPL.Choir.Law.Symbolic.Stable

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law.Symbolic.Eval.Simulation

open RePPL.Ch RePPL.Ch.Syntax.Type Choir.Law Choir.Law.Table.Store Probability.QuasiBorel

mutual

theorem opValue_simulates (payloadCorrect : Interface.PayloadCorrect)
    (recordedCorrect : Interface.RecordedCorrect) (operation : Dialect.Op)
    {sample : Probability.Measure.Real.Carrier} {slots : Slots}
    {store : Semantics.Symbolic.Value.Store} {next : Nat}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree sample slots store point) (bounded : SlotsBelow slots next)
    (fresh : Store.Fresh store next)
    {value : Hom (Meaning.Space.Types.environment (context slots))
      (Meaning.Space.Types.space operation.result)}
    (lawful : opValue slots next operation = some value)
    {tree : Semantics.Draw.Decision Semantics.Symbolic.Value.Entry}
    (ran : Semantics.Symbolic.Eval.evalOp store next operation = some tree) :
    Interface.StepAgrees sample operation (tree.at sample) (value point) := by
  revert value
  cases operationShape : operation with
  | mk mnemonic operands result attributes regions =>
      intro value lawful
      rw [operationShape] at ran
      have originalLaw := lawful
      unfold opValue at lawful
      split at lawful
      · rename_i body
        obtain ⟨argument, output, typed⟩ := opValue_lam_type originalLaw
        subst result
        rw [lamValue_arrow] at lawful
        split at lawful
        · rename_i bound
          obtain ⟨bodyValue, bodyLaw, rfl⟩ := Option.map_eq_some_iff.mp lawful
          simp only [Semantics.Symbolic.Eval.evalOp, Semantics.Symbolic.Eval.pureOutcome, ty_walk,
            Semantics.Symbolic.Eval.regionOpAlgebra, beq_self_eq_true, bound, ↓reduceIte,
            Option.some.injEq] at ran
          subst tree
          refine ⟨⟨_, rfl, ?_⟩, ?_⟩
          · intro storedArgument semanticArgument argumentAgrees answer applied
            obtain ⟨returned, bodyRan, observed⟩ := Outcome.bindOutcome_pure_at applied sample
            exact regionValue_simulates payloadCorrect recordedCorrect body agrees
              (bounded.mono (Nat.le_succ _)) (fresh.mono (Nat.le_succ _)) argumentAgrees bodyLaw
              bodyRan observed
          · intro natural recorded
            cases recorded
        · cases lawful
      · rename_i body
        obtain ⟨shape, element, typed⟩ := opValue_tabulate_type originalLaw
        subst result
        rw [tabulateValue_tensor] at lawful
        split at lawful
        · rename_i bound
          obtain ⟨bodyValue, bodyLaw, rfl⟩ := Option.map_eq_some_iff.mp lawful
          simp only [Semantics.Symbolic.Eval.evalOp, Semantics.Symbolic.Eval.pureOutcome, ty_walk,
            Semantics.Symbolic.Eval.regionOpAlgebra, beq_self_eq_true, bound, ↓reduceIte] at ran
          obtain ⟨table, built, rfl⟩ := Option.map_eq_some_iff.mp ran
          rw [Semantics.Draw.Decision.map_at]
          refine ⟨⟨table.at sample, rfl, ?_⟩, ?_⟩
          · intro index
            obtain ⟨coordinateTree, coordinateRan, coordinateSame⟩ :=
              Outcome.productOutcome_at shape built sample index
            obtain ⟨returned, bodyRan, observed⟩ := Outcome.bindOutcome_pure_at coordinateRan sample
            rw [coordinateSame] at observed
            have indexAgrees : Agrees sample (.index shape) index index := by rfl
            exact regionValue_simulates payloadCorrect recordedCorrect body
              (argument := .index shape) (storedArgument := index) (semanticArgument := index)
              agrees (bounded.mono (Nat.le_succ _)) (fresh.mono (Nat.le_succ _)) indexAgrees bodyLaw
              bodyRan observed
          · intro natural recorded
            cases recorded
        · cases lawful
      · rename_i scrutinee onLeft onRight
        split at lawful
        · rename_i left right leftArgument rightArgument
          obtain ⟨scrutineeValue, readLaw, restLaw⟩ := Option.bind_eq_some_iff.mp lawful
          obtain ⟨first, firstLaw, restLaw⟩ := Option.bind_eq_some_iff.mp restLaw
          cases secondLaw : regionValue slots (next + 1 + onLeft.levels) onRight right result with
          | none => rw [secondLaw] at restLaw; cases restLaw
          | some second =>
              rw [secondLaw] at restLaw
              change some (Meaning.Space.Operations.sumCases scrutineeValue first second) = some value at restLaw
              have sameValue := Option.some.inj restLaw
              subst value
              simp only [Semantics.Symbolic.Eval.evalOp, leftArgument, rightArgument] at ran
              obtain ⟨scrutineeStored, readStored, branchRan⟩ := Option.bind_eq_some_iff.mp ran
              have related := agrees.read readLaw readStored
              rw [Meaning.Space.Operations.sumCases_apply]
              cases scrutineeStored with
              | inl stored =>
                  cases semanticCase : scrutineeValue point with
                  | inl semanticPoint =>
                      rw [semanticCase] at related
                      change Agrees sample left stored semanticPoint at related
                      obtain ⟨returned, selected, bodyRan, selectedRan, selectedSame⟩ :=
                        Outcome.bindOutcome_at branchRan sample
                      obtain ⟨answer, observed, rfl⟩ := Option.map_eq_some_iff.mp selectedRan
                      rw [selectedSame]
                      refine ⟨⟨answer, rfl, ?_⟩, ?_⟩
                      · exact regionValue_simulates payloadCorrect recordedCorrect onLeft agrees
                          (bounded.mono (Nat.le_succ _)) (fresh.mono (Nat.le_succ _)) related
                          firstLaw bodyRan observed
                      · intro natural recorded
                        cases recorded
                  | inr semanticPoint =>
                      rw [semanticCase] at related
                      change False at related
                      exact related.elim
              | inr stored =>
                  cases semanticCase : scrutineeValue point with
                  | inl semanticPoint =>
                      rw [semanticCase] at related
                      change False at related
                      exact related.elim
                  | inr semanticPoint =>
                      rw [semanticCase] at related
                      change Agrees sample right stored semanticPoint at related
                      obtain ⟨returned, selected, bodyRan, selectedRan, selectedSame⟩ :=
                        Outcome.bindOutcome_at branchRan sample
                      obtain ⟨answer, observed, rfl⟩ := Option.map_eq_some_iff.mp selectedRan
                      rw [selectedSame]
                      refine ⟨⟨answer, rfl, ?_⟩, ?_⟩
                      · exact regionValue_simulates payloadCorrect recordedCorrect onRight agrees
                          (bounded.mono
                            (by omega)) (fresh.mono (by omega)) related secondLaw bodyRan observed
                      · intro natural recorded
                        cases recorded
        · cases lawful
      · rename_i noLam noTabulate noCase
        rw [opValue_payload slots next mnemonic operands result attributes regions
            (fun _ _ region named arguments _ bodies => noLam region named arguments bodies)
            (fun _ _ region named arguments _ bodies => noTabulate region named arguments bodies)
            noCase] at originalLaw
        have unwrap : Semantics.Symbolic.Eval.evalOp store next
              (.mk mnemonic operands result attributes regions) =
            Semantics.Symbolic.Eval.evalPayload store
              (.mk mnemonic operands result attributes regions) := by
          apply Outcome.evalOp_payload_cases
          · intro argument resultBody attributesBody region equal
            obtain ⟨named, arguments, typed, _, bodies⟩ := Dialect.Op.mk.inj equal
            exact noLam region named arguments bodies
          · intro shape element attributesBody region equal
            obtain ⟨named, arguments, typed, _, bodies⟩ := Dialect.Op.mk.inj equal
            exact noTabulate region named arguments bodies
          · intro scrutinee resultBody attributesBody onLeft onRight equal
            obtain ⟨named, arguments, _, _, bodies⟩ := Dialect.Op.mk.inj equal
            exact noCase scrutinee onLeft onRight named arguments bodies
        rw [unwrap] at ran
        exact ⟨payloadCorrect sample slots store _ _ _ _ _ point _ tree agrees originalLaw ran,
          fun natural recorded => recordedCorrect sample store _ natural tree recorded ran⟩
termination_by 2 * operation.size
decreasing_by
  all_goals
    simp only [operationShape, Dialect.Op.size_eq, Dialect.Region.sizes]
    omega

theorem regionValue_simulates (payloadCorrect : Interface.PayloadCorrect)
    (recordedCorrect : Interface.RecordedCorrect) (region : Dialect.Region)
    {sample : Probability.Measure.Real.Carrier} {slots : Slots}
    {store : Semantics.Symbolic.Value.Store} {next : Nat} {argument result : Ty}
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
    Agrees sample result answer (value (semanticArgument, point)) := by
  rw [Semantics.Symbolic.Eval.evalRegion] at ran
  rw [regionValue] at lawful
  obtain ⟨final, bodyRan, yielded⟩ := Outcome.bindOutcome_pure_at ran sample
  obtain ⟨finalSlots, finalNext, finalPoint, continued, readLaw, same, finalAgrees, -, -, -⟩ :=
    opsValue_simulates payloadCorrect recordedCorrect region.body
      (agrees.cons_set bounded storedArgument semanticArgument argumentAgrees)
      (bounded.cons (Nat.lt_succ_self _) argument none)
      (fresh.set _ (Nat.lt_succ_self _)) lawful bodyRan
  have finalRead : (final.at sample).read region.result result = some answer := by
    change (match final.at sample region.result with
      | none => none
      | some entry => entry.read result) = some answer
    rw [yielded]
    exact observed
  exact (congrArg (Agrees sample result answer) same).mpr (finalAgrees.read readLaw finalRead)
termination_by 2 * region.size
decreasing_by
  simp only [Dialect.Region.size_eq]
  omega

theorem opsValue_simulates (payloadCorrect : Interface.PayloadCorrect)
    (recordedCorrect : Interface.RecordedCorrect) (operations : List Dialect.Op)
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
            Stable.StableBelow cutoff finalSlots prior finalPoint := by
  cases listShape : operations with
  | nil =>
      rw [listShape, Semantics.Symbolic.Eval.evalOps.eq_def] at ran
      rw [listShape, opsValue.eq_def] at lawful
      cases ran
      exact ⟨slots, next, point, value, lawful, rfl, agrees, bounded, fresh,
        by simp only [Dialect.Op.levelsOf, Nat.add_zero], fun _ _ _ stable => stable⟩
  | cons operation rest =>
      rw [listShape, opsValue.eq_def] at lawful
      obtain ⟨source, sourceLaw, restLaw⟩ := Option.bind_eq_some_iff.mp lawful
      cases laterLaw : opsValue (Slot.of next operation :: slots)
          (next + operation.levels) rest continuation with
      | none => rw [laterLaw] at restLaw; cases restLaw
      | some later =>
          rw [laterLaw] at restLaw
          change some (Hom.comp later (Space.pair source (Hom.identity _))) = some value at restLaw
          have equalValue := Option.some.inj restLaw
          subst value
          rw [listShape, Semantics.Symbolic.Eval.evalOps.eq_def] at ran
          obtain ⟨entry, selected, stepped, restRan, selectedSame⟩ := Outcome.bindOutcome_at ran sample
          obtain ⟨⟨stored, equal, related⟩, recorded⟩ :=
            opValue_simulates payloadCorrect recordedCorrect operation agrees bounded fresh sourceLaw stepped
          rw [equal] at restRan recorded
          have extended : Store.StoresAgree sample (Slot.of next operation :: slots)
              (store.set next ⟨operation.result, stored⟩) (source point, point) := by
            refine ⟨⟨?_, ?_⟩, agrees.set_old bounded _⟩
            · intro entry found
              simp only [Slot.of, Semantics.Symbolic.Value.Store.set, ↓reduceIte,
                Option.some.injEq] at found
              exact ⟨stored, found.symm, related⟩
            · intro natural constant
              simpa only [Slot.of, Semantics.Symbolic.Value.Store.read,
                Semantics.Symbolic.Value.Store.set, ↓reduceIte,
                Semantics.Symbolic.Value.Entry.read] using recorded natural constant
          obtain ⟨finalSlots, finalNext, finalPoint, continued, done, same, finalAgrees,
              finalBounded, finalFresh, counter, finalStable⟩ :=
            opsValue_simulates payloadCorrect recordedCorrect rest extended
              (bounded.cons (by have := operation.levels_positive; omega) _ _)
              (fresh.set _ (by have := operation.levels_positive; omega)) laterLaw restRan
          rw [selectedSame]
          refine ⟨finalSlots, finalNext, finalPoint, continued, done, same, finalAgrees,
            finalBounded, finalFresh, ?_, ?_⟩
          · simp only [Dialect.Op.levelsOf]
            omega
          · intro cutoff prior high stable
            exact finalStable cutoff prior
              (by have := operation.levels_positive; omega) (stable.cons high (source point))
termination_by 2 * Dialect.Op.sizes operations + 1
decreasing_by
  all_goals
    simp only [listShape, Dialect.Op.sizes_cons]
    have positive := operation.size_positive
    omega

end

end RePPL.Choir.Law.Symbolic.Eval.Simulation
