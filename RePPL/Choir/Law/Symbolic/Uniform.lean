module

public import RePPL.Choir.Law.Symbolic.Uniform.Interface
public import RePPL.Choir.Law.Symbolic.Scope
public import RePPL.Choir.Law.Symbolic.Quiet
public import RePPL.Choir.Law.Symbolic.Eval.Simulation
public import RePPL.Choir.Law.Sound
public import RePPL.Choir.Law.Symbolic.Eval.Payload

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law.Symbolic.Uniform

open RePPL.Ch Choir.Law Choir.Law.Sound Probability.QuasiBorel RePPL.Ch.Meaning.Space.Types

private theorem ret_levels {operation : Dialect.Op} {store : Semantics.Symbolic.Value.Store}
    {next : Nat} {tree : Semantics.Draw.Decision Semantics.Symbolic.Value.Entry}
    (returned : operation.mnemonic = .ret)
    (ran : Semantics.Symbolic.Eval.evalOp store next operation = some tree) :
    operation.levels = 1 := by
  cases operation with
  | mk mnemonic operands result attributes regions =>
      simp only [Dialect.Op.mnemonic] at returned
      cases returned
      cases regions with
      | nil => simp only [Dialect.Op.levels, Dialect.Region.levelsOf, Nat.add_zero]
      | cons _ _ =>
          simp only [Semantics.Symbolic.Eval.evalOp, Semantics.Symbolic.Eval.evalPayload,
            Semantics.Symbolic.Eval.evalStructure] at ran; cases ran

theorem uniform_prefix_simulates (payloadCorrect : Eval.Interface.PayloadCorrect)
    (recordedCorrect : Eval.Interface.RecordedCorrect) : Interface.UniformPrefixCorrect := by
  intro slots store next point agrees bounded fresh before terminator after returned
    tree ended prefixRan endedRan target continuation value lawful sample
  rw [opsLaw_append, opsLaw_quiet .sfin _ _ before (Quiet.evalOps_quiet before prefixRan)] at lawful
  have drawAgrees : Store.StoresAgree sample.val (⟨next, .real .unitInterval, none⟩ :: slots)
      (store.set next ⟨.real .unitInterval, .inr Semantics.Draw.Affine.draw⟩) (sample, point) :=
    (agrees sample.val).cons_set bounded _ sample (agrees_real_draw sample)
  obtain ⟨prefixSlots, prefixNext, prefixPoint, continued, continuedLaw, equal,
      prefixAgrees, prefixBounded, prefixFresh, counter, prefixStable⟩ :=
    Eval.Simulation.opsValue_simulates payloadCorrect recordedCorrect before drawAgrees
      (bounded.cons (Nat.lt_succ_self _) _ _) (fresh.set _ (Nat.lt_succ_self _)) lawful prefixRan
  subst prefixNext
  rw [opsLaw.eq_2] at continuedLaw
  obtain ⟨source, sourceLaw, restLaw⟩ := Option.bind_eq_some_iff.mp continuedLaw
  have quiet : Lower.Quiet terminator := by simp only [Lower.Quiet, returned]; decide
  rw [opLaw_quiet .sfin _ _ _ quiet] at sourceLaw
  obtain ⟨pure, pureLaw, rfl⟩ := Option.map_eq_some_iff.mp sourceLaw
  obtain ⟨later, laterLaw, rfl⟩ := Option.map_eq_some_iff.mp restLaw
  rw [bindContext_unit] at equal
  obtain ⟨selected, selectedRan, selectedSame⟩ := Semantics.Draw.Decision.bindM_at tree _ endedRan sample.val
  obtain ⟨answers, evaluated, rfl⟩ := Option.map_eq_some_iff.mp selectedRan
  rw [Semantics.Draw.Decision.map_at] at selectedSame
  have levels := ret_levels returned evaluated
  obtain ⟨⟨stored, typed, related⟩, recorded⟩ :=
    Eval.Simulation.opValue_simulates payloadCorrect recordedCorrect terminator prefixAgrees
      prefixBounded prefixFresh pureLaw evaluated
  have extended : Store.StoresAgree sample.val
      (Slot.of (next + 1 + Dialect.Op.levelsOf before) terminator :: prefixSlots)
      ((tree.at sample.val).set (next + 1 + Dialect.Op.levelsOf before) ⟨terminator.result, stored⟩)
      (pure prefixPoint, prefixPoint) := by
    refine ⟨⟨?_, ?_⟩, prefixAgrees.set_old prefixBounded _⟩
    · intro entry found
      simp only [Slot.of, Semantics.Symbolic.Value.Store.set, ↓reduceIte,
        Option.some.injEq] at found
      exact ⟨stored, found.symm, related⟩
    · intro natural constant
      rw [typed] at recorded
      simpa only [Slot.of, Semantics.Symbolic.Value.Store.read, Semantics.Symbolic.Value.Store.set,
        ↓reduceIte, Semantics.Symbolic.Value.Entry.read] using recorded natural constant
  have initialStable : Stable.StableBelow next (⟨next, .real .unitInterval, none⟩ :: slots) store
      (sample, point) := (Store.StoresAgreeAll.stableBelow slots agrees).cons (Nat.le_refl _) sample
  have stable : Stable.StableBelow next
      (Slot.of (next + 1 + Dialect.Op.levelsOf before) terminator :: prefixSlots) store
      (pure prefixPoint, prefixPoint) :=
    (prefixStable next store (Nat.le_succ _) initialStable).cons (by omega) (pure prefixPoint)
  have frozen := extended.freeze _ stable
  have finalFresh := (prefixFresh.set ⟨terminator.result, stored⟩ (Nat.lt_succ_self _)).freeze
    (prior := store) (by omega : next ≤ next + 1 + Dialect.Op.levelsOf before + 1)
  refine ⟨Slot.of (next + 1 + Dialect.Op.levelsOf before) terminator :: prefixSlots,
    (pure prefixPoint, prefixPoint), later, ?_, equal, ?_,
    prefixBounded.cons (Nat.lt_succ_self _) _ _, ?_⟩
  · simpa only [levels, context, Slot.of, List.map_cons, environment] using laterLaw
  · rw [Semantics.Draw.Decision.map_at, selectedSame, typed]
    exact frozen
  · rw [Semantics.Draw.Decision.map_at, selectedSame, typed]
    exact finalFresh

theorem uniform_prefix_correct : Interface.UniformPrefixCorrect :=
  uniform_prefix_simulates Eval.Payload.payload_correct Eval.Payload.recorded_correct

end RePPL.Choir.Law.Symbolic.Uniform
