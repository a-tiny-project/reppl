module

public import RePPL.Choir.Semantics.Draw.Decision
public import RePPL.Choir.Law.Table.Draw

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Decision

open RePPL.Ch
open Probability.Measure Probability.Measure.Real Probability.Real Probability.Real.Construction

theorem _root_.RePPL.Choir.Semantics.Draw.Decision.map_at {α β : Type} (transform : α → β)
    (tree : Semantics.Draw.Decision α) (sample : Carrier) :
    (tree.map transform).at sample = transform (tree.at sample) := by
  induction tree with
  | leaf value => rfl
  | branch cut yes no first second =>
      simp only [Semantics.Draw.Decision.map, Semantics.Draw.Decision.at]
      split <;> assumption

theorem _root_.RePPL.Choir.Semantics.Draw.Decision.bind_at {α β : Type}
    (tree : Semantics.Draw.Decision α) (continuation : α → Semantics.Draw.Decision β)
    (sample : Carrier) :
    (tree.bind continuation).at sample = (continuation (tree.at sample)).at sample := by
  induction tree with
  | leaf value => rfl
  | branch cut yes no first second =>
      simp only [Semantics.Draw.Decision.bind, Semantics.Draw.Decision.at]
      split <;> assumption

theorem _root_.RePPL.Choir.Semantics.Draw.Decision.mapM_at {α β : Type} (transform : α → Option β)
    (tree : Semantics.Draw.Decision α) {mapped : Semantics.Draw.Decision β}
    (ran : tree.mapM transform = some mapped) (sample : Carrier) :
    transform (tree.at sample) = some (mapped.at sample) := by
  induction tree generalizing mapped with
  | leaf value =>
      obtain ⟨answer, returned, rfl⟩ := Option.map_eq_some_iff.mp ran
      exact returned
  | branch cut yes no first second =>
      rw [Semantics.Draw.Decision.mapM] at ran
      obtain ⟨head, headRan, tailRan⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨tail, tailRead, same⟩ := Option.bind_eq_some_iff.mp tailRan
      cases same
      simp only [Semantics.Draw.Decision.at]
      split
      · exact first headRan
      · exact second tailRead

theorem _root_.RePPL.Choir.Semantics.Draw.Decision.bindM_at {α β : Type}
    (tree : Semantics.Draw.Decision α) (continuation : α → Option (Semantics.Draw.Decision β))
    {grown : Semantics.Draw.Decision β} (ran : tree.bindM continuation = some grown)
    (sample : Carrier) :
    ∃ selected,
      continuation (tree.at sample) = some selected ∧ grown.at sample = selected.at sample := by
  unfold Semantics.Draw.Decision.bindM at ran
  obtain ⟨nested, mapped, rfl⟩ := Option.map_eq_some_iff.mp ran
  exact ⟨nested.at sample, Semantics.Draw.Decision.mapM_at _ _ mapped sample,
    Semantics.Draw.Decision.bind_at _ id sample⟩

theorem _root_.RePPL.Choir.Semantics.Draw.Decision.uniform_ne (threshold : Carrier) :
    uniform01.AE fun sample => sample.val ≠ threshold := by
  classical
  by_cases represented : ∃ sample : UnitInterval, sample.val = threshold
  · obtain ⟨point, equal⟩ := represented
    apply Measure.NullSet.mono (uniform01_singleton point)
    intro sample present
    apply Subtype.ext
    exact (Classical.not_not.mp present).trans equal.symm
  · exact Measure.ae_of_forall fun sample equal => represented ⟨sample, equal⟩

theorem _root_.RePPL.Choir.Semantics.Draw.Decision.toStep_at_ae {α : Type}
    (tree : Semantics.Draw.Decision α) :
    uniform01.AE fun sample => tree.toStep.at sample.val = tree.at sample.val := by
  classical
  induction tree with
  | leaf value => exact Measure.ae_of_forall fun _ => rfl
  | branch cut yes no first second =>
      cases cut with
      | below threshold =>
          exact (first.and second).mono fun sample both => by
            simp only [Semantics.Draw.Decision.toStep, Semantics.Draw.Step.Core.Step.at, Semantics.Draw.Decision.at, Semantics.Draw.Affine.Cut.holds, decide_eq_true_eq]
            split <;> first | exact both.1 | exact both.2
      | above threshold =>
          exact ((first.and second).and (Semantics.Draw.Decision.uniform_ne threshold.denote)).mono fun sample both => by
            simp only [Semantics.Draw.Decision.toStep, Semantics.Draw.Step.Core.Step.at, Semantics.Draw.Decision.at, Semantics.Draw.Affine.Cut.holds, decide_eq_true_eq]
            rcases Dedekind.lt_or_lt_of_ne both.2 with below | above
            · rw [ite_eq_left below,
                ite_eq_right (fun opposite => Dedekind.lt_irrefl _ (Dedekind.lt_trans below opposite))]
              exact both.1.2
            · rw [ite_eq_right (fun opposite => Dedekind.lt_irrefl _ (Dedekind.lt_trans above opposite)),
                ite_eq_left above]
              exact both.1.1
      | constant value =>
          cases value
          · exact second.mono fun _ equal => by simpa only [Semantics.Draw.Decision.toStep, Semantics.Draw.Decision.at, Semantics.Draw.Affine.Cut.holds, Bool.false_eq_true, ↓reduceIte] using equal
          · exact first.mono fun _ equal => by simpa only [Semantics.Draw.Decision.toStep, Semantics.Draw.Decision.at, Semantics.Draw.Affine.Cut.holds, ↓reduceIte] using equal

theorem _root_.RePPL.Choir.Semantics.Draw.Decision.lintegral_integrate_unit {α : Type}
    (integrand : α → ENNReal) (tree : Semantics.Draw.Decision α) {table : Exact.Table α}
    (found : tree.integrate (.rat 0) (.rat 1) = some table) :
    lintegral uniform01 (fun sample => integrand (tree.at sample.val)) =
      Law.Table.Weights.weigh table integrand := by
  rw [← RePPL.Choir.Law.Table.Draw.lintegral_integrate_unit integrand tree.toStep found]
  exact lintegral_congr_ae
    ((Semantics.Draw.Decision.toStep_at_ae tree).mono fun _ equal => congrArg integrand equal.symm)

end RePPL.Choir.Decision
