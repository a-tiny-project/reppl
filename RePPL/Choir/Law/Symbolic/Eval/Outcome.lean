module
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Choir.Semantics.Symbolic.Eval
public import RePPL.Choir.Law.Table.Decision

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law.Symbolic.Eval.Outcome

open RePPL.Ch RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type

theorem bindOutcome_at {α β : Type} {source : Semantics.Symbolic.Eval.Outcome α}
    {continuation : α → Semantics.Symbolic.Eval.Outcome β} {grown : Semantics.Draw.Decision β}
    (ran : Semantics.Symbolic.Eval.bindOutcome source continuation = some grown)
    (sample : Probability.Measure.Real.Carrier) :
    ∃ tree selected,
      source = some tree ∧
        continuation (tree.at sample) = some selected ∧
        grown.at sample = selected.at sample := by
  obtain ⟨tree, built, bound⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨selected, selectedRan, same⟩ := Semantics.Draw.Decision.bindM_at tree continuation bound sample
  exact ⟨tree, selected, built, selectedRan, same⟩

theorem bindOutcome_pure_at {α β : Type} {source : Semantics.Symbolic.Eval.Outcome α}
    {transform : α → Option β} {grown : Semantics.Draw.Decision β}
    (ran : Semantics.Symbolic.Eval.bindOutcome source
        (fun value => (transform value).map Semantics.Draw.Decision.leaf) = some grown)
    (sample : Probability.Measure.Real.Carrier) :
    ∃ tree, source = some tree ∧ transform (tree.at sample) = some (grown.at sample) := by
  obtain ⟨tree, selected, built, selectedRan, same⟩ := bindOutcome_at ran sample
  obtain ⟨value, found, rfl⟩ := Option.map_eq_some_iff.mp selectedRan
  exact ⟨tree, built, same ▸ found⟩

theorem finProductOutcome_at {α : Type} :
    (extent : Nat) →
      {family : Fin extent → Semantics.Symbolic.Eval.Outcome α} →
      {tree : Semantics.Draw.Decision (Fin extent → α)} →
      Shape.finProduct Semantics.Symbolic.Eval.pureOutcome Semantics.Symbolic.Eval.bindOutcome
          extent family = some tree →
      (sample : Probability.Measure.Real.Carrier) →
      ∀ coordinate,
        ∃ selected,
          family coordinate = some selected ∧ selected.at sample = tree.at sample coordinate
  | 0, _, _, _, _, coordinate => coordinate.elim0
  | extent + 1, family, tree, ran, sample, coordinate => by
      rw [Shape.finProduct] at ran
      obtain ⟨head, grown, headRan, tailRan, same⟩ := bindOutcome_at ran sample
      obtain ⟨tail, selected, built, selectedRan, tailSame⟩ := bindOutcome_at tailRan sample
      change some (.leaf (Probability.Fin.cons (head.at sample) (tail.at sample))) = some selected at selectedRan
      cases selectedRan
      rw [same, tailSame]
      cases coordinate using Fin.cases with
      | zero => exact ⟨head, headRan, rfl⟩
      | succ inner => exact finProductOutcome_at extent built sample inner

theorem productOutcome_at {α : Type} :
    (shape : Shape) →
      {family : Shape.Index shape → Semantics.Symbolic.Eval.Outcome α} →
      {tree : Semantics.Draw.Decision (Shape.Index shape → α)} →
      Shape.product Semantics.Symbolic.Eval.pureOutcome Semantics.Symbolic.Eval.bindOutcome shape
          family = some tree →
      (sample : Probability.Measure.Real.Carrier) →
      ∀ index, ∃ selected, family index = some selected ∧ selected.at sample = tree.at sample index
  | [], family, tree, ran, sample, index => by
      rw [Shape.product] at ran
      obtain ⟨source, selected, built, selectedRan, same⟩ := bindOutcome_at ran sample
      change some (.leaf fun _ => source.at sample) = some selected at selectedRan
      cases selectedRan
      exact ⟨source, built, (congrFun same index).symm⟩
  | extent :: rest, family, tree, ran, sample, index => by
      rw [Shape.product] at ran
      obtain ⟨source, selected, built, selectedRan, same⟩ := bindOutcome_at ran sample
      change some (.leaf fun index => source.at sample index.1 index.2) = some selected at selectedRan
      cases selectedRan
      obtain ⟨inner, innerRan, innerSame⟩ := finProductOutcome_at extent built sample index.1
      obtain ⟨leaf, leafRan, leafSame⟩ := productOutcome_at rest innerRan sample index.2
      refine ⟨leaf, leafRan, ?_⟩
      rw [same]
      exact leafSame.trans (congrFun innerSame index.2)

theorem regionOp_refused (region : Dialect.Region)
    (interpret : Semantics.Symbolic.Value.Entry →
      Semantics.Symbolic.Eval.Outcome Semantics.Symbolic.Value.Entry)
    (mnemonic : Dialect.Mnemonic)
    (fallback : Semantics.Symbolic.Eval.Outcome Semantics.Symbolic.Value.Entry) (ty : Ty)
    (noArrow : ∀ argument result, ty = .arrow argument result → mnemonic = .lam → False)
    (noTensor : ∀ shape element, ty = .tensor shape element → mnemonic = .tabulate → False) :
    TyFold.Lazy.walk (Semantics.Symbolic.Eval.regionOpAlgebra region interpret mnemonic fallback)
        ty = fallback := by
  refine TyFold.walk
    (onTy := fun ty =>
      (∀ argument result, ty = .arrow argument result → mnemonic = .lam → False) →
        (∀ shape element, ty = .tensor shape element → mnemonic = .tabulate → False) →
        TyFold.Lazy.walk
            (Semantics.Symbolic.Eval.regionOpAlgebra region interpret mnemonic fallback) ty =
          fallback)
    (onFields := fun _ => True) (onList := fun _ => True) ?_ ty noArrow noTensor
  refine { unit := ?_
           bool := ?_
           atom := ?_
           nat := ?_
           real := ?_
           index := ?_
           product := ?_
           sum := ?_
           arrow := ?_
           tensor := ?_
           thunk := ?_
           data := ?_
           fieldsNil := trivial
           fieldsCons := fun _ _ _ _ => trivial
           listNil := trivial
           listCons := fun _ _ _ _ => trivial }
  all_goals intros
  all_goals simp only [ty_walk, Semantics.Symbolic.Eval.regionOpAlgebra]
  all_goals repeat' first | rfl | (solve | simp_all) | split

theorem evalOp_payload_cases (store : Semantics.Symbolic.Value.Store) (next : Nat)
    (operation : Dialect.Op)
    (noLam : ∀ argument result attributes region,
      operation = .mk .lam [] (.arrow argument result) attributes [region] → False)
    (noTabulate : ∀ shape element attributes region,
      operation = .mk .tabulate [] (.tensor shape element) attributes [region] → False)
    (noCase : ∀ scrutinee result attributes onLeft onRight,
      operation = .mk .valueCase [scrutinee] result attributes [onLeft, onRight] → False) :
    Semantics.Symbolic.Eval.evalOp store next operation =
      Semantics.Symbolic.Eval.evalPayload store operation := by
  unfold Semantics.Symbolic.Eval.evalOp
  split
  all_goals first
    | rfl
    | exact False.elim (noCase _ _ _ _ _ rfl)
    | (apply regionOp_refused
       · intro argument result typed named
         subst_vars
         first | contradiction | exact noLam _ _ _ _ rfl
       · intro shape element typed named
         subst_vars
         first | contradiction | exact noTabulate _ _ _ _ rfl)

end RePPL.Choir.Law.Symbolic.Eval.Outcome
