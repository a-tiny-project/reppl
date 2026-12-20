module
import RePPL.Ch.Syntax.EvalSimp
public import RePPL.Ch.Surface.Notation
public meta import RePPL.Ch.Surface.Notation

public import RePPL.Distributions.Functions.List
public import Probability.Analysis.Gaussian.Network.Collapse
public import Probability.Analysis.Gaussian.Network.Predict
public import Probability.Real.Grind.Basic
import Probability.Real.Grind
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.GaussianVector.Update

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base
open RePPL.Distributions.Functions.List
open Probability Probability.Real
open Probability.Measure.Real (Carrier)
open Probability.Real.Construction.Dedekind (add mul sub div neg lt zero one)
open Probability.Analysis.Gaussian (entry dot frontWord resize dot_nil_left dot_nil_right)
open Surface.Derived.ListLaw (denoteEncode denoteDecode denoteDecode_encode denoteEncode_decode)

section Lists

variable {c : Ctx}

ch def zerosAlongFn over c {β : Ty} ⊢ List β → List ℝ :=
  fun budget => foldr (fun spent rest => 0 :: rest) [] budget

ch def oneHotAlongFn over c {β : Ty} ⊢ List β → List ℝ :=
  fun budget => snocFn (zerosAlongFn budget) 1

ch def resizeAlongFn over c {β : Ty} ⊢ List β → List ℝ → List ℝ :=
  fun budget values =>
    (foldr
      (fun spent rest left =>
        let step :=
          match listView left with
          | inl _ => ((0 : ℝ), left)
          | inr cell => cell
        step.1 :: rest step.2)
      (fun left => [])
      budget : List ℝ → List ℝ) values

ch def addPaddedFn over c ⊢ List ℝ → List ℝ → List ℝ :=
  fun left right =>
    (foldr
      (fun value rest unread =>
        match listView unread with
        | inl _ => value :: rest []
        | inr cell => (value + cell.1) :: rest cell.2)
      (fun unread => unread)
      left : List ℝ → List ℝ) right

ch def scaleFn over c ⊢ ℝ → List ℝ → List ℝ :=
  fun scalar values => foldr (fun value rest => (scalar * value) :: rest) [] values

ch def frontWordFn over c {α : Ty} ⊢ List α → List ℕ :=
  fun values =>
    (foldr
      (fun value state => (state.1 + 1, state.1 :: state.2))
      ((0, []) : ℕ × List ℕ)
      values).2

ch def takeEntryAlongFn over c {β : Ty} ⊢ List β → List ℝ → List ℝ × ℝ :=
  fun budget values =>
    (foldr
      (fun spent rest left =>
        match listView left with
        | inl _ => ([], 0)
        | inr cell =>
            let after := rest cell.2
            (cell.1 :: after.1, after.2))
      (fun left =>
        ([],
          match listView left with
          | inl _ => (0 : ℝ)
          | inr cell => cell.1))
      budget : List ℝ → List ℝ × ℝ) values

ch def combineAlongFn over c {β : Ty} ⊢ List β → List ℝ → List ℝ → ℝ × List ℝ :=
  fun budget current first =>
    (foldr
      (fun spent rest state =>
        match listView state.1 with
        | inl _ => (0, [])
        | inr cCell =>
            let fStep :=
              match listView state.2 with
              | inl _ => ((0 : ℝ), state.2)
              | inr fCell => fCell
            let after := rest (cCell.2, fStep.2)
            (after.1, (cCell.1 + after.1 * fStep.1) :: after.2))
      (fun state =>
        (match listView state.1 with
          | inl _ => (0 : ℝ)
          | inr cCell => cCell.1,
          []))
      budget : List ℝ × List ℝ → ℝ × List ℝ) (current, first)

end Lists

noncomputable def addPadded : List Carrier → List Carrier → List Carrier
  | [], right => right
  | value :: left, [] => value :: addPadded left []
  | value :: left, other :: right => add value other :: addPadded left right

section ListEval

variable {c : Ctx} (env : Env base c)

theorem reals_tail (values : (Ty.list (.real .all)).denote base) :
    reals (denoteEncode base (.real .all) (denoteDecode base (.real .all) values).tail) =
      (reals values).tail := by
  unfold reals
  rw [denoteDecode_encode, List.map_tail]

theorem reals_encode_cons (value : (Ty.real .all).denote base)
    (rest : (Ty.list (.real .all)).denote base) :
    reals (denoteEncode base (.real .all) (value :: denoteDecode base (.real .all) rest)) =
      value.val :: reals rest := by
  unfold reals
  rw [denoteDecode_encode]
  rfl

theorem reals_nil : reals (denoteEncode base (.real .all) []) = [] := by
  unfold reals
  rw [denoteDecode_encode]
  rfl

theorem zerosAlongFn_eval {β : Ty} (pure : Pure (zerosAlongFn (c := c) (β := β)))
    (budget : (Ty.list β).denote base) :
    reals ((zerosAlongFn (c := c) (β := β)).eval base pure env budget) =
      List.replicate (denoteDecode base β budget).length zero := by
  revert pure
  unfold zerosAlongFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp (Pure.right (Pure.right pure))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue]
  induction denoteDecode base β budget with
  | nil =>
      simp only [List.foldr_nil, reals, denoteDecode_encode, List.map_nil, List.length_nil,
        List.replicate_zero]
  | cons spent budget held =>
      rw [List.foldr_cons, List.length_cons, List.replicate_succ, ← held]
      simp only [reals, denoteDecode_encode, List.map_cons, LiteralForm.denote]
      exact congrArg (· :: _) rat_zero

private theorem resizeWalk {β : Type}
    (step : β →
      ((Ty.list (.real .all)).denote base → (Ty.list (.real .all)).denote base) →
      (Ty.list (.real .all)).denote base →
      (Ty.list (.real .all)).denote base)
    (stepped : ∀ spent rest left,
      reals (step spent rest left) =
        (reals left).headD zero ::
          reals
            (rest (denoteEncode base (.real .all) (denoteDecode base (.real .all) left).tail))) :
    ∀ (budget : List β) (values : (Ty.list (.real .all)).denote base),
      reals (budget.foldr step (fun _ => denoteEncode base (.real .all) []) values) =
        resize budget.length (reals values)
  | [], values => by simp [resize, reals, denoteDecode_encode]
  | spent :: budget, values => by
      rw [List.foldr_cons, stepped, resizeWalk step stepped budget, reals_tail]
      cases reals values with
      | nil => simp [resize, List.replicate_succ]
      | cons value rest => simp [resize]

theorem resizeAlongFn_eval {β : Ty} (pure : Pure (resizeAlongFn (c := c) (β := β)))
    (budget : (Ty.list β).denote base) (values : (Ty.list (.real .all)).denote base) :
    reals ((resizeAlongFn (c := c) (β := β)).eval base pure env budget values) =
      resize (denoteDecode base β budget).length (reals values) := by
  revert pure
  unfold resizeAlongFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.left (Pure.right (Pure.right (Pure.right (Pure.right pure)))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue, Surface.Derived.ListLaw.eval_viewValue]
  refine resizeWalk _ (fun spent rest left => ?_) _ values
  cases listed : denoteDecode base (.real .all) left with
  | nil =>
      simp only [reals, listed, denoteDecode_encode, List.map_cons, List.map_nil, List.headD_nil,
        List.tail_nil, LiteralForm.denote]
      have nilEq : left = denoteEncode base (.real .all) [] := by
        rw [← listed, denoteEncode_decode]
      rw [← nilEq]
      exact congrArg (· :: _) rat_zero
  | cons value more =>
      simp only [reals, listed, denoteDecode_encode, List.map_cons, List.headD_cons, List.tail_cons]

theorem addPaddedFn_eval (pure : Pure (addPaddedFn (c := c)))
    (left right : (Ty.list (.real .all)).denote base) :
    reals ((addPaddedFn (c := c)).eval base pure env left right) =
      addPadded (reals left) (reals right) := by
  revert pure
  unfold addPaddedFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.left (Pure.right (Pure.right (Pure.right (Pure.right pure)))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue, Surface.Derived.ListLaw.eval_viewValue, BinaryOp.eval]
  rw [show reals left = (denoteDecode base (.real .all) left).map Subtype.val from rfl]
  generalize denoteDecode base (.real .all) left = first
  induction first generalizing right with
  | nil => rfl
  | cons value first held =>
      rw [List.foldr_cons, List.map_cons]
      have readRight : reals right = (denoteDecode base (.real .all) right).map Subtype.val := rfl
      cases unread : denoteDecode base (.real .all) right with
      | nil =>
          dsimp only
          rw [reals_encode_cons, held, readRight, unread, reals_nil]
          rfl
      | cons other more =>
          dsimp only
          rw [reals_encode_cons, held, readRight, unread]
          unfold reals
          rw [denoteDecode_encode]
          rfl

theorem scaleFn_eval (pure : Pure (scaleFn (c := c))) (scalar : (Ty.real .all).denote base)
    (values : (Ty.list (.real .all)).denote base) :
    reals ((scaleFn (c := c)).eval base pure env scalar values) =
      (reals values).map (mul scalar.val) := by
  revert pure
  unfold scaleFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.right (Pure.right (Pure.right (Pure.right pure))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue, BinaryOp.eval]
  unfold reals
  induction denoteDecode base (.real .all) values with
  | nil => simp only [List.foldr_nil, denoteDecode_encode, List.map_nil]
  | cons value values held =>
      simp only [List.foldr_cons, denoteDecode_encode, List.map_cons]
      rw [held]
      rfl

private theorem foldr_frontWord {β L : Type} (read : L → List Nat) (step : β → Nat × L → Nat × L)
    (init : Nat × L)
    (stepped : ∀ value state,
      (step value state).1 = Nat.succ state.1 ∧ read (step value state).2 = state.1 :: read state.2)
    (initial : init.1 = 0 ∧ read init.2 = []) :
    ∀ values : List β,
      (values.foldr step init).1 = values.length ∧
        read (values.foldr step init).2 = frontWord values.length
  | [] => initial
  | value :: values => by
      obtain ⟨counted, read'⟩ := foldr_frontWord read step init stepped initial values
      rw [List.foldr_cons, (stepped value _).1, (stepped value _).2, counted, read']
      exact ⟨rfl, rfl⟩

theorem frontWordFn_eval {α : Ty} (pure : Pure (frontWordFn (c := c) (α := α)))
    (values : (Ty.list α).denote base) :
    denoteDecode base .nat ((frontWordFn (c := c) (α := α)).eval base pure env values) =
      frontWord (denoteDecode base α values).length := by
  revert pure
  unfold frontWordFn
  intro pure
  have parts :=
    (Surface.Derived.List.foldValue_pure_iff _ _ _).mp (Pure.right (Pure.right (Pure.right pure)))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue]
  exact (foldr_frontWord (denoteDecode base .nat) _ _ (fun _ _ => ⟨rfl, denoteDecode_encode _ _ _⟩)
    ⟨rfl, denoteDecode_encode _ _ _⟩ _).2

private theorem takeEntryAlongWalk {β : Type}
    (step : β →
      ((Ty.list (.real .all)).denote base →
        (Ty.list (.real .all)).denote base × (Ty.real .all).denote base) →
      (Ty.list (.real .all)).denote base →
      (Ty.list (.real .all)).denote base × (Ty.real .all).denote base)
    (finish : (Ty.list (.real .all)).denote base →
      (Ty.list (.real .all)).denote base × (Ty.real .all).denote base)
    (stepNil : ∀ spent rest left, denoteDecode base (.real .all) left = [] →
      reals (step spent rest left).1 = [] ∧ (step spent rest left).2.val = zero)
    (stepCons : ∀ spent rest left value more,
      denoteDecode base (.real .all) left = value :: more →
        reals (step spent rest left).1 =
          value.val :: reals (rest (denoteEncode base (.real .all) more)).1 ∧
        (step spent rest left).2.val = (rest (denoteEncode base (.real .all) more)).2.val)
    (finished : ∀ left,
      reals (finish left).1 = [] ∧ (finish left).2.val = entry (reals left) 0) :
    ∀ (budget : List β) (values : (Ty.list (.real .all)).denote base),
      reals (budget.foldr step finish values).1 = (reals values).take budget.length ∧
      (budget.foldr step finish values).2.val = entry (reals values) budget.length
  | [], values => by
      simp only [List.foldr_nil, List.length_nil, List.take_zero]
      exact finished values
  | spent :: budget, values => by
      rw [List.foldr_cons, List.length_cons]
      cases listed : denoteDecode base (.real .all) values with
      | nil =>
          have h := stepNil spent (budget.foldr step finish) values listed
          simp only [reals, listed, List.map_nil, List.take_nil, entry, List.getD_nil]
          exact h
      | cons value more =>
          have h := stepCons spent (budget.foldr step finish) values value more listed
          have next := takeEntryAlongWalk step finish stepNil stepCons finished budget
            (denoteEncode base (.real .all) more)
          have hReals : reals (denoteEncode base (.real .all) more) = more.map Subtype.val := by
            unfold reals
            rw [denoteDecode_encode]
          rw [hReals] at next
          rw [h.1, h.2, next.1, next.2]
          simp only [reals, listed, List.map_cons, List.take_succ_cons, entry, List.getD_cons_succ,
            and_self]

theorem takeEntryAlongFn_eval {β : Ty} (pure : Pure (takeEntryAlongFn (c := c) (β := β)))
    (budget : (Ty.list β).denote base) (values : (Ty.list (.real .all)).denote base) :
    reals ((takeEntryAlongFn (c := c) (β := β)).eval base pure env budget values).1 =
      (reals values).take (denoteDecode base β budget).length ∧
    ((takeEntryAlongFn (c := c) (β := β)).eval base pure env budget values).2.val =
      entry (reals values) (denoteDecode base β budget).length := by
  revert pure
  unfold takeEntryAlongFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.left (Pure.right (Pure.right (Pure.right (Pure.right pure)))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue, Surface.Derived.ListLaw.eval_viewValue]
  refine takeEntryAlongWalk _ _ ?_ ?_ ?_ (denoteDecode base β budget) values
  · intro spent rest left listed
    simp only [listed, reals, denoteDecode_encode, List.map_nil, LiteralForm.denote]
    exact ⟨trivial, rat_zero⟩
  · intro spent rest left value more listed
    simp only [listed, reals, denoteDecode_encode, List.map_cons, and_self]
  · intro left
    cases listed : denoteDecode base (.real .all) left with
    | nil =>
        simp only [reals, listed, denoteDecode_encode, List.map_nil, entry, List.getD_nil,
          LiteralForm.denote]
        exact ⟨trivial, rat_zero⟩
    | cons value more =>
        simp only [reals, listed, denoteDecode_encode, List.map_nil, List.map_cons, entry,
          List.getD_cons_zero, and_self]

theorem takeEntryAlongFn_fst_eval {β : Ty} (pure : Pure (takeEntryAlongFn (c := c) (β := β)))
    (budget : (Ty.list β).denote base) (values : (Ty.list (.real .all)).denote base) :
    reals ((takeEntryAlongFn (c := c) (β := β)).eval base pure env budget values).1 =
      (reals values).take (denoteDecode base β budget).length :=
  (takeEntryAlongFn_eval env pure budget values).1

theorem takeEntryAlongFn_snd_eval {β : Ty} (pure : Pure (takeEntryAlongFn (c := c) (β := β)))
    (budget : (Ty.list β).denote base) (values : (Ty.list (.real .all)).denote base) :
    ((takeEntryAlongFn (c := c) (β := β)).eval base pure env budget values).2.val =
      entry (reals values) (denoteDecode base β budget).length :=
  (takeEntryAlongFn_eval env pure budget values).2

private theorem combineAlongWalk {β : Type}
    (step : β →
      ((Ty.list (.real .all)).denote base × (Ty.list (.real .all)).denote base →
        (Ty.real .all).denote base × (Ty.list (.real .all)).denote base) →
      (Ty.list (.real .all)).denote base × (Ty.list (.real .all)).denote base →
      (Ty.real .all).denote base × (Ty.list (.real .all)).denote base)
    (finish : (Ty.list (.real .all)).denote base × (Ty.list (.real .all)).denote base →
      (Ty.real .all).denote base × (Ty.list (.real .all)).denote base)
    (stepNil : ∀ spent rest current first, denoteDecode base (.real .all) current = [] →
      (step spent rest (current, first)).1.val = zero ∧
      reals (step spent rest (current, first)).2 = [])
    (stepConsNil : ∀ spent rest current first cVal cMore,
      denoteDecode base (.real .all) current = cVal :: cMore →
      denoteDecode base (.real .all) first = [] →
        let after := rest (denoteEncode base (.real .all) cMore, first)
        (step spent rest (current, first)).1.val = after.1.val ∧
        reals (step spent rest (current, first)).2 =
          add cVal.val (mul after.1.val zero) :: reals after.2)
    (stepConsCons : ∀ spent rest current first cVal cMore fVal fMore,
      denoteDecode base (.real .all) current = cVal :: cMore →
      denoteDecode base (.real .all) first = fVal :: fMore →
        let after := rest (denoteEncode base (.real .all) cMore, denoteEncode base (.real .all) fMore)
        (step spent rest (current, first)).1.val = after.1.val ∧
        reals (step spent rest (current, first)).2 =
          add cVal.val (mul after.1.val fVal.val) :: reals after.2)
    (finished : ∀ current first,
      (finish (current, first)).1.val = entry (reals current) 0 ∧
      reals (finish (current, first)).2 = []) :
    ∀ (budget : List β) (current first : (Ty.list (.real .all)).denote base),
      (budget.foldr step finish (current, first)).1.val = entry (reals current) budget.length ∧
      reals (budget.foldr step finish (current, first)).2 =
        Probability.Analysis.Gaussian.combine
          (entry (reals current) budget.length)
          ((reals current).take budget.length)
          (resize budget.length (reals first))
  | [], current, first => by
      simp only [List.foldr_nil, List.length_nil, List.take_zero,
        Probability.Analysis.Gaussian.combine, List.zipWith_nil_left]
      exact finished current first
  | spent :: budget, current, first => by
      rw [List.foldr_cons, List.length_cons]
      cases cListed : denoteDecode base (.real .all) current with
      | nil =>
          have h := stepNil spent (budget.foldr step finish) current first cListed
          simp only [reals, cListed, List.map_nil, List.take_nil, entry, List.getD_nil,
            Probability.Analysis.Gaussian.combine, List.zipWith_nil_left]
          exact h
      | cons cVal cMore =>
          cases fListed : denoteDecode base (.real .all) first with
          | nil =>
              have h := stepConsNil spent (budget.foldr step finish) current first cVal cMore cListed fListed
              have next := combineAlongWalk step finish stepNil stepConsNil stepConsCons finished
                budget (denoteEncode base (.real .all) cMore) first
              have hC : reals (denoteEncode base (.real .all) cMore) = cMore.map Subtype.val := by
                unfold reals; rw [denoteDecode_encode]
              have hF : reals first = [] := by unfold reals; rw [fListed]; rfl
              rw [hC, hF] at next
              refine ⟨h.1.trans ?_, h.2.trans ?_⟩
              · rw [next.1]
                simp only [reals, cListed, List.map_cons, entry, List.getD_cons_succ]
              · rw [next.1, next.2]
                simp only [reals, cListed, fListed, List.map_cons, List.map_nil, List.take_succ_cons,
                  entry, List.getD_cons_succ, resize, List.take_nil, List.length_nil, Nat.sub_zero,
                  List.nil_append, List.replicate_succ, Probability.Analysis.Gaussian.combine,
                  List.zipWith_cons_cons]
          | cons fVal fMore =>
              have h := stepConsCons spent (budget.foldr step finish) current first cVal cMore fVal fMore cListed fListed
              have next := combineAlongWalk step finish stepNil stepConsNil stepConsCons finished
                budget (denoteEncode base (.real .all) cMore) (denoteEncode base (.real .all) fMore)
              have hC : reals (denoteEncode base (.real .all) cMore) = cMore.map Subtype.val := by
                unfold reals; rw [denoteDecode_encode]
              have hF : reals (denoteEncode base (.real .all) fMore) = fMore.map Subtype.val := by
                unfold reals; rw [denoteDecode_encode]
              rw [hC, hF] at next
              refine ⟨h.1.trans ?_, h.2.trans ?_⟩
              · rw [next.1]
                simp only [reals, cListed, List.map_cons, entry, List.getD_cons_succ]
              · rw [next.1, next.2]
                simp only [reals, cListed, fListed, List.map_cons, List.take_succ_cons,
                  entry, List.getD_cons_succ, resize, List.length_cons, Nat.succ_sub_succ_eq_sub,
                  List.cons_append, Probability.Analysis.Gaussian.combine, List.zipWith_cons_cons]

theorem combineAlongFn_eval {β : Ty} (pure : Pure (combineAlongFn (c := c) (β := β)))
    (budget : (Ty.list β).denote base) (current first : (Ty.list (.real .all)).denote base) :
    ((combineAlongFn (c := c) (β := β)).eval base pure env budget current first).1.val =
      entry (reals current) (denoteDecode base β budget).length ∧
    reals ((combineAlongFn (c := c) (β := β)).eval base pure env budget current first).2 =
      Probability.Analysis.Gaussian.combine
        (entry (reals current) (denoteDecode base β budget).length)
        ((reals current).take (denoteDecode base β budget).length)
        (resize (denoteDecode base β budget).length (reals first)) := by
  revert pure
  unfold combineAlongFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.left (Pure.right (Pure.right (Pure.right (Pure.right (Pure.right (Pure.right pure)))))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue, Surface.Derived.ListLaw.eval_viewValue, BinaryOp.eval]
  refine combineAlongWalk _ _ ?_ ?_ ?_ ?_ (denoteDecode base β budget) current first
  · intro spent rest current first cListed
    simp only [cListed, reals, denoteDecode_encode, List.map_nil, LiteralForm.denote]
    exact ⟨rat_zero, trivial⟩
  · intro spent rest current first cVal cMore cListed fListed
    simp only [cListed, fListed, reals, denoteDecode_encode, List.map_cons, LiteralForm.denote]
    exact ⟨trivial, by rw [rat_zero]; rfl⟩
  · intro spent rest current first cVal cMore fVal fMore cListed fListed
    simp only [cListed, fListed, reals, denoteDecode_encode, List.map_cons]
    exact ⟨trivial, rfl⟩
  · intro current first
    cases cListed : denoteDecode base (.real .all) current with
    | nil =>
        simp only [reals, cListed, denoteDecode_encode, List.map_nil, entry, List.getD_nil,
          LiteralForm.denote]
        exact ⟨rat_zero, trivial⟩
    | cons cVal cMore =>
        simp only [reals, cListed, denoteDecode_encode, List.map_nil, List.map_cons, entry,
          List.getD_cons_zero, and_self]

theorem combineAlongFn_fst_eval {β : Ty} (pure : Pure (combineAlongFn (c := c) (β := β)))
    (budget : (Ty.list β).denote base) (current first : (Ty.list (.real .all)).denote base) :
    ((combineAlongFn (c := c) (β := β)).eval base pure env budget current first).1.val =
      entry (reals current) (denoteDecode base β budget).length :=
  (combineAlongFn_eval env pure budget current first).1

theorem combineAlongFn_snd_eval {β : Ty} (pure : Pure (combineAlongFn (c := c) (β := β)))
    (budget : (Ty.list β).denote base) (current first : (Ty.list (.real .all)).denote base) :
    reals ((combineAlongFn (c := c) (β := β)).eval base pure env budget current first).2 =
      Probability.Analysis.Gaussian.combine
        (entry (reals current) (denoteDecode base β budget).length)
        ((reals current).take (denoteDecode base β budget).length)
        (resize (denoteDecode base β budget).length (reals first)) :=
  (combineAlongFn_eval env pure budget current first).2

end ListEval

section Reads

@[trust_claim] theorem dot_addPadded :
    ∀ left right values : List Carrier,
      dot (addPadded left right) values = add (dot left values) (dot right values)
  | [], right, values => by
      change dot right values = add (dot [] values) (dot right values)
      rw [dot_nil_left]
      real_grind
  | value :: left, [], [] => by
      change zero = add zero zero
      real_grind
  | value :: left, [], point :: values => by
      change add (mul value point) (dot (addPadded left []) values) =
        add (add (mul value point) (dot left values)) zero
      rw [dot_addPadded left [] values, dot_nil_left]
      real_grind
  | value :: left, other :: right, [] => by
      change zero = add zero zero
      real_grind
  | value :: left, other :: right, point :: values => by
      change add (mul (add value other) point) (dot (addPadded left right) values) =
        add (add (mul value point) (dot left values)) (add (mul other point) (dot right values))
      rw [dot_addPadded left right values]
      real_grind

theorem dot_scale (scalar : Carrier) :
    ∀ coefficients values : List Carrier,
      dot (coefficients.map (mul scalar)) values = mul scalar (dot coefficients values)
  | [], values => by
      change dot [] values = mul scalar (dot [] values)
      rw [dot_nil_left]
      real_grind
  | coefficient :: coefficients, [] => by
      change zero = mul scalar zero
      real_grind
  | coefficient :: coefficients, value :: values => by
      change add (mul (mul scalar coefficient) value) (dot (coefficients.map (mul scalar)) values) =
        mul scalar (add (mul coefficient value) (dot coefficients values))
      rw [dot_scale scalar coefficients values]
      real_grind

theorem dot_zeros_append (coefficients : List Carrier) :
    ∀ (count : Nat) (values : List Carrier),
      dot (List.replicate count zero ++ coefficients) values = dot coefficients (values.drop count)
  | 0, _ => rfl
  | count + 1, [] => by rw [List.drop_nil, dot_nil_right, dot_nil_right]
  | count + 1, value :: values => by
      change add (mul zero value) (dot (List.replicate count zero ++ coefficients) values) =
        dot coefficients (values.drop count)
      rw [dot_zeros_append coefficients count values]
      real_grind

@[trust_claim] theorem dot_oneHot (count : Nat) (values : List Carrier) :
    dot (List.replicate count zero ++ [one]) values = entry values count := by
  rw [dot_zeros_append, entry_eq_headD]
  cases values.drop count with
  | nil => rfl
  | cons value rest =>
      change add (mul one value) (dot [] rest) = value
      rw [dot_nil_left]
      real_grind

theorem dot_take :
    ∀ (count : Nat) (coefficients values : List Carrier),
      dot coefficients (values.take count) = dot (coefficients.take count) values
  | 0, coefficients, values => by rw [List.take_zero, List.take_zero, dot_nil_right, dot_nil_left]
  | count + 1, [], values => by rw [List.take_nil, dot_nil_left, dot_nil_left]
  | count + 1, coefficient :: coefficients, [] => by
      rw [List.take_nil, dot_nil_right, dot_nil_right]
  | count + 1, coefficient :: coefficients, value :: values =>
      congrArg (add (mul coefficient value)) (dot_take count coefficients values)

@[trust_claim] theorem dot_block (start size : Nat) (coefficients values : List Carrier) :
    dot coefficients ((values.drop start).take size) =
      dot (List.replicate start zero ++ coefficients.take size) values := by
  rw [dot_zeros_append, dot_take]

end Reads

end RePPL.Distributions.GaussianVector.Update
