module

public import RePPL.Ch.Syntax.Shape
public import RePPL.Ch.Carrier.Uniform
public import Probability.Measure.Real.Interval
public import Probability.Real.Construction.Dedekind.AdditiveSelection
public import Probability.Real.Construction.Dedekind.Selection
public import Probability.Real.Nonnegative.Core
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Carrier.Reduce

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction

section Order

variable {α : Type} (le : α → α → Prop) (lt : α → α → Bool)

structure StrictOfTotal : Prop where
  refl : ∀ value, le value value
  trans : ∀ {first second third}, le first second → le second third → le first third
  total : ∀ first second, le first second ∨ le second first
  spec : ∀ first second, lt first second = true ↔ (le first second ∧ ¬le second first)

end Order

@[trust_claim] theorem real_order : StrictOfTotal Dedekind.le Base.base.lt where
  refl := Dedekind.le_refl
  trans := Dedekind.le_trans
  total := Dedekind.le_total
  spec first second := by exact @decide_eq_true_iff _ (Classical.propDecidable _)

@[trust_claim] theorem reduceAt_sum_eq_listSum {domain : Syntax.Type.Domain}
    (row : Syntax.Type.Domain.numericRow domain = true) {shape : Syntax.Type.Shape}
    (reading : Syntax.Type.Shape.Index shape → Base.base.Refined domain) :
    (Base.base.reduceAt .sum domain row reading).val =
      Dedekind.additiveLaws.listSum
        ((Syntax.Type.Shape.enumerate shape).map fun index => (reading index).val) := by
  rw [← Syntax.Type.Shape.fold_eq_listSum Dedekind.additiveLaws]
  change (Syntax.Type.Shape.fold _ _ reading).val = Syntax.Type.Shape.fold Dedekind.add Dedekind.zero _
  unfold Syntax.Type.Shape.fold
  generalize Syntax.Type.Shape.enumerate shape = indices
  induction indices with
  | nil => exact Dedekind.ofRat_zero
  | cons index rest induction => exact congrArg (Dedekind.add (reading index).val) induction

@[trust_claim] theorem realReduce_sum_eq_listSum {shape : Syntax.Type.Shape}
    (reading : Syntax.Type.Shape.Index shape → Carrier) :
    (Base.base.reduceAt .sum .all rfl (fun index => ⟨reading index, trivial⟩)).val =
      Dedekind.additiveLaws.listSum ((Syntax.Type.Shape.enumerate shape).map reading) :=
  reduceAt_sum_eq_listSum (domain := .all) rfl (fun index => ⟨reading index, trivial⟩)

section Reduction

open Probability.Real.Construction.Dedekind

theorem foldr_map_step {ι α β : Type} (embed : α → β) {step : α → α → α} {other : β → β → β}
    (commutes : ∀ first second, embed (step first second) = other (embed first) (embed second))
    (values : ι → α) (initial : α) :
    (indices : List ι) →
      embed (indices.foldr (fun index total => step (values index) total) initial) =
        indices.foldr (fun index total => other (embed (values index)) total) (embed initial)
  | [] => rfl
  | index :: rest => by
      simp only [List.foldr_cons, commutes, foldr_map_step embed commutes values initial rest]

noncomputable def reduceScalar {shape : Syntax.Type.Shape} (op : Syntax.Core.Reduction)
    (values : Syntax.Type.Shape.Index shape → selection.Carrier) : selection.Carrier :=
  op.apply Base.base.add Base.base.mul Base.base.lt (Base.base.rat 0) (Base.base.rat 1) values

theorem reduceAt_val {shape : Syntax.Type.Shape} {domain : Syntax.Type.Domain}
    (row : domain.numericRow = true) (op : Syntax.Core.Reduction)
    (values : Syntax.Type.Shape.Index shape → Base.base.Refined domain) :
    (Base.base.reduceAt op domain row values).val =
      reduceScalar op (fun index => (values index).val) := by
  cases op with
  | sum =>
      exact foldr_map_step
        (step := fun left right : Base.base.Refined domain =>
          ⟨Base.base.add left.val right.val,
            Base.base.add_mem (Syntax.Type.Domain.numeric_add row) left.property right.property⟩)
        (other := Base.base.add) Subtype.val (fun _ _ => rfl) values
        ⟨Base.base.rat 0, Base.base.rat_mem (Syntax.Type.Domain.numeric_zero row)⟩ _
  | prod =>
      exact foldr_map_step
        (step := fun left right : Base.base.Refined domain =>
          ⟨Base.base.mul left.val right.val,
            Base.base.mul_mem (Syntax.Type.Domain.numeric_mul row) left.property right.property⟩)
        (other := Base.base.mul) Subtype.val (fun _ _ => rfl) values
        ⟨Base.base.rat 1, Base.base.rat_mem (Syntax.Type.Domain.numeric_one row)⟩ _
  | max =>
      dsimp only [Syntax.Core.Base.reduceAt, reduceScalar, Syntax.Core.Reduction.apply]
      unfold Syntax.Type.Shape.foldFirst
      generalize Syntax.Type.Shape.enumerate shape = indices
      cases indices with
      | nil => rfl
      | cons first rest =>
          dsimp only
          exact foldr_map_step
            (step := fun left right : Base.base.Refined domain =>
              bif Base.base.lt left.val right.val then right else left)
            (other := fun left right => bif Base.base.lt left right then right else left)
            Subtype.val
            (fun left right => by cases Base.base.lt left.val right.val <;> rfl) values
            (values first) rest
  | min =>
      dsimp only [Syntax.Core.Base.reduceAt, reduceScalar, Syntax.Core.Reduction.apply]
      unfold Syntax.Type.Shape.foldFirst
      generalize Syntax.Type.Shape.enumerate shape = indices
      cases indices with
      | nil => rfl
      | cons first rest =>
          dsimp only
          exact foldr_map_step
            (step := fun left right : Base.base.Refined domain =>
              bif Base.base.lt left.val right.val then left else right)
            (other := fun left right => bif Base.base.lt left right then left else right)
            Subtype.val
            (fun left right => by cases Base.base.lt left.val right.val <;> rfl) values
            (values first) rest

@[trust_claim] theorem toReal_nnrealReduce {shape : Syntax.Type.Shape} (op : Syntax.Core.Reduction)
    (values : Syntax.Type.Shape.Index shape → NNReal) :
    NNReal.toReal (Base.base.reduceAt op .nonneg rfl values) =
      reduceScalar op (fun index => NNReal.toReal (values index)) :=
  reduceAt_val (domain := .nonneg) rfl op values

section Select

variable {α ι : Type} (le : α → α → Prop) {step : α → α → α}

theorem foldr_select_le
    (picks : ∀ first second, step first second = first ∨ step first second = second)
    {values : ι → α} {bound : α} :
    (indices : List ι) →
      {initial : α} →
      le initial bound →
      (∀ index ∈ indices, le (values index) bound) →
      le (indices.foldr (fun index total => step (values index) total) initial) bound
  | [], _, initialLe, _ => initialLe
  | index :: rest, _, initialLe, below => by
      rw [List.foldr_cons]
      rcases picks (values index) (rest.foldr (fun index total => step (values index) total) _)
        with chosen | chosen <;> rw [chosen]
      · exact below index List.mem_cons_self
      · exact foldr_select_le picks rest initialLe fun other member =>
          below other (List.mem_cons_of_mem _ member)

theorem le_foldr_select (refl : ∀ value, le value value)
    (trans : ∀ {first second third}, le first second → le second third → le first third)
    (above : ∀ first second, le first (step first second) ∧ le second (step first second))
    {values : ι → α} :
    (indices : List ι) →
      (initial : α) →
      le initial (indices.foldr (fun index total => step (values index) total) initial) ∧
        ∀ index ∈ indices,
          le (values index) (indices.foldr (fun index total => step (values index) total) initial)
  | [], initial => ⟨refl initial, fun _ member => nomatch member⟩
  | index :: rest, initial => by
      obtain ⟨seed, entries⟩ := le_foldr_select refl trans above rest initial
      rw [List.foldr_cons]
      refine ⟨trans seed (above _ _).2, fun other member => ?_⟩
      rcases List.mem_cons.mp member with here | there
      · rw [here]
        exact (above _ _).1
      · exact trans (entries other there) (above _ _).2

theorem foldFirst_select (refl : ∀ value, le value value)
    (trans : ∀ {first second third}, le first second → le second third → le first third)
    (antisymm : ∀ {first second}, le first second → le second first → first = second)
    (picks : ∀ first second, step first second = first ∨ step first second = second)
    (above : ∀ first second, le first (step first second) ∧ le second (step first second))
    {shape : Syntax.Type.Shape} (empty : α) {values : Syntax.Type.Shape.Index shape → α}
    (best : Syntax.Type.Shape.Index shape) (below : ∀ index, le (values index) (values best)) :
    Syntax.Type.Shape.foldFirst step empty values = values best := by
  have member := Syntax.Type.Shape.mem_enumerate shape best
  unfold Syntax.Type.Shape.foldFirst
  generalize Syntax.Type.Shape.enumerate shape = indices at member
  cases indices with
  | nil => exact nomatch member
  | cons first rest =>
      dsimp only
      obtain ⟨seed, entries⟩ := le_foldr_select le refl trans above rest (values first)
      refine antisymm (foldr_select_le le picks rest (below first) fun index _ => below index) ?_
      rcases List.mem_cons.mp member with here | there
      · rw [here]
        exact seed
      · exact entries best there

theorem le_foldFirst_select (refl : ∀ value, le value value)
    (trans : ∀ {first second third}, le first second → le second third → le first third)
    (above : ∀ first second, le first (step first second) ∧ le second (step first second))
    {shape : Syntax.Type.Shape} (empty : α) {values : Syntax.Type.Shape.Index shape → α}
    (index : Syntax.Type.Shape.Index shape) :
    le (values index) (Syntax.Type.Shape.foldFirst step empty values) := by
  have member := Syntax.Type.Shape.mem_enumerate shape index
  unfold Syntax.Type.Shape.foldFirst
  generalize Syntax.Type.Shape.enumerate shape = indices at member
  cases indices with
  | nil => exact nomatch member
  | cons first rest =>
      dsimp only
      obtain ⟨seed, entries⟩ := le_foldr_select le refl trans above rest (values first)
      rcases List.mem_cons.mp member with here | there
      · rw [here]
        exact seed
      · exact entries index there

end Select

theorem le_of_realLt_false {first second : selection.Carrier}
    (fails : Base.base.lt first second = false) : le second first := by
  rcases le_total second first with holds | reversed
  · exact holds
  · exact Classical.byContradiction fun missing =>
      Bool.false_ne_true (fails.symm.trans ((real_order.spec first second).mpr ⟨reversed, missing⟩))

theorem max_picks (first second : selection.Carrier) :
    (bif Base.base.lt first second then second else first) = first ∨
      (bif Base.base.lt first second then second else first) = second := by
  cases Base.base.lt first second
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem max_above (first second : selection.Carrier) :
    le first (bif Base.base.lt first second then second else first) ∧
      le second (bif Base.base.lt first second then second else first) := by
  cases compared : Base.base.lt first second
  · exact ⟨le_refl first, le_of_realLt_false compared⟩
  · exact ⟨((real_order.spec first second).mp compared).1, le_refl second⟩

theorem min_picks (first second : selection.Carrier) :
    (bif Base.base.lt first second then first else second) = first ∨
      (bif Base.base.lt first second then first else second) = second := by
  cases Base.base.lt first second
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem min_below (first second : selection.Carrier) :
    le (bif Base.base.lt first second then first else second) first ∧
      le (bif Base.base.lt first second then first else second) second := by
  cases compared : Base.base.lt first second
  · exact ⟨le_of_realLt_false compared, le_refl second⟩
  · exact ⟨le_refl first, ((real_order.spec first second).mp compared).1⟩

@[trust_claim] theorem realReduce_max_eq {shape : Syntax.Type.Shape}
    {values : Syntax.Type.Shape.Index shape → selection.Carrier}
    (best : Syntax.Type.Shape.Index shape) (below : ∀ index, le (values index) (values best)) :
    reduceScalar .max values = values best :=
  foldFirst_select le le_refl le_trans le_antisymm max_picks max_above _ best below

@[trust_claim] theorem realReduce_min_eq {shape : Syntax.Type.Shape}
    {values : Syntax.Type.Shape.Index shape → selection.Carrier}
    (best : Syntax.Type.Shape.Index shape) (above : ∀ index, le (values best) (values index)) :
    reduceScalar .min values = values best :=
  foldFirst_select (fun first second => le second first) le_refl
    (fun first second => le_trans second first)
    (fun first second => (le_antisymm first second).symm) min_picks
    (fun first second => min_below first second) _ best above

theorem le_realReduce_max {shape : Syntax.Type.Shape}
    (values : Syntax.Type.Shape.Index shape → selection.Carrier)
    (index : Syntax.Type.Shape.Index shape) : le (values index) (reduceScalar .max values) :=
  le_foldFirst_select le le_refl le_trans max_above _ index

theorem realReduce_min_le {shape : Syntax.Type.Shape}
    (values : Syntax.Type.Shape.Index shape → selection.Carrier)
    (index : Syntax.Type.Shape.Index shape) : le (reduceScalar .min values) (values index) :=
  le_foldFirst_select (fun first second => le second first) le_refl
    (fun first second => le_trans second first) (fun first second => min_below first second) _ index

theorem enumerate_eq_nil {shape : Syntax.Type.Shape}
    (empty : Syntax.Type.Shape.Index shape → False) : Syntax.Type.Shape.enumerate shape = [] := by
  cases indices : Syntax.Type.Shape.enumerate shape with
  | nil => rfl
  | cons first _ => exact (empty first).elim

theorem realReduce_empty {shape : Syntax.Type.Shape} (empty : Syntax.Type.Shape.Index shape → False)
    (values : Syntax.Type.Shape.Index shape → selection.Carrier) :
    reduceScalar .max values = selection.ofRat 0 ∧
      reduceScalar .min values = selection.ofRat 0 := by
  simp only [reduceScalar, Syntax.Core.Reduction.apply, Syntax.Type.Shape.foldFirst,
    enumerate_eq_nil empty]
  exact ⟨rfl, rfl⟩

end Reduction

end RePPL.Ch.Carrier.Reduce
