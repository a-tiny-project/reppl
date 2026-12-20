module

public import Probability.Measure.Configuration.Unordered

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure

universe u v w

variable {α : Type u} {β : Type v}

theorem ListSpace.foldr_joint_measurable {element : Space α} {result : Space β}
    {step : α → β → β}
    (measurable : MeasurableMap (Space.product element result) result
      (fun pair => step pair.1 pair.2)) :
    MeasurableMap (Space.product (Space.list element) result) result
      (fun p => p.1.foldr step p.2) :=
  ListSpace.fold_measurable (element := element)
    (step := fun input => step input.1 input.2.1) (MeasurableMap.identity result)
    (MeasurableMap.comp measurable
      (Space.pair_measurable (Space.first_measurable _ _)
        (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _))))

theorem ListSpace.foldr_measurable {element : Space α} {result : Space β}
    {step : α → β → β}
    (measurable : MeasurableMap (Space.product element result) result
      (fun pair => step pair.1 pair.2))
    (initial : β) :
    MeasurableMap (Space.list element) result (List.foldr step initial) := by
  intro set measured
  exact MeasurableMap.comp (ListSpace.foldr_joint_measurable measurable)
    (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ initial))
    (set := set) measured

namespace Unordered

def add (left right : Unordered α) : Unordered α :=
  Quotient.liftOn₂ left right (fun xs ys => unorder (xs ++ ys))
    (fun _ _ _ _ p q => Quotient.sound (List.Perm.append p q))

theorem add_unorder (xs ys : List α) :
    add (unorder xs) (unorder ys) = unorder (xs ++ ys) := rfl

theorem add_comm (left right : Unordered α) : add left right = add right left := by
  refine Quotient.inductionOn₂ left right ?_
  intro xs ys
  exact Quotient.sound List.perm_append_comm

theorem add_assoc (x y z : Unordered α) : add (add x y) z = add x (add y z) := by
  refine Quotient.inductionOn₃ x y z ?_
  intro xs ys zs
  exact congrArg unorder (List.append_assoc xs ys zs)

def Commute (step : α → β → β) : Prop :=
  ∀ x y state, step x (step y state) = step y (step x state)

variable {step : α → β → β}

theorem commute_iff_foldr_perm :
    Commute step ↔ ∀ {xs ys : List α}, xs.Perm ys → ∀ initial,
      xs.foldr step initial = ys.foldr step initial := by
  constructor
  · intro commute xs ys perm initial
    exact perm.foldr_eq' (fun x _ y _ => commute y x) initial
  · intro invariant x y state
    exact invariant (List.Perm.swap y x []) state

def fold (step : α → β → β) (commute : Commute step) (initial : β) : Unordered α → β :=
  forgetLabels (List.isSetoid α) (List.foldr step initial)
    (fun _ _ perm => commute_iff_foldr_perm.mp commute perm initial)

theorem fold_unorder (commute : Commute step) (initial : β) (xs : List α) :
    fold step commute initial (unorder xs) = xs.foldr step initial := rfl

theorem fold_add (commute : Commute step) (initial : β) (left right : Unordered α) :
    fold step commute initial (add left right) =
      fold step commute (fold step commute initial right) left := by
  refine Quotient.inductionOn₂ left right ?_
  intro xs ys
  exact List.foldr_append

section FoldMap

variable (combine : β → β → β) [assoc : Std.Associative combine] [comm : Std.Commutative combine]

theorem Commute.of_assoc_comm (contribute : α → β) :
    Commute (fun x rest => combine (contribute x) rest) := by
  intro x y rest
  dsimp only
  rw [← assoc.assoc, comm.comm (contribute x) (contribute y), assoc.assoc]

def foldMap (items : Unordered α) (contribute : α → β) (combine : β → β → β)
    [Std.Associative combine] [Std.Commutative combine] (initial : β) : β :=
  fold _ (Commute.of_assoc_comm combine contribute) initial items

theorem foldMap_unorder (xs : List α) (contribute : α → β) (initial : β) :
    foldMap (unorder xs) contribute combine initial =
      xs.foldr (fun x rest => combine (contribute x) rest) initial := rfl

theorem foldMap_hom {γ : Type w} (target : γ → γ → γ)
    [Std.Associative target] [Std.Commutative target]
    (items : Unordered α) (contribute : α → β) (initial : β) (project : β → γ)
    (hom : ∀ x y, project (combine x y) = target (project x) (project y)) :
    project (foldMap items contribute combine initial) =
      foldMap items (fun x => project (contribute x)) target (project initial) := by
  refine Quotient.inductionOn items ?_
  intro xs
  change project (xs.foldr (fun x rest => combine (contribute x) rest) initial) =
    xs.foldr (fun x rest => target (project (contribute x)) rest) (project initial)
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons, hom, ih, List.foldr_cons]

theorem foldMap_add (left right : Unordered α) (contribute : α → β) (initial : β)
    (identity : ∀ x, combine initial x = x) :
    foldMap (add left right) contribute combine initial =
      combine (foldMap left contribute combine initial) (foldMap right contribute combine initial) := by
  refine Quotient.inductionOn₂ left right ?_
  intro xs ys
  let step := fun x rest => combine (contribute x) rest
  change (xs ++ ys).foldr step initial = combine (xs.foldr step initial) (ys.foldr step initial)
  rw [List.foldr_append]
  induction xs with
  | nil => exact (identity _).symm
  | cons x xs ih =>
      rw [List.foldr_cons, ih, List.foldr_cons]
      exact (assoc.assoc _ _ _).symm

end FoldMap

variable {element : Space α} {result : Space β}

theorem fold_measurable (commute : Commute step)
    (measurable : MeasurableMap (Space.product element result) result
      (fun pair => step pair.1 pair.2))
    (initial : β) :
    MeasurableMap (Space.unordered element) result (fold step commute initial) :=
  forgetLabels_measurable (ListSpace.foldr_measurable measurable initial)

theorem map_fold (commute : Commute step)
    (measurable : MeasurableMap (Space.product element result) result
      (fun pair => step pair.1 pair.2))
    (initial : β) (law : Measure (Space.list element)) :
    law.map (List.foldr step initial) (ListSpace.foldr_measurable measurable initial) =
      (law.map unorder (unorder_quotient_map element).measurable).map
        (fold step commute initial) (fold_measurable commute measurable initial) :=
  configuration_map_sound (setoid := List.isSetoid α)
    (invariant := fun _ _ perm => commute_iff_foldr_perm.mp commute perm initial)
    (ListSpace.foldr_measurable measurable initial) law

end Unordered

end Probability.Measure
