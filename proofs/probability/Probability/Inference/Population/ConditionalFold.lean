module

public import Probability.Inference.Population.Conditional
public import Probability.Inference.Population.Fold
set_option autoImplicit false

/-! # Conditional laws along a fold of rows

A fold of population steps over a list of rows carries a conditional law row by
row. When each step at a reached prefix is a conditional step from the prefix's
target to the extended prefix's target, the fold of the steps' lifts is a
conditional law of the forward fold for the final target
(`conditional_fold_rows`). The lift at a row may depend on the rows already
visited. S-finiteness travels with each conditional kernel (`SFConditional`),
since every conditional step consumes it. The fold needs no normalization and
no positive target mass. -/

namespace Probability.Inference

open Probability.Measure

public section

variable {α : Type} {β : Type} {space : Space α}

/-- A conditional kernel on marked populations, with its s-finiteness. -/
structure SFConditional (ι : Type) (space : Space α) where
  val : Kernel space (markedSpace ι space)
  finite : Kernel.IsSFinite val

/-- Apply `lift` at each row, at the prefix visited before it. -/
@[expose] def foldConditional {ι : Type}
    (lift : List β → β → SFConditional ι space → SFConditional ι space) :
    List β → SFConditional ι space → List β → SFConditional ι space
  | _, conditional, [] => conditional
  | visited, conditional, y :: remaining =>
      foldConditional lift (visited ++ [y]) (lift visited y conditional) remaining

theorem conditional_fold_moves {ι : Type} {lanes : Lanes ι}
    {target : List β → Measure space} {start : Measure (populationSpace ι space)}
    {step : List β → β → Kernel (populationSpace ι space) (populationSpace ι space)}
    (lift : List β → β → SFConditional ι space → SFConditional ι space)
    (rows : List β) (initial : SFConditional ι space)
    (seed : ConditionalLaw lanes start (target []) initial.val)
    (moves : ∀ visited y remaining, rows = visited ++ y :: remaining →
      ConditionalStep lanes lanes (target visited) (target (visited ++ [y])) (step visited y)
        (fun conditional finite => (lift visited y ⟨conditional, finite⟩).val)) :
    ConditionalLaw lanes (runPrefixFold start step rows) (target rows)
      (foldConditional lift [] initial rows).val := by
  have along : ∀ remaining visited (conditional : SFConditional ι space) draws,
      rows = visited ++ remaining →
      ConditionalLaw lanes draws (target visited) conditional.val →
      ConditionalLaw lanes (draws.bind (Kernel.prefixFold step visited remaining)) (target rows)
        (foldConditional lift visited conditional remaining).val := by
    intro remaining
    induction remaining with
    | nil =>
        intro visited conditional draws path holds
        rw [Kernel.bind_prefixFold_nil, path, List.append_nil]
        exact holds
    | cons y remaining induction =>
        intro visited conditional draws path holds
        rw [Kernel.bind_prefixFold_cons]
        refine induction (visited ++ [y]) _ _ ?_
          (moves visited y remaining path draws conditional.val conditional.finite holds)
        rw [path, List.append_assoc, List.singleton_append]
  exact along rows [] initial start rfl seed

/-- A fold of conditional steps over rows is a conditional law of the forward
fold, indexed by the same steps. -/
theorem conditional_fold_rows {ι : Type} {lanes : Lanes ι}
    {target : List β → Measure space} {start : Measure (populationSpace ι space)}
    {step : β → Kernel (populationSpace ι space) (populationSpace ι space)}
    (lift : List β → β → SFConditional ι space → SFConditional ι space)
    (rows : List β) (initial : SFConditional ι space)
    (seed : ConditionalLaw lanes start (target []) initial.val)
    (moves : ∀ visited y remaining, rows = visited ++ y :: remaining →
      ConditionalStep lanes lanes (target visited) (target (visited ++ [y])) (step y)
        (fun conditional finite => (lift visited y ⟨conditional, finite⟩).val)) :
    ConditionalLaw lanes (start.bind (Kernel.foldList step rows)) (target rows)
      (foldConditional lift [] initial rows).val := by
  have run := conditional_fold_moves (step := fun _ y => step y) lift rows initial seed moves
  rw [runPrefixFold, Kernel.prefixFold_of_row] at run
  exact run

end

end Probability.Inference
