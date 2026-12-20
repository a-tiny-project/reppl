module

public import Probability.Inference.Population
public import Probability.Measure.Kernel.PrefixFold
set_option autoImplicit false

namespace Probability.Inference

open Probability.Measure

universe u v

variable {α : Type u} {β : Type v}

public section

@[expose] noncomputable def runPrefixFold {ι : Type} {space : Space α}
    (start : Measure (populationSpace ι space))
    (step : List β → β → Kernel (populationSpace ι space) (populationSpace ι space))
    (rows : List β) : Measure (populationSpace ι space) :=
  start.bind (Kernel.prefixFold step [] rows)

theorem empirical_fold_moves {ι : Type} {lanes : Lanes ι} {space : Space α}
    {target : List β → Measure space} {start : Measure (populationSpace ι space)}
    {step : List β → β → Kernel (populationSpace ι space) (populationSpace ι space)}
    (rows : List β)
    (seed : EmpiricalInvariant lanes (target []) start)
    (moves : ∀ visited y remaining, rows = visited ++ y :: remaining →
      StepInvariant lanes lanes (target visited) (target (visited ++ [y])) (step visited y)) :
    EmpiricalInvariant lanes (target rows) (runPrefixFold start step rows) := by
  have along : ∀ remaining visited draws, rows = visited ++ remaining →
      EmpiricalInvariant lanes (target visited) draws →
      EmpiricalInvariant lanes (target rows) (draws.bind (Kernel.prefixFold step visited remaining)) := by
    intro remaining
    induction remaining with
    | nil =>
        intro visited draws path holds
        rw [Kernel.bind_prefixFold_nil, path, List.append_nil]
        exact holds
    | cons y remaining induction =>
        intro visited draws path holds
        rw [Kernel.bind_prefixFold_cons]
        refine induction (visited ++ [y]) _ ?_ (moves visited y remaining path draws holds)
        rw [path, List.append_assoc, List.singleton_append]
  exact along rows [] start rfl seed

theorem empirical_fold_rows {ι : Type} {lanes : Lanes ι} {space : Space α}
    {target : List β → Measure space} {start : Measure (populationSpace ι space)}
    {step : β → Kernel (populationSpace ι space) (populationSpace ι space)}
    (rows : List β)
    (seed : EmpiricalInvariant lanes (target []) start)
    (moves : ∀ visited y remaining, rows = visited ++ y :: remaining →
      StepInvariant lanes lanes (target visited) (target (visited ++ [y])) (step y)) :
    EmpiricalInvariant lanes (target rows) (start.bind (Kernel.foldList step rows)) := by
  have run := empirical_fold_moves (step := fun _ y => step y) rows seed moves
  rw [runPrefixFold, Kernel.prefixFold_of_row] at run
  exact run

end

end Probability.Inference
