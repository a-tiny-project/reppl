module

public import Probability.Measure.Kernel.FoldList

set_option autoImplicit false

namespace Probability.Measure.Kernel

public section

universe u v

variable {α : Type u} {β : Type v} {space : Space α}

@[expose] noncomputable def prefixFold (step : List β → β → Kernel space space) :
    List β → List β → Kernel space space
  | _, [] => Kernel.deterministic (fun value => value) (MeasurableMap.identity space)
  | visited, y :: ys => (step visited y).comp (prefixFold step (visited ++ [y]) ys)

theorem prefixFold_nil (step : List β → β → Kernel space space) (visited : List β) :
    prefixFold step visited [] =
      Kernel.deterministic (fun value => value) (MeasurableMap.identity space) :=
  rfl

theorem prefixFold_cons (step : List β → β → Kernel space space) (visited : List β) (y : β)
    (ys : List β) :
    prefixFold step visited (y :: ys) =
      (step visited y).comp (prefixFold step (visited ++ [y]) ys) :=
  rfl

theorem bind_prefixFold_nil (step : List β → β → Kernel space space) (visited : List β)
    (start : Measure space) :
    start.bind (prefixFold step visited []) = start := by
  rw [prefixFold_nil, Measure.bind_deterministic, Measure.map_id]

theorem bind_prefixFold_cons (step : List β → β → Kernel space space) (visited : List β)
    (y : β) (ys : List β) (start : Measure space) :
    start.bind (prefixFold step visited (y :: ys)) =
      (start.bind (step visited y)).bind (prefixFold step (visited ++ [y]) ys) := by
  rw [prefixFold_cons, Measure.bind_assoc]

theorem prefixFold_of_row (step : β → Kernel space space) (visited ys : List β) :
    prefixFold (fun _ y => step y) visited ys = foldList step ys := by
  induction ys generalizing visited with
  | nil => rfl
  | cons y ys induction => rw [prefixFold_cons, foldList_cons, induction]

theorem prefixFold_relate {γ : Type u} {output : Space γ}
    {relate : List β → Measure space → Measure output → Prop}
    {model : List β → β → Kernel space space} {delivered : List β → β → Kernel output output}
    (ys : List β) {modelStart : Measure space} {deliveredStart : Measure output}
    (initial : relate [] modelStart deliveredStart)
    (extend : ∀ visited y remaining law draws, ys = visited ++ y :: remaining →
      relate visited law draws →
      relate (visited ++ [y]) (law.bind (model visited y)) (draws.bind (delivered visited y))) :
    relate ys (modelStart.bind (prefixFold model [] ys))
      (deliveredStart.bind (prefixFold delivered [] ys)) := by
  have along : ∀ remaining visited law draws, ys = visited ++ remaining →
      relate visited law draws →
      relate ys (law.bind (prefixFold model visited remaining))
        (draws.bind (prefixFold delivered visited remaining)) := by
    intro remaining
    induction remaining with
    | nil =>
        intro visited law draws path holds
        rw [bind_prefixFold_nil, bind_prefixFold_nil, path, List.append_nil]
        exact holds
    | cons y remaining induction =>
        intro visited law draws path holds
        rw [bind_prefixFold_cons, bind_prefixFold_cons]
        refine induction (visited ++ [y]) _ _ ?_ (extend visited y remaining law draws path holds)
        rw [path, List.append_assoc, List.singleton_append]
  exact along ys [] modelStart deliveredStart rfl initial

theorem prefixFold_bind_of_residual {γ : Type u} {output : Space γ}
    {residual : List β → Kernel output space}
    {model : List β → β → Kernel space space}
    {delivered : List β → β → Kernel output output}
    (ys : List β) {modelStart : Measure space} {deliveredStart : Measure output}
    (initial : modelStart = deliveredStart.bind (residual []))
    (transition : ∀ visited y remaining, ys = visited ++ y :: remaining →
      (residual visited).comp (model visited y) =
        (delivered visited y).comp (residual (visited ++ [y]))) :
    modelStart.bind (prefixFold model [] ys) =
      (deliveredStart.bind (prefixFold delivered [] ys)).bind (residual ys) := by
  exact prefixFold_relate
    (relate := fun visited law draws => law = draws.bind (residual visited)) ys initial
    (fun visited y remaining law draws path same => by
      rw [same, Measure.bind_assoc, transition visited y remaining path, Measure.bind_assoc])

end

end Probability.Measure.Kernel
