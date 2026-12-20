module

public import Probability.Measure.Kernel.FoldList

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure.Kernel

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w} {space : Space α} {output : Space γ}

theorem foldList_map (step : β → Kernel space space) (move : β → Kernel output output)
    (reduce : α → γ) (reduceM : MeasurableMap space output reduce)
    (commute : ∀ row state, (step row state).map reduce reduceM = move row (reduce state))
    (rows : List β) (start : Measure space) :
    (start.bind (foldList step rows)).map reduce reduceM =
      (start.map reduce reduceM).bind (foldList move rows) := by
  exact (foldList_relate
    (relate := fun _ law image => image = law.map reduce reduceM)
    (model := step) (delivered := move) (modelStart := start)
    (deliveredStart := start.map reduce reduceM) rfl
    (fun _ row law image related => by
      rw [related, Measure.bind_map, Measure.map_bind]
      apply congrArg (Measure.bind law)
      exact Kernel.ext fun state => (commute row state).symm) rows).symm

end Probability.Measure.Kernel
