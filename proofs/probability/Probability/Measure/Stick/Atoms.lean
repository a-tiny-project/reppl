module

public import Probability.Measure.Stick.History
public import Probability.Measure.Kernel.Pi.Law
public import Probability.Measure.Configuration.Shape
public import Probability.Measure.Kernel.Product.Transport
public import Probability.Measure.Kernel.Composition.Bind.Transport

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure.Stick

open Probability.Real Probability.Measure.Exchangeable.PitmanYor

universe u

variable {α : Type u} {space : Space α}

def readAtoms (keys : List Nat) (table : Nat → α) : List α := keys.map table

theorem readAtoms_measurable (keys : List Nat) :
    MeasurableMap (Space.pi fun _ : Nat => space) (Space.list space) (readAtoms keys) := by
  have equal : readAtoms (α := α) keys =
      fun table => List.ofFn (fun key : Fin keys.length => table keys[key.val]) := by
    funext table
    change keys.map table = List.ofFn (table ∘ (fun key : Fin keys.length => keys[key.val]))
    rw [← List.map_ofFn, List.ofFn_getElem]
  rw [equal]
  intro set measured
  exact (MeasurableMap.comp (ofFn_measurable space keys.length)
    (Space.pi_reindex (fun _ : Nat => space) fun key : Fin keys.length => keys[key.val])) measured

noncomputable def iidAtoms (table : Measure (Space.pi fun _ : Nat => space))
    (count : Nat) : Measure (Space.list space) :=
  (table.map (fun point (position : Fin count) => point position.val)
    (Space.pi_reindex (fun _ : Nat => space) Fin.val)).map List.ofFn
      (ofFn_measurable space count)

theorem iidAtoms_probability {table : Measure (Space.pi fun _ : Nat => space)}
    {base : Measure space} (product : Pi.IsProduct table (fun _ => base)) (count : Nat) :
    (iidAtoms table count).IsProbability :=
  (product.reindex (fun position : Fin count => position.val)
    (fun _ _ same => Fin.ext same)).probability.map List.ofFn (ofFn_measurable space count)

theorem iidAtoms_length {table : Measure (Space.pi fun _ : Nat => space)}
    {base : Measure space} (product : Pi.IsProduct table (fun _ => base)) (count : Nat) :
    iidAtoms table count (fun atoms => atoms.length = count) = ENNReal.one := by
  unfold iidAtoms
  have measurable : (Space.list space).Measurable (fun atoms => atoms.length = count) :=
    ListSpace.length_measurable space (set := fun length => length = count) trivial
  rw [Measure.map_apply _ _ _ measurable]
  have equal : Set.preimage (List.ofFn (n := count) (α := α))
      (fun atoms => atoms.length = count) = Set.univ := by
    apply Set.ext
    intro point
    simp [Set.preimage, List.length_ofFn, Set.univ]
  rw [equal]
  exact (product.reindex (fun position : Fin count => position.val)
    (fun _ _ same => Fin.ext same)).probability.univ_eq_one

theorem select_distinct {table : Measure (Space.pi fun _ : Nat => space)}
    {base : Measure space} (product : Pi.IsProduct table (fun _ => base))
    {keys : List Nat} (distinct : keys.Nodup) :
    table.map (readAtoms keys) (readAtoms_measurable keys) = iidAtoms table keys.length := by
  have injective : Function.Injective (fun key : Fin keys.length => keys[key.val]) := by
    intro first second same
    exact Fin.ext (distinct.getElem_inj.mp same)
  have equal := Pi.IsProduct.ext (product.reindex _ injective)
    (product.reindex (fun position : Fin keys.length => position.val) (fun _ _ same => Fin.ext same))
  unfold iidAtoms
  rw [← equal, Measure.map_comp]
  apply Measure.map_congr_function
  funext point
  change keys.map point = List.ofFn (point ∘ (fun key : Fin keys.length => keys[key.val]))
  rw [← List.map_ofFn, List.ofFn_getElem]

theorem firstUse_atoms {table : Measure (Space.pi fun _ : Nat => space)}
    {base : Measure space} (product : Pi.IsProduct table (fun _ => base)) (history : List Nat) :
    table.map (readAtoms (firstUse history)) (readAtoms_measurable _) =
      iidAtoms table (firstUse history).length :=
  select_distinct product (firstUse_nodup history)

noncomputable def scoredAtoms (table : Measure (Space.pi fun _ : Nat => space))
    (keys : List Nat) (score : List α → ENNReal) : Measure (Space.list space) :=
  (table.withDensity (fun point => score (readAtoms keys point))).map
    (readAtoms keys) (readAtoms_measurable keys)

theorem select_distinct_scored {table : Measure (Space.pi fun _ : Nat => space)}
    {base : Measure space} (product : Pi.IsProduct table (fun _ => base))
    {keys : List Nat} (distinct : keys.Nodup) {score : List α → ENNReal}
    (measurable : ENNRealMeasurable (Space.list space) score) :
    scoredAtoms table keys score = (iidAtoms table keys.length).withDensity score := by
  unfold scoredAtoms
  rw [Measure.map_withDensity _ _ _ measurable, select_distinct product distinct]

theorem firstUse_atoms_scored {table : Measure (Space.pi fun _ : Nat => space)}
    {base : Measure space} (product : Pi.IsProduct table (fun _ => base)) (history : List Nat)
    {score : List α → ENNReal} (measurable : ENNRealMeasurable (Space.list space) score) :
    scoredAtoms table (firstUse history) score =
      (iidAtoms table (firstUse history).length).withDensity score :=
  select_distinct_scored product (firstUse_nodup history) measurable

def replayAtoms (seating : List Nat) (fallback : α) (atoms : List α) : List α :=
  seating.map (fun label => atoms.getD label fallback)

theorem replay_firstUse (history : List Nat) (fallback : α) (table : Nat → α) :
    replayAtoms (canon history) fallback (readAtoms (firstUse history) table) =
      readAtoms history table := by
  unfold replayAtoms readAtoms canon
  rw [List.map_map]
  apply List.map_congr_left
  intro key member
  have included := (mem_firstUse history key).mpr member
  have below := List.idxOf_lt_length_of_mem included
  simp only [Function.comp_def, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem below, Option.map_some, Option.getD_some]
  rw [List.getElem_idxOf below]

theorem chronological_atoms_scored {table : Measure (Space.pi fun _ : Nat => space)}
    {base : Measure space} (product : Pi.IsProduct table (fun _ => base))
    (history : List Nat) (fallback : α) (likelihood : List α → ENNReal)
    (measurable : ENNRealMeasurable (Space.list space)
      (fun atoms => likelihood (replayAtoms (canon history) fallback atoms))) :
    (table.withDensity (fun point => likelihood (readAtoms history point))).map
        (readAtoms (firstUse history)) (readAtoms_measurable _) =
      (iidAtoms table (firstUse history).length).withDensity
        (fun atoms => likelihood (replayAtoms (canon history) fallback atoms)) := by
  have pointwise : (fun point => likelihood (readAtoms history point)) =
      (fun point => likelihood
        (replayAtoms (canon history) fallback (readAtoms (firstUse history) point))) := by
    funext point
    rw [replay_firstUse]
  rw [pointwise]
  exact firstUse_atoms_scored product history measurable

noncomputable def rawHistoryAtoms (table : Measure (Space.pi fun _ : Nat => space))
    (score : List Nat → List α → ENNReal) :
    Kernel (Space.discrete (List Nat))
      (Space.product (Space.discrete (List Nat)) (Space.list space)) where
  toFun := fun history => (scoredAtoms table (firstUse history) (score history)).map
    (fun atoms => (canon history, atoms))
    (Space.pair_measurable (MeasurableMap.constant _ _ _) (MeasurableMap.identity _))
  measurable := fun _ => ENNRealMeasurable.from_discrete _

noncomputable def iidHistoryAtoms (table : Measure (Space.pi fun _ : Nat => space))
    (score : List Nat → List α → ENNReal) :
    Kernel (Space.discrete (List Nat))
      (Space.product (Space.discrete (List Nat)) (Space.list space)) where
  toFun := fun history => ((iidAtoms table (firstUse history).length).withDensity (score history)).map
    (fun atoms => (canon history, atoms))
    (Space.pair_measurable (MeasurableMap.constant _ _ _) (MeasurableMap.identity _))
  measurable := fun _ => ENNRealMeasurable.from_discrete _

theorem histories_atoms_scored {table : Measure (Space.pi fun _ : Nat => space)}
    {base : Measure space} (product : Pi.IsProduct table (fun _ => base))
    (histories : Measure (Space.discrete (List Nat)))
    {score : List Nat → List α → ENNReal}
    (measurable : ∀ history, ENNRealMeasurable (Space.list space) (score history)) :
    histories.bind (rawHistoryAtoms table score) = histories.bind (iidHistoryAtoms table score) := by
  congr 1
  apply Kernel.ext
  intro history
  change (scoredAtoms table (firstUse history) (score history)).map _ _ = _
  rw [firstUse_atoms_scored product history (measurable history)]
  rfl

noncomputable def partitionAtoms (table : Measure (Space.pi fun _ : Nat => space))
    (score : List Nat → List α → ENNReal) :
    Kernel (Space.discrete (List Nat))
      (Space.product (Space.discrete (List Nat)) (Space.list space)) where
  toFun := fun seating => ((iidAtoms table (tables seating)).withDensity (score seating)).map
    (fun atoms => (seating, atoms))
    (Space.pair_measurable (MeasurableMap.constant _ _ _) (MeasurableMap.identity _))
  measurable := fun _ => ENNRealMeasurable.from_discrete _

theorem canonical_atoms_scored {table : Measure (Space.pi fun _ : Nat => space)}
    {base : Measure space} (product : Pi.IsProduct table (fun _ => base))
    (histories : Measure (Space.discrete (List Nat)))
    {score : List Nat → List α → ENNReal}
    (measurable : ∀ seating, ENNRealMeasurable (Space.list space) (score seating)) :
    histories.bind (rawHistoryAtoms table (fun history => score (canon history))) =
      (histories.map canon (MeasurableMap.from_discrete _ _)).bind
        (partitionAtoms table score) := by
  rw [histories_atoms_scored product histories (fun history => measurable (canon history)),
    Measure.bind_map]
  congr 1
  apply Kernel.ext
  intro history
  change ((iidAtoms table (firstUse history).length).withDensity (score (canon history))).map _ _ =
    ((iidAtoms table (tables (canon history))).withDensity (score (canon history))).map _ _
  rw [(canon_valid history).2]

end Probability.Measure.Stick
