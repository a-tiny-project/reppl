module

public import Probability.Measure.Kernel.Pi.Law
public import Probability.Measure.Kernel.Product.Transport
public import Probability.Measure.Kernel.Piecewise.Countable
public import Probability.Measure.Space.Countable

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Probability.Stopping

open Probability.Measure Probability.Real

variable {α : Type} {space : Space α}

def prefixRead (count : Nat) (tape : Nat → α) : Fin count → α := fun index => tape index.val

def tailRead (count : Nat) (tape : Nat → α) : Nat → α := fun index => tape (count + index)

theorem prefixRead_measurable (count : Nat) :
    MeasurableMap (Space.pi fun _ : Nat => space) (Space.pi fun _ : Fin count => space)
      (prefixRead count) :=
  Space.pi_reindex (fun _ : Nat => space) (fun index : Fin count => index.val)

theorem tailRead_measurable (count : Nat) :
    MeasurableMap (Space.pi fun _ : Nat => space) (Space.pi fun _ : Nat => space)
      (tailRead count) :=
  Space.pi_reindex (fun _ : Nat => space) (fun index => count + index)

def splitIndex (count : Nat) : Sum (Fin count) Nat → Nat
  | .inl index => index.val
  | .inr index => count + index

theorem splitIndex_injective (count : Nat) : Function.Injective (splitIndex count) := by
  intro first second equal
  cases first with
  | inl first =>
      cases second with
      | inl second => exact congrArg Sum.inl (Fin.ext equal)
      | inr second => have bounded := first.isLt; simp only [splitIndex] at equal; omega
  | inr first =>
      cases second with
      | inl second => have bounded := second.isLt; simp only [splitIndex] at equal; omega
      | inr second => exact congrArg Sum.inr (Nat.add_left_cancel equal)

theorem merge_measurable (count : Nat) :
    MeasurableMap
      (Space.product (Space.pi fun _ : Fin count => space) (Space.pi fun _ : Nat => space))
      (Space.pi fun _ : Sum (Fin count) Nat => space) (fun pair => Sum.elim pair.1 pair.2) := by
  apply Space.pi_measurable
  intro index
  cases index with
  | inl index =>
      exact MeasurableMap.comp (Space.coordinate_measurable (fun _ : Fin count => space) index)
        (Space.first_measurable (Space.pi fun _ : Fin count => space)
          (Space.pi fun _ : Nat => space))
  | inr index =>
      exact MeasurableMap.comp (Space.coordinate_measurable (fun _ : Nat => space) index)
        (Space.second_measurable (Space.pi fun _ : Fin count => space)
          (Space.pi fun _ : Nat => space))

theorem split_measurable (count : Nat) :
    MeasurableMap (Space.pi fun _ : Sum (Fin count) Nat => space)
      (Space.product (Space.pi fun _ : Fin count => space) (Space.pi fun _ : Nat => space))
      (fun tape => ((fun index => tape (.inl index)), (fun index => tape (.inr index)))) :=
  Space.pair_measurable (Space.pi_reindex (fun _ : Sum (Fin count) Nat => space) Sum.inl)
    (Space.pi_reindex (fun _ : Sum (Fin count) Nat => space) Sum.inr)

theorem iid_prefix_tail (law : Measure (Space.pi fun _ : Nat => space)) (coordinate : Measure space)
    (iid : Pi.IsProduct law (fun _ => coordinate)) (count : Nat) :
    law.map (fun tape => (prefixRead count tape, tailRead count tape))
        (Space.pair_measurable (prefixRead_measurable count) (tailRead_measurable count)) =
      Measure.prod (law.map (prefixRead count) (prefixRead_measurable count)) law
        (Measure.SigmaFinite.ofFinite iid.probability.to_finite).toSFinite := by
  let left := law.map (prefixRead count) (prefixRead_measurable count)
  let right := law.map (tailRead count) (tailRead_measurable count)
  have leftProduct : Pi.IsProduct left (fun _ => coordinate) :=
    iid.reindex (fun index : Fin count => index.val) (fun _ _ equal => Fin.ext equal)
  have rightProduct : Pi.IsProduct right (fun _ => coordinate) :=
    iid.reindex (fun index => count + index) (fun _ _ equal => Nat.add_left_cancel equal)
  have reindexed := iid.reindex (splitIndex count) (splitIndex_injective count)
  have assembled := leftProduct.sum rightProduct (merge_measurable count)
  have homogeneous :=
    assembled.congr_laws (other := fun _ => coordinate) (fun index => by cases index <;> rfl)
  have same := reindexed.ext homogeneous
  have observed := congrArg (fun measure => measure.map _ (split_measurable count)) same
  rw [Measure.map_comp, Measure.map_comp] at observed
  change law.map (fun tape => (prefixRead count tape, tailRead count tape)) _ =
    (Measure.prod left right _).map (fun pair => pair) _ at observed
  rw [Measure.map_id] at observed
  have tailSame : right = law := rightProduct.ext iid
  exact observed.trans (Measure.prod_congr_right left _ _ tailSame)

variable {Ω I : Type} {source : Space Ω} {information : Space I}

def prefixInformation (initial : Ω → I) (unread : Ω → Nat → α) (count : Nat) : Space Ω :=
  Space.comap (fun sample => (initial sample, prefixRead count (unread sample)))
    (Space.product information (Space.pi fun _ : Fin count => space))

def StoppingCount (initial : Ω → I) (unread : Ω → Nat → α) (count : Ω → Nat) : Prop :=
  ∀ n,
    (prefixInformation (information := information) (space := space) initial unread n).Measurable
      (fun sample => count sample = n)

def StoppedEvent (initial : Ω → I) (unread : Ω → Nat → α) (count : Ω → Nat) (event : Set Ω) :
    Prop :=
  ∀ n,
    (prefixInformation (information := information) (space := space) initial unread n).Measurable
      (fun sample => event sample ∧ count sample = n)

theorem initial_prefix_tail (measure : Measure source) (initialLaw : Measure information)
    (law : Measure (Space.pi fun _ : Nat => space)) (coordinate : Measure space)
    (iid : Pi.IsProduct law (fun _ => coordinate)) (initial : Ω → I) (unread : Ω → Nat → α)
    (initialMeasurable : MeasurableMap source information initial)
    (unreadMeasurable : MeasurableMap source (Space.pi fun _ : Nat => space) unread)
    (origin : measure.map (fun sample => (initial sample, unread sample))
        (Space.pair_measurable initialMeasurable unreadMeasurable) =
      Measure.prod initialLaw law
        (Measure.SigmaFinite.ofFinite iid.probability.to_finite).toSFinite)
    (n : Nat) :
    measure.map
        (fun sample => ((initial sample, prefixRead n (unread sample)), tailRead n (unread sample)))
        (Space.pair_measurable
          (Space.pair_measurable initialMeasurable
            (MeasurableMap.comp (prefixRead_measurable n) unreadMeasurable))
          (MeasurableMap.comp (tailRead_measurable n) unreadMeasurable)) =
      Measure.prod
        (Measure.prod initialLaw (law.map (prefixRead n) (prefixRead_measurable n))
          (Measure.SigmaFinite.ofFinite
            (iid.probability.to_finite.map _ (prefixRead_measurable n))).toSFinite)
        law (Measure.SigmaFinite.ofFinite iid.probability.to_finite).toSFinite := by
  let split := fun tape : Nat → α => (prefixRead n tape, tailRead n tape)
  have splitMeasurable : MeasurableMap (Space.pi fun _ : Nat => space)
      (Space.product (Space.pi fun _ : Fin n => space) (Space.pi fun _ : Nat => space)) split :=
    Space.pair_measurable (prefixRead_measurable n) (tailRead_measurable n)
  have first := congrArg
    (fun measure =>
      measure.map (fun pair => (pair.1, split pair.2))
        (Space.product_map (MeasurableMap.identity information) splitMeasurable))
    origin
  rw [Measure.map_comp] at first
  let prefixFinite :=
    (Measure.SigmaFinite.ofFinite
      (iid.probability.to_finite.map _ (prefixRead_measurable n))).toSFinite
  let tapeFinite := (Measure.SigmaFinite.ofFinite iid.probability.to_finite).toSFinite
  rw [← Measure.prod_map_right initialLaw law tapeFinite split splitMeasurable] at first
  have substituted := first.trans (Measure.prod_congr_right initialLaw _
    (prefixFinite.prod tapeFinite) (iid_prefix_tail law coordinate iid n))
  have second := congrArg
    (fun measure =>
      measure.map (fun pair => ((pair.1, pair.2.1), pair.2.2))
        (Space.unassociate_measurable information (Space.pi fun _ : Fin n => space)
          (Space.pi fun _ : Nat => space)))
    substituted
  rw [Measure.map_comp] at second
  exact second.trans (Measure.prod_associate initialLaw
    (law.map (prefixRead n) (prefixRead_measurable n)) law _ _).symm

theorem prefix_tail_factor (measure : Measure source) (initialLaw : Measure information)
    (law : Measure (Space.pi fun _ : Nat => space)) (coordinate : Measure space)
    (iid : Pi.IsProduct law (fun _ => coordinate)) (initial : Ω → I) (unread : Ω → Nat → α)
    (initialMeasurable : MeasurableMap source information initial)
    (unreadMeasurable : MeasurableMap source (Space.pi fun _ : Nat => space) unread)
    (origin : measure.map (fun sample => (initial sample, unread sample))
        (Space.pair_measurable initialMeasurable unreadMeasurable) =
      Measure.prod initialLaw law
        (Measure.SigmaFinite.ofFinite iid.probability.to_finite).toSFinite)
    (n : Nat) (event : Set Ω)
    (eventMeasurable :
      (prefixInformation (information := information) (space := space) initial unread n).Measurable
        event)
    (future : Set (Nat → α))
    (futureMeasurable : (Space.pi fun _ : Nat => space).Measurable future) :
    measure (fun sample => event sample ∧ future (tailRead n (unread sample))) =
      ENNReal.mul (measure event) (law future) := by
  obtain ⟨region, regionMeasurable, eventEqual⟩ :=
    (Space.comap_measurable_iff _ _ event).mp eventMeasurable
  have joint := initial_prefix_tail measure initialLaw law coordinate iid initial unread
    initialMeasurable unreadMeasurable origin n
  have rectangle := congrArg (fun measure => measure (Set.product region future)) joint
  rw [Measure.map_apply _ _ _ (Space.product_set_measurable _ _ regionMeasurable futureMeasurable),
    Measure.prod_apply_product _ _ _ regionMeasurable futureMeasurable] at rectangle
  have marginal := congrArg (fun measure => measure (Set.product region Set.univ)) joint
  rw [Measure.map_apply _ _ _ (Space.product_set_measurable _ _ regionMeasurable (Space.pi _).univ),
    Measure.prod_apply_product _ _ _ regionMeasurable (Space.pi _).univ,
    iid.probability.univ_eq_one, ENNReal.mul_one] at marginal
  have regionEqual : Set.preimage
        (fun sample => ((initial sample, prefixRead n (unread sample)), tailRead n (unread sample)))
        (Set.product region Set.univ) =
      Set.preimage (fun sample => (initial sample, prefixRead n (unread sample))) region := by
    apply Set.ext
    intro sample
    exact ⟨fun member => member.1, fun member => ⟨member, trivial⟩⟩
  rw [regionEqual] at marginal
  rw [eventEqual]
  exact rectangle.trans (congrArg (fun mass => ENNReal.mul mass (law future)) marginal.symm)

theorem prefixInformation_measurable (initial : Ω → I) (unread : Ω → Nat → α)
    (initialMeasurable : MeasurableMap source information initial)
    (unreadMeasurable : MeasurableMap source (Space.pi fun _ : Nat => space) unread) (n : Nat)
    {event : Set Ω}
    (measurable :
      (prefixInformation (information := information) (space := space) initial unread n).Measurable
        event) : source.Measurable event :=
  Space.comap_minimal
    (Space.pair_measurable initialMeasurable
      (MeasurableMap.comp (prefixRead_measurable n) unreadMeasurable))
    measurable

theorem stoppedTail_measurable (initial : Ω → I) (unread : Ω → Nat → α) (count : Ω → Nat)
    (initialMeasurable : MeasurableMap source information initial)
    (unreadMeasurable : MeasurableMap source (Space.pi fun _ : Nat => space) unread)
    (stopping : StoppingCount (information := information) (space := space) initial unread count) :
    MeasurableMap source (Space.pi fun _ : Nat => space)
      (fun sample => tailRead (count sample) (unread sample)) :=
  MeasurableMap.countable_piecewise
    (fun n =>
      prefixInformation_measurable initial unread initialMeasurable unreadMeasurable n (stopping n))
    (fun n => MeasurableMap.comp (tailRead_measurable n) unreadMeasurable)

theorem count_cells_cover (count : Ω → Nat) (event : Set Ω) :
    Set.iUnion (fun n sample => event sample ∧ count sample = n) = event := by
  apply Set.ext
  intro sample
  exact ⟨fun ⟨_, member, _⟩ => member, fun member => ⟨count sample, member, rfl⟩⟩

theorem count_cells_disjoint (count : Ω → Nat) (event : Set Ω) :
    Set.PairwiseDisjoint (fun n sample => event sample ∧ count sample = n) := by
  intro first second different sample left right
  exact different (left.2.symm.trans right.2)

theorem stopping_tail_factor (measure : Measure source) (initialLaw : Measure information)
    (law : Measure (Space.pi fun _ : Nat => space)) (coordinate : Measure space)
    (iid : Pi.IsProduct law (fun _ => coordinate)) (initial : Ω → I) (unread : Ω → Nat → α)
    (count : Ω → Nat) (initialMeasurable : MeasurableMap source information initial)
    (unreadMeasurable : MeasurableMap source (Space.pi fun _ : Nat => space) unread)
    (origin : measure.map (fun sample => (initial sample, unread sample))
        (Space.pair_measurable initialMeasurable unreadMeasurable) =
      Measure.prod initialLaw law
        (Measure.SigmaFinite.ofFinite iid.probability.to_finite).toSFinite)
    (event : Set Ω)
    (stopped : StoppedEvent (information := information) (space := space) initial unread count
      event)
    (future : Set (Nat → α))
    (futureMeasurable : (Space.pi fun _ : Nat => space).Measurable future) :
    measure (fun sample => event sample ∧ future (tailRead (count sample) (unread sample))) =
      ENNReal.mul (measure event) (law future) := by
  let cells := fun n sample => event sample ∧ count sample = n
  let pieces := fun n sample => cells n sample ∧ future (tailRead n (unread sample))
  have cellsMeasurable : ∀ n, source.Measurable (cells n) := fun n =>
    prefixInformation_measurable initial unread initialMeasurable unreadMeasurable n (stopped n)
  have piecesMeasurable : ∀ n, source.Measurable (pieces n) := fun n =>
    source.inter (cellsMeasurable n)
      ((MeasurableMap.comp (tailRead_measurable n) unreadMeasurable) futureMeasurable)
  have piecesDisjoint : Set.PairwiseDisjoint pieces := by
    intro first second different sample left right
    exact count_cells_disjoint count event first second different left.1 right.1
  have union : Set.iUnion pieces =
      (fun sample => event sample ∧ future (tailRead (count sample) (unread sample))) := by
    apply Set.ext
    intro sample
    constructor
    · rintro ⟨n, ⟨inside, equal⟩, tail⟩
      exact ⟨inside, equal.symm ▸ tail⟩
    · rintro ⟨inside, tail⟩
      exact ⟨count sample, ⟨inside, rfl⟩, tail⟩
  rw [← union, measure.iUnion_disjoint pieces piecesMeasurable piecesDisjoint]
  calc
    ENNReal.tsum (fun n => measure (pieces n)) =
      ENNReal.tsum (fun n => ENNReal.mul (measure (cells n)) (law future)) := by
      apply ENNReal.tsum_congr
      intro n
      exact prefix_tail_factor measure initialLaw law coordinate iid initial unread
        initialMeasurable unreadMeasurable origin n (cells n) (stopped n) future futureMeasurable
    _ = ENNReal.mul (law future) (ENNReal.tsum (fun n => measure (cells n))) := by
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_congr
      intro n
      exact ENNReal.mul_comm _ _
    _ = ENNReal.mul (measure event) (law future) := by
      rw [← measure.iUnion_disjoint cells cellsMeasurable (count_cells_disjoint count event),
        count_cells_cover, ENNReal.mul_comm]

theorem stopping_tail_law (measure : Measure source) (probability : measure.IsProbability)
    (initialLaw : Measure information) (law : Measure (Space.pi fun _ : Nat => space))
    (coordinate : Measure space) (iid : Pi.IsProduct law (fun _ => coordinate)) (initial : Ω → I)
    (unread : Ω → Nat → α) (count : Ω → Nat)
    (initialMeasurable : MeasurableMap source information initial)
    (unreadMeasurable : MeasurableMap source (Space.pi fun _ : Nat => space) unread)
    (origin : measure.map (fun sample => (initial sample, unread sample))
        (Space.pair_measurable initialMeasurable unreadMeasurable) =
      Measure.prod initialLaw law
        (Measure.SigmaFinite.ofFinite iid.probability.to_finite).toSFinite)
    (stopping : StoppingCount (information := information) (space := space) initial unread count) :
    measure.map (fun sample => tailRead (count sample) (unread sample))
        (stoppedTail_measurable initial unread count initialMeasurable unreadMeasurable stopping) =
      law := by
  apply Measure.ext
  intro region measurable
  rw [Measure.map_apply _ _ _ measurable]
  have stopped : StoppedEvent (information := information) (space := space) initial unread count
      Set.univ := fun n =>
        (prefixInformation initial unread n).inter (prefixInformation initial unread n).univ
          (stopping n)
  have result := stopping_tail_factor measure initialLaw law coordinate iid initial unread count
    initialMeasurable unreadMeasurable origin Set.univ stopped region measurable
  rw [probability.univ_eq_one, ENNReal.one_mul] at result
  have equal : (fun sample => Set.univ sample ∧ region (tailRead (count sample) (unread sample))) =
      Set.preimage (fun sample => tailRead (count sample) (unread sample)) region := by
    apply Set.ext
    intro sample
    exact ⟨fun member => member.2, fun member => ⟨trivial, member⟩⟩
  rw [equal] at result
  exact result

def unreadAt (tape : Ω → Nat → α) (cursor : Ω → Nat) (sample : Ω) (index : Nat) : α :=
  tape sample (cursor sample + index)

theorem prefixInformation_mono (initial : Ω → I) (unread : Ω → Nat → α) {first second : Nat}
    (ordered : first ≤ second) {event : Set Ω}
    (measured :
      (prefixInformation (information := information) (space := space) initial unread
          first).Measurable
        event) :
    (prefixInformation (information := information) (space := space) initial unread
        second).Measurable
      event := by
  let truncate : Fin first → Fin second := fun index =>
    ⟨index.val, Nat.lt_of_lt_of_le index.isLt ordered⟩
  have truncation : MeasurableMap (Space.product information (Space.pi fun _ : Fin second => space))
      (Space.product information (Space.pi fun _ : Fin first => space))
      (fun pair => (pair.1, fun index => pair.2 (truncate index))) :=
    Space.product_map (MeasurableMap.identity information)
      (Space.pi_reindex (fun _ : Fin second => space) truncate)
  exact Space.comap_minimal
    (MeasurableMap.comp truncation
      (Space.comap_map (fun sample => (initial sample, prefixRead second (unread sample)))
        (Space.product information (Space.pi fun _ : Fin second => space))))
    measured

theorem stopping_le_measurable (initial : Ω → I) (unread : Ω → Nat → α) (count : Ω → Nat)
    (stopping : StoppingCount (information := information) (space := space) initial unread count)
    (n : Nat) :
    (prefixInformation (information := information) (space := space) initial unread n).Measurable
      (fun sample => count sample ≤ n) := by
  classical
  let pieces := fun k sample => if k ≤ n then count sample = k else False
  have measured : ∀ k, (prefixInformation (information := information) (space := space) initial unread n).Measurable (pieces k) := by
    intro k
    by_cases ordered : k ≤ n
    · simp only [pieces, ite_eq_left ordered]
      exact prefixInformation_mono initial unread ordered (stopping k)
    · simp only [pieces, ite_eq_right ordered]
      exact (prefixInformation initial unread n).empty
  have equal : Set.iUnion pieces = (fun sample => count sample ≤ n) := by
    apply Set.ext
    intro sample
    constructor
    · rintro ⟨k, inside⟩
      by_cases ordered : k ≤ n
      · simp only [pieces, ite_eq_left ordered] at inside
        exact inside ▸ ordered
      · simp only [pieces, ite_eq_right ordered] at inside
    · intro ordered
      refine ⟨count sample, ?_⟩
      simp only [pieces, ite_eq_left ordered]
  rw [← equal]
  exact (prefixInformation initial unread n).iUnion measured

noncomputable def stoppedTailKernel (initial : Ω → I) (unread : Ω → Nat → α) (count : Ω → Nat)
    (initialMeasurable : MeasurableMap source information initial)
    (unreadMeasurable : MeasurableMap source (Space.pi fun _ : Nat => space) unread)
    (stopping : StoppingCount (information := information) (space := space) initial unread count) :
    Kernel source (Space.pi fun _ : Nat => space) :=
  Kernel.countablePiecewise count
    (fun n =>
      prefixInformation_measurable initial unread initialMeasurable unreadMeasurable n (stopping n))
    (fun n =>
      Kernel.deterministic (fun sample => tailRead n (unread sample))
        (MeasurableMap.comp (tailRead_measurable n) unreadMeasurable))

theorem random_cursor_tail_law (measure : Measure source) (probability : measure.IsProbability)
    (initialLaw : Measure information) (law : Measure (Space.pi fun _ : Nat => space))
    (coordinate : Measure space) (iid : Pi.IsProduct law (fun _ => coordinate)) (initial : Ω → I)
    (cursor : I → Nat) (tape : Ω → Nat → α) (count : Ω → Nat)
    (initialMeasurable : MeasurableMap source information initial)
    (unreadMeasurable : MeasurableMap source (Space.pi fun _ : Nat => space)
      (unreadAt tape (fun sample => cursor (initial sample))))
    (origin : measure.map
        (fun sample =>
          (initial sample, unreadAt tape (fun sample => cursor (initial sample)) sample))
        (Space.pair_measurable initialMeasurable unreadMeasurable) =
      Measure.prod initialLaw law
        (Measure.SigmaFinite.ofFinite iid.probability.to_finite).toSFinite)
    (stopping : StoppingCount (information := information) (space := space) initial
      (unreadAt tape (fun sample => cursor (initial sample))) count) :
    measure.map
        (fun sample =>
          tailRead (count sample) (unreadAt tape (fun sample => cursor (initial sample)) sample))
        (stoppedTail_measurable initial _ count initialMeasurable unreadMeasurable stopping) =
      law :=
  stopping_tail_law measure probability initialLaw law coordinate iid initial _ count
    initialMeasurable unreadMeasurable origin stopping

end RePPL.Execution.Probability.Stopping
