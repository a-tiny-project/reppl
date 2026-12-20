module

public import RePPL.Distributions.GaussianVector.Update
public import Probability.Measure.Kernel.FoldList
public import Probability.Measure.Kernel.Density.Basic
public import Probability.Measure.Kernel.Pi.Collapse
public import Probability.Measure.Integral.Density.Algebra
public import Probability.Measure.Integral.Density.AlmostEverywhere

@[expose] public section

/-! # The law a Gaussian statistic relates to

The statistic of the Gaussian family is a list of rows, each an intercept,
coefficients on the nodes before it, and a positive variance. Rows in any shape
draw what their canonical shape draws (`toNetwork_law`), so the law at a
statistic is the law of the rows' network.

A row draws one more node and appends it, and a block of rows draws its nodes
in turn (`restKernel`). An observation is a row with the value it was seen at;
its likelihood at the nodes is the row's density at that value. Each move sends
the law at a statistic to a weight times the law at the moved statistic:
appending a row or a block adds it to the rows with weight one (`relate_extend`,
`relate_entry`), and an observation collapses the rows with its evidence as the
weight (`relate_update`, by `Network.score_collapse`).

Every statistic is valid: rows of any shape have a law.
-/

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Distributions.GaussianVector.Law

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Carrier.Base
open RePPL.Distributions.GaussianVector.Update RePPL.Distributions.GaussianVector.Network RePPL.Distributions.GaussianVector.NetworkLaw
open RePPL.Distributions.Functions.List (reals)
open Surface.Derived.ListLaw (denoteEncode denoteDecode denoteDecode_encode)
open Probability Probability.Real Probability.Measure Probability.Measure.Real
open Probability.Real.Construction.Dedekind (add zero lt)
open Probability.Analysis.Gaussian (Row Network Observation appendLaw dot entry resize restKernel
  foldl_appendLaw restKernel_prefix restKernel_isProbability)

/-- A statistic's value: rows in any shape. -/
abbrev Rows : Type := List (RowTy.denote base)

/-- An observation's value: a row and the value it was seen at. -/
abbrev Seen : Type := ObservationTy.denote base

/-- The space the latent lives in. -/
abbrev Nodes : Space (List Carrier) := Space.list borel

/-! ### The law at a statistic -/

/-- The law of the rows' network. -/
noncomputable def relate (rows : Rows) : Measure Nodes := (toNetwork rows).law

theorem relate_eq (rows : Rows) :
    relate rows = (rows.map toRow).foldl appendLaw (Measure.dirac _ []) :=
  toNetwork_law rows

theorem relate_isProbability (rows : Rows) : Measure.IsProbability (relate rows) :=
  (toNetwork rows).law_isProbability

theorem relate_length (rows : Rows) :
    (relate rows).AE fun latent => latent.length = rows.length := by
  have null := (toNetwork rows).law_length_null
  rw [length_toNetwork] at null
  exact null

theorem relate_nil : relate [] = Measure.dirac _ [] := relate_eq []

/-! ### Draws -/

/-- Draw one node from a row and append it. -/
noncomputable def rowKernel (row : RowTy.denote base) : Kernel Nodes Nodes := restKernel [toRow row]

/-- Draw a block of rows in turn and append them. -/
noncomputable def blockKernel (rows : Rows) : Kernel Nodes Nodes := restKernel (rows.map toRow)

theorem relate_entry (rows block : Rows) :
    (relate rows).bind (blockKernel block) = relate (rows ++ block) := by
  rw [relate_eq, relate_eq, blockKernel, ← foldl_appendLaw, List.map_append, List.foldl_append]

theorem relate_extend (rows : Rows) (row : RowTy.denote base) :
    (relate rows).bind (rowKernel row) = relate (rows ++ [row]) :=
  relate_entry rows [row]

/-- The lists whose first entries are `front`. -/
def Starts (front : List Carrier) (values : List Carrier) : Prop := ∃ rest, values = front ++ rest

theorem starts_iff (front values : List Carrier) :
    Starts front values ↔
      front.length ≤ values.length ∧
        ∀ index, index < front.length → entry values index = entry front index := by
  constructor
  · rintro ⟨rest, rfl⟩
    refine ⟨by simp, fun index below => ?_⟩
    unfold entry
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left below]
  · rintro ⟨long, same⟩
    refine ⟨values.drop front.length, ?_⟩
    apply List.ext_getElem
    · simp only [List.length_append, List.length_drop]
      omega
    · intro index inValues inBoth
      by_cases below : index < front.length
      · rw [List.getElem_append_left below]
        have held := same index below
        unfold entry at held
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem inValues, List.getElem?_eq_getElem below] at held
        exact held
      · rw [List.getElem_append_right (Nat.le_of_not_lt below), List.getElem_drop]
        congr 1
        omega

/-- The coordinates below `count` agree with `front`'s. -/
theorem agree_measurable (front : List Carrier) :
    ∀ count : Nat,
      Nodes.Measurable fun values => ∀ index, index < count → entry values index = entry front index
  | 0 => by
      have whole : (fun values : List Carrier =>
            ∀ index, index < 0 → entry values index = entry front index) = Set.univ := by
        apply Set.ext
        intro values
        exact ⟨fun _ => trivial, fun _ index below => absurd below (Nat.not_lt_zero index)⟩
      rw [whole]
      exact Nodes.univ
  | count + 1 => by
      have split : (fun values : List Carrier =>
            ∀ index, index < count + 1 → entry values index = entry front index) =
          Set.inter (fun values => ∀ index, index < count → entry values index = entry front index)
            (fun values => entry values count = entry front count) := by
        apply Set.ext
        intro values
        constructor
        · intro all
          exact ⟨fun index below => all index (Nat.lt_succ_of_lt below),
            all count (Nat.lt_succ_self count)⟩
        · rintro ⟨below, last⟩ index inside
          rcases Nat.lt_succ_iff_lt_or_eq.mp inside with smaller | rfl
          · exact below index smaller
          · exact last
      rw [split]
      exact Nodes.inter (agree_measurable front count)
        (measurable_eq (Probability.Analysis.Gaussian.entry_measurable count)
          (MeasurableMap.constant _ borel (entry front count)))

theorem starts_measurable (front : List Carrier) : Nodes.Measurable (Starts front) := by
  have equal : Starts front =
      Set.inter (fun values : List Carrier => front.length ≤ values.length)
        (fun values => ∀ index, index < front.length → entry values index = entry front index) := by
    apply Set.ext
    intro values
    exact starts_iff front values
  rw [equal]
  exact Nodes.inter (ListSpace.length_measurable borel trivial)
    (agree_measurable front front.length)

/-- A block keeps the nodes it started from. -/
theorem blockKernel_starts (rows : Rows) (front : List Carrier) :
    (blockKernel rows front).AE (Starts front) := by
  have kept := restKernel_prefix (rows.map toRow) front []
  rw [List.append_nil] at kept
  rw [blockKernel, ← kept, Measure.ae_map_iff _ _ (starts_measurable front)]
  exact Measure.ae_of_forall fun values => ⟨values.drop front.length, rfl⟩

theorem rowKernel_starts (row : RowTy.denote base) (front : List Carrier) :
    (rowKernel row front).AE (Starts front) :=
  blockKernel_starts [row] front

/-! ### Observations -/

/-- The observation's density at the value it was seen at, given the nodes. -/
noncomputable def likelihood (seen : Seen) (latent : List Carrier) : ENNReal :=
  (toRow seen.1).pairDensity (latent, seen.2.val)

theorem likelihood_measurable (seen : Seen) : ENNRealMeasurable Nodes (likelihood seen) := by
  have pairing : MeasurableMap Nodes (Space.product Nodes borel)
      (fun latent => (latent, seen.2.val)) :=
    Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ borel seen.2.val)
  exact ENNRealMeasurable.comp (map := (toRow seen.1).pairDensity)
    (before := fun latent => (latent, seen.2.val)) (toRow seen.1).pairDensity_measurable pairing

/-- Weight each latent by the observation's likelihood. -/
noncomputable def observeKernel (seen : Seen) : Kernel Nodes Nodes :=
  (Kernel.deterministic (fun latent => latent) (MeasurableMap.identity Nodes)).withDensity
    (Kernel.IsSFinite.deterministic _ (MeasurableMap.identity Nodes))
    (fun latent _ => likelihood seen latent)
    ((likelihood_measurable seen).comp (Space.first_measurable _ _))

theorem observeKernel_apply (seen : Seen) (latent : List Carrier) :
    observeKernel seen latent =
      Measure.smul (likelihood seen latent) (Measure.dirac Nodes latent) := by
  rw [observeKernel, Kernel.withDensity_apply, Kernel.deterministic_apply,
    Measure.withDensity_const]
  exact MeasurableMap.identity Nodes

/-- The rows after an observation is seen. -/
noncomputable def collapse (rows : Rows) (seen : Seen) : Rows :=
  denoteDecode base RowTy
    ((collapseFn (c := [])).eval base collapseFn_pure () (denoteEncode base RowTy rows) seen)

/-- The observation's evidence. -/
noncomputable def evidence (rows : Rows) (seen : Seen) : NNReal :=
  UnaryOp.eval base (.widen (e := .nonneg) rfl)
    ((evidenceFn (c := [])).eval base evidenceFn_pure () (denoteEncode base RowTy rows) seen)

theorem collapse_rows (rows : Rows) (seen : Seen) :
    (collapse rows seen).map toRow =
      ((toNetwork rows).update (toObservation rows seen.1) seen.2.val).rows := by
  have updated := collapseFn_update (c := []) () collapseFn_pure (denoteEncode base RowTy rows) seen
  rwa [denoteDecode_encode] at updated

theorem length_collapse (rows : Rows) (seen : Seen) :
    (collapse rows seen).length = rows.length := by
  have lengths := congrArg List.length (collapse_rows rows seen)
  rw [List.length_map] at lengths
  rw [lengths]
  exact (Network.length_update _ _ _).trans (length_toNetwork rows)

theorem evidence_eq (rows : Rows) (seen : Seen) :
    ENNReal.finite (evidence rows seen) = (toObservation rows seen.1).evidence seen.2.val := by
  have read := evidenceFn_evidence (c := []) () evidenceFn_pure (denoteEncode base RowTy rows) seen
  rwa [denoteDecode_encode] at read

theorem evidence_ne_zero (rows : Rows) (seen : Seen) : evidence rows seen ≠ NNReal.zero := by
  intro vanished
  have positive := ((toObservation rows seen.1).evidence_positive_finite seen.2.val).1
  rw [← evidence_eq, vanished] at positive
  exact ENNReal.zero_lt_iff_ne_zero.mp positive rfl

/-- The collapsed rows are already a network's, so their law is that network's. -/
theorem relate_collapse (rows : Rows) (seen : Seen) :
    relate (collapse rows seen) =
      ((toNetwork rows).update (toObservation rows seen.1) seen.2.val).law := by
  have shaped : (toNetwork (collapse rows seen)).rows =
      ((toNetwork rows).update (toObservation rows seen.1) seen.2.val).rows := by
    change canonFrom 0 ((collapse rows seen).map toRow) = _
    rw [collapse_rows]
    apply canonFrom_of_triangular
    intro index row found
    exact (((toNetwork rows).update (toObservation rows seen.1) seen.2.val).triangular index row
        found).trans
      (Nat.zero_add index).symm
  unfold relate Network.law
  rw [shaped]

/-- Against nodes of the statistic's length, the observation's likelihood is
its network observation's. -/
theorem likelihood_eq (rows : Rows) (seen : Seen) {latent : List Carrier}
    (counted : latent.length = rows.length) :
    likelihood seen latent = (toObservation rows seen.1).likelihood latent seen.2.val := by
  unfold likelihood Row.pairDensity Observation.likelihood Row.mean
  change ENNReal.finite (Probability.Analysis.Gaussian.density
      (add seen.1.1.val (dot (reals seen.1.2.1) latent)) seen.1.2.2.val seen.2.val) =
    ENNReal.finite (Probability.Analysis.Gaussian.density
      (add seen.1.1.val (dot (resize rows.length (reals seen.1.2.1)) latent)) seen.1.2.2.val seen.2.val)
  rw [dot_resize _ counted]

theorem relate_update (rows : Rows) (seen : Seen) :
    (relate rows).bind (observeKernel seen) =
      Measure.smul (ENNReal.finite (evidence rows seen)) (relate (collapse rows seen)) := by
  rw [Measure.bind_scaled (relate rows) (likelihood_measurable seen)
      (laws := Kernel.deterministic (fun latent => latent) (MeasurableMap.identity Nodes))
      (observeKernel_apply seen),
    Measure.bind_deterministic, Measure.map_id]
  have agree : (relate rows).AEEq (likelihood seen)
      (fun latent => (toObservation rows seen.1).likelihood latent seen.2.val) :=
    (relate_length rows).mono fun latent counted => likelihood_eq rows seen counted
  rw [Measure.withDensity_congr_ae agree, relate, Network.score_collapse, evidence_eq,
    relate_collapse]

end RePPL.Inference.Marginal.Distributions.GaussianVector.Law
