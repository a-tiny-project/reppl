module

public import Probability.Measure.Exchangeable.Franchise
public import Probability.Measure.Exchangeable.DirichletCategorical
public import Probability.Measure.Real.Dilation
public import Probability.Measure.Kernel.Piecewise
import Probability.Measure.Integral.Density.AlmostEverywhere
import Probability.Measure.Integral.Density.Change
import Probability.Measure.Integral.Density.Dirac
import Probability.Measure.AlmostEverywhere.Transport
import Probability.Real.Grind

set_option autoImplicit false

/-!
# The franchise of a hierarchy of Dirichlet cells

Each key holds a vector of probabilities. A pinned key holds a fixed vector. A
root's vector is Dirichlet around a fixed point of the open simplex, and any
other key's is Dirichlet around its parent's vector, each with the key's own
scale. An observation of a category at a key scores that key's vector by the
category's probability.

Entries are held through a `Coding`: a measurable way to store a point of the
open simplex and read it back. The identity is one coding, and a tensor of
positive reals is another.

A store counts, at each key, the observations of each category seated there.
The cell at a store and a key is the Dirichlet law whose concentration is the
key's scale times what the cell reads, plus the key's counts
(`concentration`), or the point mass at a pinned key's value.
Dirichlet–categorical conjugacy (`Dirichlet.step`) is the cell's identity: with
`m` observations of the category among `n` seated at the key, and scale `a`,
the observation stays with mass `m/(n + a)` and rises with mass `a/(n + a)`
times the category's probability in what the cell reads. At a pinned key it
never stays, and it rises with mass one to the pinned value's probability
(`step`). So `dirichlet` is a `Franchise`, and the general absorption and
predictive theorems apply to it (`predictive`).

The identity needs what a cell reads to be a point of the open simplex. Every
entry of the table is one almost surely (`entry_open`), by induction up the
parents.
-/

namespace Probability.Measure.Exchangeable.Franchise.Dirichlet

public section

noncomputable section

open Probability.Real Probability.Measure.Real Probability.Real.Construction.Dedekind
open Probability.Analysis Probability.Measure.Kernel Probability.Measure.Kernel.Residual

universe u v w x

variable {α : Type u} {κ : Type v} {β : Type w} {ι : Type x} {source : Space α}
  {keySpace : Space κ} {target : Space β} {dimension : Nat}

/-- A point of the open simplex: positive coordinates that sum to one. -/
@[expose] def Open (point : Fin (dimension + 1) → Carrier) : Prop :=
  (∀ index, lt zero (point index)) ∧ additiveLaws.finSum (dimension + 1) point = one

theorem open_measurable :
    (Space.pi fun _ : Fin (dimension + 1) => borel).Measurable (Open (dimension := dimension)) :=
  Space.inter _ (positive_measurable (dimension + 1))
    (measurable_eq (finSum_measurable (dimension + 1)) (MeasurableMap.constant _ borel one))

/-- How a table's entries hold points of the open simplex: a point is stored
and read back unchanged. -/
structure Coding (dimension : Nat) (target : Space β) where
  encode : (Fin (dimension + 1) → Carrier) → β
  encodeMeasurable : MeasurableMap (Space.pi fun _ : Fin (dimension + 1) => borel) target encode
  lanes : β → Fin (dimension + 1) → Carrier
  lanesMeasurable : MeasurableMap target (Space.pi fun _ : Fin (dimension + 1) => borel) lanes
  lanes_encode : ∀ point, Open point → lanes (encode point) = point

/-- Entries that are the points themselves. -/
@[expose] def Coding.identity (dimension : Nat) :
    Coding dimension (Space.pi fun _ : Fin (dimension + 1) => borel) where
  encode := fun point => point
  encodeMeasurable := MeasurableMap.identity _
  lanes := fun point => point
  lanesMeasurable := MeasurableMap.identity _
  lanes_encode := fun _ _ => rfl

variable (coding : Coding dimension target)

/-- An entry scored by the probability it gives a category. -/
@[expose] def score (observed : Fin (dimension + 1)) (entry : β) : ENNReal :=
  ENNReal.ofReal (coding.lanes entry observed)

theorem score_measurable (observed : Fin (dimension + 1)) :
    ENNRealMeasurable target (score coding observed) :=
  (ofReal_measurable.comp
    (Space.coordinate_measurable (fun _ : Fin (dimension + 1) => borel) observed)).comp
      coding.lanesMeasurable

theorem lanesOpen_measurable : target.Measurable (fun entry => Open (coding.lanes entry)) :=
  coding.lanesMeasurable open_measurable

/-- What a key's cell reads in a lower table: the root's point, or the parent's
entry. A hidden parent reads as the root's point stored and read back. -/
@[expose] def center (root : Fin (dimension + 1) → Carrier) (parent : Option κ)
    (lower : Masked κ β) : Fin (dimension + 1) → Carrier :=
  match parent with
  | none => root
  | some above =>
      coding.lanes (Sum.elim (fun _ => coding.encode root) (fun value => value) (lower above))

theorem center_measurable (root : Fin (dimension + 1) → Carrier) (parent : Option κ) :
    MeasurableMap (maskedSpace κ target) (Space.pi fun _ : Fin (dimension + 1) => borel)
      (center coding root parent) := by
  cases parent with
  | none => exact MeasurableMap.constant _ _ root
  | some above =>
      exact MeasurableMap.comp coding.lanesMeasurable
        (elim_measurable
          (Space.coordinate_measurable (fun _ : κ => Space.sum (Space.discrete Unit) target) above)
          (MeasurableMap.constant _ _ (coding.encode root)))

/-- A lower table shows what a key's cell reads as this point. -/
@[expose] def Reads (root : Fin (dimension + 1) → Carrier) (parent : Option κ)
    (lower : Masked κ β) (point : Fin (dimension + 1) → Carrier) : Prop :=
  match parent with
  | none => root = point
  | some above => ∃ entry, lower above = Sum.inr entry ∧ coding.lanes entry = point

variable {coding}

theorem center_of_reads {root : Fin (dimension + 1) → Carrier} {parent : Option κ}
    {lower : Masked κ β} {point : Fin (dimension + 1) → Carrier}
    (reads : Reads coding root parent lower point) : center coding root parent lower = point := by
  cases parent with
  | none => exact reads
  | some above =>
      obtain ⟨entry, shown, read⟩ := reads
      show coding.lanes (Sum.elim (fun _ => coding.encode root) (fun value => value)
        (lower above)) = point
      rw [shown]
      exact read

theorem parentScore_of_reads {root : Fin (dimension + 1) → Carrier} {parent : Option κ}
    {lower : Masked κ β} {point : Fin (dimension + 1) → Carrier}
    (reads : Reads coding root parent lower point) (observed : Fin (dimension + 1)) :
    parentScore (score coding observed) (ENNReal.ofReal (root observed)) parent lower =
      ENNReal.ofReal (point observed) := by
  cases parent with
  | none =>
      exact congrArg (fun entry : Fin (dimension + 1) → Carrier => ENNReal.ofReal (entry observed))
        reads
  | some above =>
      obtain ⟨entry, shown, read⟩ := reads
      show Sum.elim (fun _ => ENNReal.zero) (score coding observed) (lower above) = _
      rw [shown]
      exact congrArg (fun entry : Fin (dimension + 1) → Carrier => ENNReal.ofReal (entry observed))
        read

variable (coding)

/-- The number of observations seated at a key. -/
@[expose] def customers (counts : Fin (dimension + 1) → Nat) : Carrier :=
  additiveLaws.finSum (dimension + 1) fun index => selection.ofRat (counts index : Rat)

theorem customers_nonnegative (counts : Fin (dimension + 1) → Nat) :
    le zero (customers counts) :=
  finSum_nonnegative (dimension + 1) _ fun index => ofRat_nat_nonnegative (counts index)

/-- The concentration of the cell at a key: its scale times what it reads, plus
its counts. -/
@[expose] def concentration (scale : κ → Carrier) (root : Fin (dimension + 1) → Carrier)
    (parent : κ → Option κ) (store : κ → Fin (dimension + 1) → Nat)
    (point : κ × Masked κ β × α) : Fin (dimension + 1) → Carrier :=
  posteriorConcentration
    (scalePi (dimension + 1) (scale point.1) (center coding root (parent point.1) point.2.1))
    (store point.1)

theorem concentration_measurable (keyed : Keyed keySpace) (scale : κ → Carrier)
    (root : Fin (dimension + 1) → Carrier) (parent : κ → Option κ)
    (store : κ → Fin (dimension + 1) → Nat) :
    MeasurableMap (RecSource keySpace source target)
      (Space.pi fun _ : Fin (dimension + 1) => borel)
      (concentration coding scale root parent store) :=
  keyed.cases_measurable (keyOf := Prod.fst) (Space.first_measurable _ _)
    (family := fun key (point : κ × Masked κ β × α) =>
      posteriorConcentration
        (scalePi (dimension + 1) (scale key) (center coding root (parent key) point.2.1))
        (store key))
    (fun key => Space.pi_measurable fun index =>
      measurable_add
        (measurable_mul (MeasurableMap.constant _ borel (scale key))
          (MeasurableMap.comp
            (Space.coordinate_measurable (fun _ : Fin (dimension + 1) => borel) index)
            (MeasurableMap.comp (center_measurable coding root (parent key))
              (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _)))))
        (MeasurableMap.constant _ borel (selection.ofRat (store key index : Rat))))

/-- The value a pinned key holds, and the root's stored point at any other. -/
@[expose] def pinnedValue (root : Fin (dimension + 1) → Carrier) (pinned : κ → Option β)
    (key : κ) : β :=
  (pinned key).getD (coding.encode root)

/-- The cell inputs at pinned keys. -/
@[expose] def pinnedRegion (pinned : κ → Option β) : Set (κ × Masked κ β × α) :=
  fun point => (pinned point.1).isSome = true

theorem pinnedRegion_measurable (keyed : Keyed keySpace) (pinned : κ → Option β) :
    (RecSource keySpace source target).Measurable (pinnedRegion (α := α) pinned) :=
  (keyed.cases_measurable (range := Space.discrete Bool) (keyOf := Prod.fst)
    (Space.first_measurable _ _)
    (family := fun key (_ : κ × Masked κ β × α) => (pinned key).isSome)
    (fun _ => MeasurableMap.constant _ _ _)) (Space.discrete_measurable (fun flag => flag = true))

theorem pinnedValue_measurable (keyed : Keyed keySpace) (root : Fin (dimension + 1) → Carrier)
    (pinned : κ → Option β) :
    MeasurableMap (RecSource keySpace source target) target
      (fun point : κ × Masked κ β × α => pinnedValue coding root pinned point.1) :=
  keyed.cases_measurable (keyOf := Prod.fst) (Space.first_measurable _ _)
    (family := fun key (_ : κ × Masked κ β × α) => pinnedValue coding root pinned key)
    (fun _ => MeasurableMap.constant _ _ _)

/-- The cell at a store: the point mass at a pinned key's value, and otherwise
the Dirichlet law at the key's concentration, stored. -/
@[expose] def cell (source : Space α) (keyed : Keyed keySpace) (scale : κ → Carrier)
    (root : Fin (dimension + 1) → Carrier) (parent : κ → Option κ) (pinned : κ → Option β)
    (store : κ → Fin (dimension + 1) → Nat) : Kernel (RecSource keySpace source target) target :=
  Kernel.piecewise (pinnedRegion pinned) (pinnedRegion_measurable keyed pinned)
    (Kernel.deterministic (fun point : κ × Masked κ β × α => pinnedValue coding root pinned point.1)
      (pinnedValue_measurable coding keyed root pinned))
    (((Dirichlet.kernel dimension).precomp (concentration coding scale root parent store)
      (concentration_measurable coding keyed scale root parent store)).map
        coding.encode coding.encodeMeasurable)

theorem cell_pinned (keyed : Keyed keySpace) (scale : κ → Carrier)
    (root : Fin (dimension + 1) → Carrier) (parent : κ → Option κ) {pinned : κ → Option β}
    (store : κ → Fin (dimension + 1) → Nat) {key : κ} (lower : Masked κ β) (input : α) {value : β}
    (found : pinned key = some value) :
    cell coding source keyed scale root parent pinned store (key, lower, input) =
      Measure.dirac target value :=
  (Kernel.piecewise_apply_of_mem (pinnedRegion pinned) _ _ _ (key, lower, input)
    (congrArg Option.isSome found)).trans
    (congrArg (fun held : Option β => Measure.dirac target (held.getD (coding.encode root))) found)

theorem cell_free (keyed : Keyed keySpace) (scale : κ → Carrier)
    (root : Fin (dimension + 1) → Carrier) (parent : κ → Option κ) {pinned : κ → Option β}
    (store : κ → Fin (dimension + 1) → Nat) {key : κ} (lower : Masked κ β) (input : α)
    (found : pinned key = none) :
    cell coding source keyed scale root parent pinned store (key, lower, input) =
      (Dirichlet.law (concentration coding scale root parent store (key, lower, input))).map
        coding.encode coding.encodeMeasurable :=
  Kernel.piecewise_apply_of_not_mem (pinnedRegion pinned) _ _ _ (key, lower, input) fun member =>
    Bool.false_ne_true ((congrArg Option.isSome found).symm.trans member)

/-- The store with one more observation of a category seated at a key. -/
@[expose] def seat (observed : Fin (dimension + 1)) (key : κ)
    (store : κ → Fin (dimension + 1) → Nat) : κ → Fin (dimension + 1) → Nat :=
  Pi.replace store key (Pi.replace (store key) observed (store key observed + 1))

/-- The mass of an observation that stays at a key: none at a pinned key. -/
@[expose] def stay (scale : κ → Carrier) (pinned : κ → Option β) (observed : Fin (dimension + 1))
    (key : κ) (store : κ → Fin (dimension + 1) → Nat) : ENNReal :=
  match pinned key with
  | some _ => ENNReal.zero
  | none => ENNReal.ofReal (div (selection.ofRat (store key observed : Rat))
      (add (scale key) (customers (store key))))

/-- The mass of an observation that rises from a key: all of it at a pinned key. -/
@[expose] def rise (scale : κ → Carrier) (pinned : κ → Option β) (key : κ)
    (store : κ → Fin (dimension + 1) → Nat) : ENNReal :=
  match pinned key with
  | some _ => ENNReal.one
  | none => ENNReal.ofReal (div (scale key) (add (scale key) (customers (store key))))

/-- The score of what a root reads: a pinned key's own value, or the root's
point. -/
@[expose] def base (root : Fin (dimension + 1) → Carrier) (pinned : κ → Option β)
    (observed : Fin (dimension + 1)) (key : κ) : ENNReal :=
  match pinned key with
  | some value => score coding observed value
  | none => ENNReal.ofReal (root observed)

variable {coding}

theorem concentration_positive {scale : κ → Carrier} (scalePositive : ∀ key, lt zero (scale key))
    {root : Fin (dimension + 1) → Carrier} {parent : κ → Option κ}
    (store : κ → Fin (dimension + 1) → Nat) {key : κ} {lower : Masked κ β} (input : α)
    {point : Fin (dimension + 1) → Carrier} (reads : Reads coding root (parent key) lower point)
    (opened : Open point) (index : Fin (dimension + 1)) :
    lt zero (concentration coding scale root parent store (key, lower, input) index) := by
  show lt zero (posteriorConcentration
    (scalePi (dimension + 1) (scale key) (center coding root (parent key) lower)) (store key) index)
  rw [center_of_reads reads]
  exact posteriorConcentration_positive
    (fun index => mul_positive (scalePositive key) (opened.1 index)) (store key) index

theorem finSum_concentration (scale : Carrier) {point : Fin (dimension + 1) → Carrier}
    (total : additiveLaws.finSum (dimension + 1) point = one)
    (counts : Fin (dimension + 1) → Nat) :
    additiveLaws.finSum (dimension + 1)
        (posteriorConcentration (scalePi (dimension + 1) scale point) counts) =
      add scale (customers counts) := by
  show additiveLaws.finSum (dimension + 1) (fun index =>
      add (scalePi (dimension + 1) scale point index) (selection.ofRat (counts index : Rat))) =
    add scale (additiveLaws.finSum (dimension + 1) fun index =>
      selection.ofRat (counts index : Rat))
  rw [additiveLaws.finSum_add, finSum_scalePi, total, mul_one]

/-- A share of a scaled point plus a count splits into the count's share and
the scale's share of the point. -/
theorem share_split {scale mass total point : Carrier} (scalePositive : lt zero scale)
    (massNonnegative : le zero mass) (totalNonnegative : le zero total)
    (pointNonnegative : le zero point) :
    ENNReal.ofReal (div (add (mul scale point) mass) (add scale total)) =
      ENNReal.add (ENNReal.ofReal (div mass (add scale total)))
        (ENNReal.mul (ENNReal.ofReal (div scale (add scale total))) (ENNReal.ofReal point)) := by
  have denominator : le zero (add scale total) := by
    have positive := scalePositive
    real_grind
  rw [← ofReal_mul (div_nonnegative scalePositive.1 denominator) pointNonnegative,
    ← ENNReal.ofReal_add (div_nonnegative massNonnegative denominator)
      (mul_nonnegative (div_nonnegative scalePositive.1 denominator) pointNonnegative),
    show add (div mass (add scale total)) (mul (div scale (add scale total)) point) =
      div (add (mul scale point) mass) (add scale total) by real_grind]

/-- The cell's identity. A Dirichlet cell's law weighted by a category's
probability is `m/(n + a)` plus `a/(n + a)` times the category's probability
in what the cell reads, times its law with the category seated. A pinned
cell's is the category's probability in its value times itself. -/
theorem step (keyed : Keyed keySpace) {scale : κ → Carrier}
    (scalePositive : ∀ key, lt zero (scale key)) (root : Fin (dimension + 1) → Carrier)
    {parent : κ → Option κ} {pinned : κ → Option β}
    (pinnedRoot : ∀ key value, pinned key = some value → parent key = none) (input : α)
    (observed : Fin (dimension + 1)) (key : κ) (store : κ → Fin (dimension + 1) → Nat)
    (lower : Masked κ β)
    (valid : pinned key = none →
      ∃ point, Reads coding root (parent key) lower point ∧ Open point) :
    (cell coding source keyed scale root parent pinned store (key, lower, input)).withDensity
        (score coding observed) =
      Measure.smul
        (ENNReal.add (stay scale pinned observed key store)
          (ENNReal.mul (rise scale pinned key store)
            (parentScore (score coding observed) (base coding root pinned observed key)
              (parent key) lower)))
        (cell coding source keyed scale root parent pinned (seat observed key store)
          (key, lower, input)) := by
  cases found : pinned key with
  | some value =>
      have mass : ENNReal.add (stay scale pinned observed key store)
          (ENNReal.mul (rise scale pinned key store)
            (parentScore (score coding observed) (base coding root pinned observed key)
              (parent key) lower)) = score coding observed value := by
        rw [pinnedRoot key value found]
        simp only [stay, rise, base, found, parentScore, ENNReal.zero_add, ENNReal.one_mul]
      rw [cell_pinned coding keyed scale root parent store lower input found,
        cell_pinned coding keyed scale root parent (seat observed key store) lower input found,
        Measure.dirac_withDensity target value (score_measurable coding observed), mass]
  | none =>
      obtain ⟨point, reads, opened⟩ := valid found
      have positive := concentration_positive scalePositive store input reads opened
      have conjugate := Probability.Analysis.Dirichlet.step positive observed
      have next : concentration coding scale root parent (seat observed key store)
            (key, lower, input) =
          Dirichlet.increment (concentration coding scale root parent store (key, lower, input))
            observed := by
        show posteriorConcentration _ (Pi.replace store key _ key) = _
        rw [Pi.replace_same]
        exact posteriorConcentration_replace _ _ _
      have mass : ENNReal.ofReal
            (div (concentration coding scale root parent store (key, lower, input) observed)
              (additiveLaws.finSum (dimension + 1)
                (concentration coding scale root parent store (key, lower, input)))) =
          ENNReal.add (stay scale pinned observed key store)
            (ENNReal.mul (rise scale pinned key store)
              (parentScore (score coding observed) (base coding root pinned observed key)
                (parent key) lower)) := by
        simp only [stay, rise, base, found]
        show ENNReal.ofReal
            (div (add (mul (scale key) (center coding root (parent key) lower observed))
                (selection.ofRat (store key observed : Rat)))
              (additiveLaws.finSum (dimension + 1) (posteriorConcentration
                (scalePi (dimension + 1) (scale key) (center coding root (parent key) lower))
                (store key)))) = _
        rw [center_of_reads reads, finSum_concentration (scale key) opened.2 (store key),
          parentScore_of_reads reads observed]
        exact share_split (scalePositive key) (ofRat_nat_nonnegative _)
          (customers_nonnegative _) (opened.1 observed).1
      have readBack : (Dirichlet.law
            (concentration coding scale root parent store (key, lower, input))).AEEq
          (fun entry => ENNReal.ofReal (entry observed))
          (fun entry => score coding observed (coding.encode entry)) := by
        rw [Dirichlet.law_eq_withDensity positive]
        exact (Measure.AE.withDensity
          ((simplex_ae_positive dimension).and (simplex_ae_total dimension)) _).mono
            fun entry inside => by
              show _ = ENNReal.ofReal (coding.lanes (coding.encode entry) observed)
              rw [coding.lanes_encode entry inside]
      rw [cell_free coding keyed scale root parent store lower input found,
        cell_free coding keyed scale root parent (seat observed key store) lower input found]
      refine (Measure.map_withDensity _ _ coding.encodeMeasurable
        (score_measurable coding observed)).symm.trans ?_
      rw [← Measure.withDensity_congr_ae readBack, conjugate, Measure.map_smul, mass, next]

/-- Seating at a key changes the cell at that key alone. -/
theorem frame (keyed : Keyed keySpace) (scale : κ → Carrier)
    (root : Fin (dimension + 1) → Carrier) (parent : κ → Option κ) (pinned : κ → Option β)
    (input : α) (observed : Fin (dimension + 1)) (key : κ)
    (store : κ → Fin (dimension + 1) → Nat) (entry : κ) (different : entry ≠ key)
    (lower : Masked κ β) :
    cell coding source keyed scale root parent pinned store (entry, lower, input) =
      cell coding source keyed scale root parent pinned (seat observed key store)
        (entry, lower, input) := by
  cases found : pinned entry with
  | some value =>
      rw [cell_pinned coding keyed scale root parent store lower input found,
        cell_pinned coding keyed scale root parent (seat observed key store) lower input found]
  | none =>
      rw [cell_free coding keyed scale root parent store lower input found,
        cell_free coding keyed scale root parent (seat observed key store) lower input found]
      exact congrArg (fun counts => (Dirichlet.law (posteriorConcentration
          (scalePi (dimension + 1) (scale entry) (center coding root (parent entry) lower))
          counts)).map coding.encode coding.encodeMeasurable)
        (Pi.replace_other store _ different).symm

variable (order : WellOrder ι) (rank : κ → ι)

/-- Every entry of the table almost surely holds a point of the open simplex. -/
theorem entry_open (keyed : Keyed keySpace) {scale : κ → Carrier}
    (scalePositive : ∀ key, lt zero (scale key)) {root : Fin (dimension + 1) → Carrier}
    (rootOpen : Open root) {parent : κ → Option κ}
    (lowers : ∀ key above, parent key = some above → order.lt (rank above) (rank key))
    {pinned : κ → Option β}
    (pinnedOpen : ∀ key value, pinned key = some value → Open (coding.lanes value))
    (randomizer : ∀ store,
      Randomizer (cell coding source keyed scale root parent pinned store)) (input : α)
    (store : κ → Fin (dimension + 1) → Nat) (key : κ) :
    (tableLaw order rank keyed randomizer input store).AE
      (fun table => Open (coding.lanes (table key))) := by
  have rising : ∀ bound,
      (∀ below, order.lt below bound → ∀ entry, rank entry = below →
        (tableLaw order rank keyed randomizer input store).AE
          (fun table => Open (coding.lanes (table entry)))) →
      ∀ entry, rank entry = bound →
        (tableLaw order rank keyed randomizer input store).AE
          (fun table => Open (coding.lanes (table entry))) := by
    intro bound previous entry ranked
    subst ranked
    cases found : pinned entry with
    | some value =>
        refine tableLaw_ae_entry order rank keyed randomizer input store entry
          (lanesOpen_measurable coding) (valid := fun _ => True)
          (Measure.ae_of_forall fun _ => trivial) ?_
        intro lower _
        rw [cell_pinned coding keyed scale root parent store lower input found]
        exact Measure.dirac_apply_of_not_mem target value
          (target.complement (lanesOpen_measurable coding))
          (fun outside => outside (pinnedOpen entry value found))
    | none =>
        have valid : (tableLaw order rank keyed randomizer input store).AE (fun table =>
            ∃ point, Reads coding root (parent entry)
              (lowerTable order rank (rank entry) table) point ∧ Open point) := by
          cases above : parent entry with
          | none => exact Measure.ae_of_forall fun _ => ⟨root, rfl, rootOpen⟩
          | some higher =>
              exact (previous _ (lowers entry higher above) higher rfl).mono fun table opened =>
                ⟨coding.lanes (table higher),
                  ⟨table higher, lowerTable_below (lowers entry higher above) table, rfl⟩, opened⟩
        refine tableLaw_ae_entry order rank keyed randomizer input store entry
          (lanesOpen_measurable coding)
          (valid := fun lower => ∃ point, Reads coding root (parent entry) lower point ∧ Open point)
          valid ?_
        rintro lower ⟨point, reads, opened⟩
        rw [cell_free coding keyed scale root parent store lower input found,
          Measure.ae_map_iff _ _ (lanesOpen_measurable coding),
          Dirichlet.law_eq_withDensity
            (concentration_positive scalePositive store input reads opened)]
        exact (Measure.AE.withDensity
          ((simplex_ae_positive dimension).and (simplex_ae_total dimension)) _).mono
            fun entry inside => by
              show Open (coding.lanes (coding.encode entry))
              rw [coding.lanes_encode entry inside]
              exact inside
  exact order.wf.induction (C := fun bound => ∀ entry, rank entry = bound →
    (tableLaw order rank keyed randomizer input store).AE
      (fun table => Open (coding.lanes (table entry))))
    (rank key) rising key rfl

/-- The hierarchy of Dirichlet cells absorbs an observation of a category. -/
@[expose] def dirichlet (keyed : Keyed keySpace) {scale : κ → Carrier}
    (scalePositive : ∀ key, lt zero (scale key)) {root : Fin (dimension + 1) → Carrier}
    (rootOpen : Open root) {parent : κ → Option κ}
    (lowers : ∀ key above, parent key = some above → order.lt (rank above) (rank key))
    {pinned : κ → Option β}
    (pinnedOpen : ∀ key value, pinned key = some value → Open (coding.lanes value))
    (pinnedRoot : ∀ key value, pinned key = some value → parent key = none)
    (randomizer : ∀ store,
      Randomizer (cell coding source keyed scale root parent pinned store)) (input : α)
    (observed : Fin (dimension + 1)) :
    Franchise order rank keyed (cell coding source keyed scale root parent pinned) randomizer
      input (score coding observed) where
  parent := parent
  lowers := lowers
  seat := seat observed
  base key _ := base coding root pinned observed key
  stay := stay scale pinned observed
  rise := rise scale pinned
  valid key lower := pinned key = none →
    ∃ point, Reads coding root (parent key) lower point ∧ Open point
  frame key store entry different lower :=
    frame keyed scale root parent pinned input observed key store entry different lower
  step key store lower valid :=
    step keyed scalePositive root pinnedRoot input observed key store lower valid
  support key store := by
    cases above : parent key with
    | none => exact Measure.ae_of_forall fun _ _ => ⟨root, rfl, rootOpen⟩
    | some higher =>
        exact (entry_open order rank keyed scalePositive rootOpen lowers pinnedOpen randomizer
          input store higher).mono fun table opened _ =>
            ⟨coding.lanes (table higher),
              ⟨table higher, lowerTable_below (lowers key higher above) table, rfl⟩, opened⟩

/-- The predictive probability of a category at a key: `m/(n + a)` plus
`a/(n + a)` times its predictive probability at the parent, or its probability
in the root's point. At a pinned key it is the category's probability in the
pinned value. -/
theorem predictive (keyed : Keyed keySpace) {scale : κ → Carrier}
    (scalePositive : ∀ key, lt zero (scale key)) {root : Fin (dimension + 1) → Carrier}
    (rootOpen : Open root) {parent : κ → Option κ}
    (lowers : ∀ key above, parent key = some above → order.lt (rank above) (rank key))
    {pinned : κ → Option β}
    (pinnedOpen : ∀ key value, pinned key = some value → Open (coding.lanes value))
    (pinnedRoot : ∀ key value, pinned key = some value → parent key = none)
    (randomizer : ∀ store,
      Randomizer (cell coding source keyed scale root parent pinned store)) (input : α)
    (observed : Fin (dimension + 1)) (key : κ) (store : κ → Fin (dimension + 1) → Nat) :
    Franchise.predictive order rank keyed randomizer input (score coding observed) store key =
      ENNReal.add (stay scale pinned observed key store)
        (ENNReal.mul (rise scale pinned key store)
          (aboveMass (base coding root pinned observed key) (parent key)
            (Franchise.predictive order rank keyed randomizer input (score coding observed)
              store))) :=
  predictive_step
    (dirichlet order rank keyed scalePositive rootOpen lowers pinnedOpen pinnedRoot randomizer
      input observed)
    (score_measurable coding observed) key store

end

end

end Probability.Measure.Exchangeable.Franchise.Dirichlet
