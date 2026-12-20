module

public import Probability.Measure.Kernel.Pi.Residual.Tilt
public import Probability.Measure.AlmostEverywhere
import Probability.Measure.Extended.Algebra.Fixed
import Probability.Measure.Extended.Algebra.Binary
import Probability.Measure.Integral.Lebesgue.Algebra
import Probability.Measure.Integral.Lebesgue.AlmostEverywhere
import Probability.Measure.Integral.Lebesgue.Measure
import Probability.Measure.Integral.Density.Change
meta import Trust.Claim

set_option autoImplicit false

/-!
# The franchise of a recursive table

A recursive table whose cell at a key reads only its parent's entry, and whose
entries are observed through a score, collapses to a store of counts. This file
states the collapse for any such table.

A store holds what has been observed. The cell at a store is a body, and the
table's law at a store is its recursive table law (`tableLaw`). A `Franchise`
for one observation says how the store absorbs it. At a key, weighting the
cell's law by the observation's score is a mass times the cell's law at the
store with the observation seated there. The mass is a part that stays at the
key plus a part that rises, the second scaled by the score of the parent's
entry, or by a base score at a root. Seating at a key changes the cell at that
key alone.

`lintegral_absorb` is one step: scoring the observation at a key is the
stay mass times the table at the seated store, plus the rise mass times that
table with the observation scored at the parent. `lintegral_walk` iterates it
towards the root, a sum over the keys where the observation can stay.
`predictive_step` is the predictive mass of the observation along the chain of
parents, the recursion a collapsed sampler computes.

The Dirichlet cell is an instance (`Franchise/Dirichlet.lean`), with
`stay = m/(n + a)` and `rise = a/(n + a)`. The cell's identity is asked only at
almost every lower table, since it needs a parent's value to be a point of the
open simplex. `tableLaw_ae_entry` gives such support one entry at a time.
-/

namespace Probability.Measure.Exchangeable.Franchise

public section

open Probability.Real Probability.Measure.Kernel Probability.Measure.Kernel.Residual

universe u v w x y

variable {α : Type u} {κ : Type v} {β : Type w} {ι : Type x} {σ : Type y}
  {source : Space α} {keySpace : Space κ} {target : Space β}

/-- The score of what a key's cell reads, seen in a lower table: a root's base
score, or the score of the parent's entry. A hidden parent scores zero. -/
@[expose] def parentScore (score : β → ENNReal) (base : ENNReal) (parent : Option κ)
    (lower : Masked κ β) : ENNReal :=
  match parent with
  | none => base
  | some above => Sum.elim (fun _ => ENNReal.zero) score (lower above)

/-- The score of what a key's cell reads, seen in a table. -/
@[expose] def aboveScore (score : β → ENNReal) (base : ENNReal) (parent : Option κ)
    (table : κ → β) : ENNReal :=
  match parent with
  | none => base
  | some above => score (table above)

theorem parentScore_measurable {score : β → ENNReal}
    (scoreMeasurable : ENNRealMeasurable target score) (base : ENNReal) (parent : Option κ) :
    ENNRealMeasurable (maskedSpace κ target) (parentScore score base parent) := by
  cases parent with
  | none => exact ENNRealMeasurable.constant _ base
  | some above =>
      have elim : ENNRealMeasurable (Space.sum (Space.discrete Unit) target)
          (Sum.elim (fun _ => ENNReal.zero) score) := fun threshold =>
        ⟨Space.discrete_measurable _, scoreMeasurable threshold⟩
      exact elim.comp
        (Space.coordinate_measurable (fun _ : κ => Space.sum (Space.discrete Unit) target) above)

theorem aboveScore_measurable {score : β → ENNReal}
    (scoreMeasurable : ENNRealMeasurable target score) (base : ENNReal) (parent : Option κ) :
    ENNRealMeasurable (Space.pi fun _ : κ => target) (aboveScore score base parent) := by
  cases parent with
  | none => exact ENNRealMeasurable.constant _ base
  | some above =>
      exact scoreMeasurable.comp (Space.coordinate_measurable (fun _ : κ => target) above)

/-- Below a bound that every parent's rank lies under, the lower table shows
the parent's entry. -/
theorem parentScore_lowerTable (order : WellOrder ι) (rank : κ → ι) (score : β → ENNReal)
    (base : ENNReal) (parent : Option κ) (bound : ι)
    (below : ∀ above, parent = some above → order.lt (rank above) bound) (table : κ → β) :
    parentScore score base parent (lowerTable order rank bound table) =
      aboveScore score base parent table := by
  cases parent with
  | none => rfl
  | some above =>
      exact congrArg (Sum.elim (fun _ => ENNReal.zero) score)
        (lowerTable_below (below above rfl) table)

variable (order : WellOrder ι) (rank : κ → ι)

/-- The table's law at a store: the recursive table law of the store's cell. -/
@[expose] noncomputable def tableLaw (keyed : Keyed keySpace)
    {cell : σ → Kernel (RecSource keySpace source target) target}
    (selection : ∀ store, Randomizer (cell store)) (input : α) (store : σ) :
    Measure (Space.pi fun _ : κ => target) :=
  residual order rank keyed (selection store) (input, fun _ => Sum.inl ())

theorem tableLaw_probability (keyed : Keyed keySpace)
    {cell : σ → Kernel (RecSource keySpace source target) target}
    (selection : ∀ store, Randomizer (cell store)) (input : α) (store : σ) :
    (tableLaw order rank keyed selection input store).IsProbability :=
  residual_probability order rank keyed (selection store) _

/-- An entry of the table has almost surely what its cell's law has almost
surely, at almost every table below it. -/
theorem tableLaw_ae_entry (keyed : Keyed keySpace)
    {cell : σ → Kernel (RecSource keySpace source target) target}
    (selection : ∀ store, Randomizer (cell store)) (input : α) (store : σ) (key : κ)
    {predicate : β → Prop} (predicateMeasurable : target.Measurable predicate)
    {valid : Masked κ β → Prop}
    (support : (tableLaw order rank keyed selection input store).AE
      (fun table => valid (lowerTable order rank (rank key) table)))
    (holds : ∀ lower, valid lower → (cell store (key, lower, input)).AE predicate) :
    (tableLaw order rank keyed selection input store).AE
      (fun table => predicate (table key)) := by
  have failureMeasurable : target.Measurable (Set.complement predicate) :=
    target.complement predicateMeasurable
  have indicatorMeasurable : ENNRealMeasurable target
      (ennrealIndicator (Set.complement predicate) (fun _ => ENNReal.one)) :=
    ENNRealMeasurable.piecewise failureMeasurable (ENNRealMeasurable.constant _ _)
      (ENNRealMeasurable.constant _ _)
  have coordinate := (residual_isLayered order rank keyed (selection store)
      (input, fun _ => Sum.inl ())).lintegral_coordinate key indicatorMeasurable
    (test := fun _ => ENNReal.one) (ENNRealMeasurable.constant _ _)
  have vanishes : (tableLaw order rank keyed selection input store).AEEq
      (fun table => ENNReal.mul ENNReal.one
        (lintegral (clampedBody keyed (selection store)
            (key, lowerTable order rank (rank key) table, (input, fun _ => Sum.inl ())))
          (ennrealIndicator (Set.complement predicate) (fun _ => ENNReal.one))))
      (fun _ => ENNReal.zero) :=
    support.mono fun table valid => by
      show ENNReal.mul ENNReal.one
        (lintegral (clampedBody keyed (selection store)
            (key, lowerTable order rank (rank key) table, (input, fun _ => Sum.inl ())))
          (ennrealIndicator (Set.complement predicate) (fun _ => ENNReal.one))) = ENNReal.zero
      rw [clampedBody_free keyed (selection store) key _ input
          (clamp := fun _ => Sum.inl ()) rfl, ENNReal.one_mul,
        ← apply_eq_lintegral_indicator _ failureMeasurable]
      exact holds _ valid
  have outer : tableLaw order rank keyed selection input store
        (fun table => Set.complement predicate (table key)) =
      lintegral (tableLaw order rank keyed selection input store)
        (fun table => ENNReal.mul ENNReal.one
          (ennrealIndicator (Set.complement predicate) (fun _ => ENNReal.one) (table key))) :=
    (apply_eq_lintegral_indicator _
      ((Space.coordinate_measurable (fun _ : κ => target) key) failureMeasurable)).trans
      (lintegral_congr _ fun table => (ENNReal.one_mul _).symm)
  exact outer.trans (coordinate.trans ((lintegral_congr_ae vanishes).trans (lintegral_zero _)))

/-- The predictive mass of the observation at a key. -/
@[expose] noncomputable def predictive (keyed : Keyed keySpace)
    {cell : σ → Kernel (RecSource keySpace source target) target}
    (selection : ∀ store, Randomizer (cell store)) (input : α) (score : β → ENNReal)
    (store : σ) (key : κ) : ENNReal :=
  lintegral (tableLaw order rank keyed selection input store) (fun table => score (table key))

/-- A quantity at what a key's cell reads: the base at a root, and the parent's
quantity otherwise. -/
@[expose] def aboveMass (base : ENNReal) (parent : Option κ) (mass : κ → ENNReal) : ENNReal :=
  match parent with
  | none => base
  | some above => mass above

/-- A weighted quantity at what a key's cell reads: the base times the rooted
quantity at a root, and the parent's risen quantity otherwise. -/
@[expose] noncomputable def climb (base : ENNReal) (parent : Option κ) (rooted : ENNReal)
    (risen : κ → ENNReal) : ENNReal :=
  match parent with
  | none => ENNReal.mul base rooted
  | some above => risen above

/-- How a store absorbs one observation, scored on an entry by `score`. -/
structure Franchise (keyed : Keyed keySpace)
    (cell : σ → Kernel (RecSource keySpace source target) target)
    (selection : ∀ store, Randomizer (cell store)) (input : α) (score : β → ENNReal) where
  /-- The key whose entry a key's cell reads, or none at a root. -/
  parent : κ → Option κ
  /-- A parent ranks below its child. -/
  lowers : ∀ key above, parent key = some above → order.lt (rank above) (rank key)
  /-- The store with the observation seated at a key. -/
  seat : κ → σ → σ
  /-- The observation's score at what a root's cell reads. -/
  base : κ → σ → ENNReal
  /-- The mass of the observation that stays at the key. -/
  stay : κ → σ → ENNReal
  /-- The mass of the observation that rises to the parent, before its score. -/
  rise : κ → σ → ENNReal
  /-- The lower tables at which the cell's identity holds. -/
  valid : κ → Masked κ β → Prop
  /-- Seating at a key changes the cell at that key alone. -/
  frame : ∀ key store entry, entry ≠ key → ∀ lower,
    cell store (entry, lower, input) = cell (seat key store) (entry, lower, input)
  /-- The cell's identity: its law weighted by the score is the stay mass plus
  the risen mass, times its law at the seated store. -/
  step : ∀ key store lower, valid key lower →
    (cell store (key, lower, input)).withDensity score =
      Measure.smul (ENNReal.add (stay key store)
          (ENNReal.mul (rise key store) (parentScore score (base key store) (parent key) lower)))
        (cell (seat key store) (key, lower, input))
  /-- Almost every lower table of the table's law is one where the identity
  holds. -/
  support : ∀ key store,
    (tableLaw order rank keyed selection input store).AE
      (fun table => valid key (lowerTable order rank (rank key) table))

private theorem split (stay rise above test : ENNReal) :
    ENNReal.mul (ENNReal.add stay (ENNReal.mul rise above)) test =
      ENNReal.add (ENNReal.mul stay test) (ENNReal.mul rise (ENNReal.mul above test)) := by
  rw [ENNReal.mul_comm (ENNReal.add stay (ENNReal.mul rise above)) test, ENNReal.mul_add,
    ENNReal.mul_comm test stay, ENNReal.mul_comm test (ENNReal.mul rise above), ENNReal.mul_assoc]

variable {order rank}
variable {keyed : Keyed keySpace} {cell : σ → Kernel (RecSource keySpace source target) target}
  {selection : ∀ store, Randomizer (cell store)} {input : α} {score : β → ENNReal}

/-- ABSORB, one step. Scoring the observation at a key is the stay mass times
the table at the seated store, plus the rise mass times that table with the
observation scored at what the key's cell reads. -/
theorem lintegral_absorb (franchise : Franchise order rank keyed cell selection input score)
    (scoreMeasurable : ENNRealMeasurable target score) (key : κ) (store : σ)
    {test : (κ → β) → ENNReal}
    (measurable : ENNRealMeasurable (Space.pi fun _ : κ => target) test) :
    lintegral (tableLaw order rank keyed selection input store)
        (fun table => ENNReal.mul (score (table key)) (test table)) =
      ENNReal.add
        (ENNReal.mul (franchise.stay key store)
          (lintegral (tableLaw order rank keyed selection input (franchise.seat key store)) test))
        (ENNReal.mul (franchise.rise key store)
          (lintegral (tableLaw order rank keyed selection input (franchise.seat key store))
            (fun table => ENNReal.mul
              (aboveScore score (franchise.base key store) (franchise.parent key) table)
              (test table)))) := by
  have aboveMeasurable := aboveScore_measurable (κ := κ) scoreMeasurable
    (franchise.base key store) (franchise.parent key)
  have tilted := lintegral_residual_tilt order rank keyed (selection store)
    (selection (franchise.seat key store)) (input := input) (rightInput := input)
    (fun _ => Sum.inl ()) key rfl (franchise.frame key store) scoreMeasurable
    (mass := fun lower => ENNReal.add (franchise.stay key store)
      (ENNReal.mul (franchise.rise key store)
        (parentScore score (franchise.base key store) (franchise.parent key) lower)))
    (ENNRealMeasurable.add (ENNRealMeasurable.constant _ _)
      (ENNRealMeasurable.mul (ENNRealMeasurable.constant _ _)
        (parentScore_measurable scoreMeasurable _ _)))
    (franchise.support key store) (franchise.step key store) measurable
  have pointwise : ∀ table : κ → β,
      ENNReal.mul (ENNReal.add (franchise.stay key store)
          (ENNReal.mul (franchise.rise key store)
            (parentScore score (franchise.base key store) (franchise.parent key)
              (lowerTable order rank (rank key) table)))) (test table) =
        ENNReal.add (ENNReal.mul (franchise.stay key store) (test table))
          (ENNReal.mul (franchise.rise key store)
            (ENNReal.mul (aboveScore score (franchise.base key store) (franchise.parent key) table)
              (test table))) := fun table => by
    rw [parentScore_lowerTable order rank score _ _ (rank key) (franchise.lowers key) table]
    exact split _ _ _ _
  refine tilted.trans ?_
  refine (lintegral_congr _ pointwise).trans ?_
  refine (lintegral_add _ (ENNRealMeasurable.mul (ENNRealMeasurable.constant _ _) measurable)
    (ENNRealMeasurable.mul (ENNRealMeasurable.constant _ _)
      (ENNRealMeasurable.mul aboveMeasurable measurable))).trans ?_
  have first := lintegral_smul
    (residual order rank keyed (selection (franchise.seat key store)) (input, fun _ => Sum.inl ()))
    (franchise.stay key store) measurable
  have second := lintegral_smul
    (residual order rank keyed (selection (franchise.seat key store)) (input, fun _ => Sum.inl ()))
    (franchise.rise key store) (ENNRealMeasurable.mul aboveMeasurable measurable)
  exact first ▸ second ▸ rfl

/-- Scoring what a key's cell reads, against a test: the base times the test's
integral at a root, and the test scored at the parent otherwise. -/
theorem lintegral_climb (base : ENNReal)
    (parent : Option κ) (measure : Measure (Space.pi fun _ : κ => target))
    {test : (κ → β) → ENNReal}
    (measurable : ENNRealMeasurable (Space.pi fun _ : κ => target) test) :
    lintegral measure (fun table => ENNReal.mul (aboveScore score base parent table) (test table)) =
      climb base parent (lintegral measure test)
        (fun above => lintegral measure
          (fun table => ENNReal.mul (score (table above)) (test table))) := by
  cases parent with
  | none => exact lintegral_smul measure base measurable
  | some above => rfl

/-- The table below a key has one law at a store and at the store seated at
that key, so what the key's cell reads has one predictive mass. -/
theorem lintegral_aboveScore (franchise : Franchise order rank keyed cell selection input score)
    (scoreMeasurable : ENNRealMeasurable target score) (key : κ) (store : σ) (base : ENNReal)
    (parent : Option κ)
    (below : ∀ above, parent = some above → order.lt (rank above) (rank key)) :
    lintegral (tableLaw order rank keyed selection input (franchise.seat key store))
        (aboveScore score base parent) =
      aboveMass base parent (predictive order rank keyed selection input score store) := by
  cases parent with
  | none =>
      show lintegral (tableLaw order rank keyed selection input (franchise.seat key store))
        (fun _ => base) = base
      rw [lintegral_const, (tableLaw_probability order rank keyed selection input _).univ_eq_one,
        ENNReal.mul_one]
  | some above =>
      have elim : ENNRealMeasurable (Space.sum (Space.discrete Unit) target)
          (Sum.elim (fun _ => ENNReal.zero) score) := fun threshold =>
        ⟨Space.discrete_measurable _, scoreMeasurable threshold⟩
      have shown : ∀ table : κ → β,
          Sum.elim (fun _ => ENNReal.zero) score
              (lowerTable order rank (rank key) table above) = score (table above) :=
        fun table => congrArg (Sum.elim (fun _ => ENNReal.zero) score)
          (lowerTable_below (below above rfl) table)
      have moved := lintegral_residual_lower_congr order rank keyed (selection store)
        (selection (franchise.seat key store)) (input := input) (rightInput := input) key
        (fun _ => Sum.inl ()) (franchise.frame key store)
        (function := fun lower => Sum.elim (fun _ => ENNReal.zero) score (lower above))
        (elim.comp (Space.coordinate_measurable
          (fun _ : κ => Space.sum (Space.discrete Unit) target) above))
      exact ((lintegral_congr
          (tableLaw order rank keyed selection input (franchise.seat key store)) shown).symm.trans
        moved.symm).trans
          (lintegral_congr (tableLaw order rank keyed selection input store) shown)

/-- The predictive mass at a key is its stay mass plus its rise mass times the
predictive mass at what its cell reads. -/
theorem predictive_step (franchise : Franchise order rank keyed cell selection input score)
    (scoreMeasurable : ENNRealMeasurable target score) (key : κ) (store : σ) :
    predictive order rank keyed selection input score store key =
      ENNReal.add (franchise.stay key store)
        (ENNReal.mul (franchise.rise key store)
          (aboveMass (franchise.base key store) (franchise.parent key)
            (predictive order rank keyed selection input score store))) := by
  have absorbed := lintegral_absorb franchise scoreMeasurable key store
    (test := fun _ => ENNReal.one) (ENNRealMeasurable.constant _ _)
  have left : lintegral (tableLaw order rank keyed selection input store)
      (fun table => ENNReal.mul (score (table key)) ENNReal.one) =
      predictive order rank keyed selection input score store key :=
    lintegral_congr _ fun table => ENNReal.mul_one _
  have whole : lintegral (tableLaw order rank keyed selection input (franchise.seat key store))
      (fun _ : κ → β => ENNReal.one) = ENNReal.one := by
    rw [lintegral_const, (tableLaw_probability order rank keyed selection input _).univ_eq_one,
      ENNReal.mul_one]
  have above : lintegral (tableLaw order rank keyed selection input (franchise.seat key store))
      (fun table => ENNReal.mul
        (aboveScore score (franchise.base key store) (franchise.parent key) table) ENNReal.one) =
      aboveMass (franchise.base key store) (franchise.parent key)
        (predictive order rank keyed selection input score store) :=
    (lintegral_congr _ fun table => ENNReal.mul_one _).trans
      (lintegral_aboveScore franchise scoreMeasurable key store _ _ (franchise.lowers key))
  exact left.symm.trans (absorbed.trans (by rw [whole, above, ENNReal.mul_one]))

/-- The walk of an observation from a key towards the root, for a number of
steps: at each key it stays, leaving the table at the seated store, or rises to
the parent at the seated store. A root's rise is weighted by its base score.
With no steps left, the observation is scored where it stands. -/
@[expose] noncomputable def walk (franchise : Franchise order rank keyed cell selection input score)
    (test : (κ → β) → ENNReal) : Nat → κ → σ → ENNReal
  | 0, key, store => lintegral (tableLaw order rank keyed selection input store)
      (fun table => ENNReal.mul (score (table key)) (test table))
  | fuel + 1, key, store =>
      ENNReal.add
        (ENNReal.mul (franchise.stay key store)
          (lintegral (tableLaw order rank keyed selection input (franchise.seat key store)) test))
        (ENNReal.mul (franchise.rise key store)
          (climb (franchise.base key store) (franchise.parent key)
            (lintegral (tableLaw order rank keyed selection input (franchise.seat key store)) test)
            (fun above => walk franchise test fuel above (franchise.seat key store))))

/-- ABSORB. Scoring the observation at a key is its walk towards the root, for
any number of steps: a sum over the keys where it can stay, each with the table
at the store seated from the key up to there. -/
theorem lintegral_walk (franchise : Franchise order rank keyed cell selection input score)
    (scoreMeasurable : ENNRealMeasurable target score) {test : (κ → β) → ENNReal}
    (measurable : ENNRealMeasurable (Space.pi fun _ : κ => target) test) :
    ∀ (fuel : Nat) (key : κ) (store : σ),
      lintegral (tableLaw order rank keyed selection input store)
          (fun table => ENNReal.mul (score (table key)) (test table)) =
        walk franchise test fuel key store
  | 0, _, _ => rfl
  | fuel + 1, key, store =>
      have risen : (fun above => lintegral
          (tableLaw order rank keyed selection input (franchise.seat key store))
          (fun table => ENNReal.mul (score (table above)) (test table))) =
          fun above => walk franchise test fuel above (franchise.seat key store) :=
        funext fun above =>
          lintegral_walk franchise scoreMeasurable measurable fuel above (franchise.seat key store)
      (lintegral_absorb franchise scoreMeasurable key store measurable).trans
        (congrArg (fun mass => ENNReal.add
            (ENNReal.mul (franchise.stay key store)
              (lintegral (tableLaw order rank keyed selection input (franchise.seat key store)) test))
            (ENNReal.mul (franchise.rise key store) mass))
          ((lintegral_climb (franchise.base key store) (franchise.parent key)
              (tableLaw order rank keyed selection input (franchise.seat key store))
              measurable).trans
            (congrArg (climb (franchise.base key store) (franchise.parent key)
              (lintegral (tableLaw order rank keyed selection input (franchise.seat key store))
                test)) risen)))

section TwoBranch

variable (order : WellOrder ι) (rank : κ → ι)

/-- Two-branch residual tilt: when weighting a cell at a free key produces a
sum of two scaled target cells (`stay` and `rise`) whose laws agree with the
original body at every other key, tilting the recursive table splits cleanly
into the corresponding sum of integrals over the two seated tables. -/
@[trust_claim] theorem lintegral_residual_tilt_two (keyed : Keyed keySpace)
    {body stayRight riseRight : Kernel (RecSource keySpace source target) target}
    (selection : Randomizer body) (staySelection : Randomizer stayRight)
    (riseSelection : Randomizer riseRight) {input : α} (clamp : Masked κ β)
    (key : κ) (free : clamp key = Sum.inl ())
    (equalStay : ∀ entry, entry ≠ key → ∀ lower,
      body (entry, lower, input) = stayRight (entry, lower, input))
    (equalRise : ∀ entry, entry ≠ key → ∀ lower,
      body (entry, lower, input) = riseRight (entry, lower, input))
    {weight : β → ENNReal} (weightMeasurable : ENNRealMeasurable target weight)
    {stayMass riseMass : Masked κ β → ENNReal}
    (stayMeasurable : ENNRealMeasurable (maskedSpace κ target) stayMass)
    (riseMeasurable : ENNRealMeasurable (maskedSpace κ target) riseMass)
    {valid : Masked κ β → Prop}
    (support : (residual order rank keyed selection (input, clamp)).AE
      (fun table => valid (lowerTable order rank (rank key) table)))
    (tilts : ∀ lower, valid lower →
      (body (key, lower, input)).withDensity weight =
        Measure.add
          (Measure.smul (stayMass lower) (stayRight (key, lower, input)))
          (Measure.smul (riseMass lower) (riseRight (key, lower, input))))
    {test : (κ → β) → ENNReal}
    (measurable : ENNRealMeasurable (Space.pi fun _ : κ => target) test) :
    lintegral (residual order rank keyed selection (input, clamp))
        (fun table => ENNReal.mul (weight (table key)) (test table)) =
      ENNReal.add
        (lintegral (residual order rank keyed staySelection (input, clamp))
          (fun table => ENNReal.mul (stayMass (lowerTable order rank (rank key) table)) (test table)))
        (lintegral (residual order rank keyed riseSelection (input, clamp))
          (fun table => ENNReal.mul (riseMass (lowerTable order rank (rank key) table)) (test table))) := by
  let above : Masked κ β × β → ENNReal := fun point =>
    lintegral (upper order rank keyed selection input key clamp point) test
  have aboveMeasurable : ENNRealMeasurable (Space.product (maskedSpace κ target) target) above :=
    Kernel.lintegral_measurable _ measurable
  have aboveSection : ∀ lower : Masked κ β,
      ENNRealMeasurable target (fun value => above (lower, value)) := fun lower =>
    aboveMeasurable.comp (Space.pair_measurable (MeasurableMap.constant _ _ lower)
      (MeasurableMap.identity _))
  let drawnStay : Kernel (maskedSpace κ target) target :=
    pullback stayRight (fun lower => (key, lower, input))
      (Space.pair_measurable (MeasurableMap.constant _ keySpace key)
        (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ source input)))
  let drawnRise : Kernel (maskedSpace κ target) target :=
    pullback riseRight (fun lower => (key, lower, input))
      (Space.pair_measurable (MeasurableMap.constant _ keySpace key)
        (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ source input)))
  have stayProb : ∀ lower, (drawnStay lower).IsProbability := fun lower =>
    staySelection.isProbability (key, lower, input)
  have riseProb : ∀ lower, (drawnRise lower).IsProbability := fun lower =>
    riseSelection.isProbability (key, lower, input)
  have stayFinite : IsSFinite drawnStay :=
    IsFinite.toSFinite ⟨ENNReal.one, True.intro, fun lower => by
      rw [(stayProb lower).univ_eq_one]
      exact ENNReal.le_refl _⟩
  have riseFinite : IsSFinite drawnRise :=
    IsFinite.toSFinite ⟨ENNReal.one, True.intro, fun lower => by
      rw [(riseProb lower).univ_eq_one]
      exact ENNReal.le_refl _⟩
  let reducedStay : Masked κ β → ENNReal := fun lower =>
    ENNReal.mul (stayMass lower)
      (lintegral (stayRight (key, lower, input)) (fun value => above (lower, value)))
  let reducedRise : Masked κ β → ENNReal := fun lower =>
    ENNReal.mul (riseMass lower)
      (lintegral (riseRight (key, lower, input)) (fun value => above (lower, value)))
  have reducedStayMeas : ENNRealMeasurable (maskedSpace κ target) reducedStay :=
    ENNRealMeasurable.mul stayMeasurable
      (Kernel.lintegral_measurable_joint drawnStay stayFinite
        (function := fun lower value => above (lower, value)) aboveMeasurable)
  have reducedRiseMeas : ENNRealMeasurable (maskedSpace κ target) reducedRise :=
    ENNRealMeasurable.mul riseMeasurable
      (Kernel.lintegral_measurable_joint drawnRise riseFinite
        (function := fun lower value => above (lower, value)) aboveMeasurable)
  have lowered : MeasurableMap (Space.pi fun _ : κ => target) (maskedSpace κ target)
      (lowerTable order rank (rank key)) := lowerTable_measurable order rank (rank key)
  have leftTest : ENNRealMeasurable (Space.product target (Space.pi fun _ : κ => target))
      (fun point : β × (κ → β) => ENNReal.mul (weight point.1) (test point.2)) :=
    ENNRealMeasurable.mul (weightMeasurable.comp (Space.first_measurable _ _))
      (measurable.comp (Space.second_measurable _ _))
  have stayTest : ENNRealMeasurable (Space.product target (Space.pi fun _ : κ => target))
      (fun point : β × (κ → β) =>
        ENNReal.mul (stayMass (lowerTable order rank (rank key) point.2)) (test point.2)) :=
    ENNRealMeasurable.mul
      (stayMeasurable.comp (MeasurableMap.comp lowered (Space.second_measurable _ _)))
      (measurable.comp (Space.second_measurable _ _))
  have riseTest : ENNRealMeasurable (Space.product target (Space.pi fun _ : κ => target))
      (fun point : β × (κ → β) =>
        ENNReal.mul (riseMass (lowerTable order rank (rank key) point.2)) (test point.2)) :=
    ENNRealMeasurable.mul
      (riseMeasurable.comp (MeasurableMap.comp lowered (Space.second_measurable _ _)))
      (measurable.comp (Space.second_measurable _ _))
  have lowerSame : ∀ (table : κ → β) (value : β) (seen : κ → β),
      Agrees (pin key value (overlay order rank (rank key) clamp
        (lowerTable order rank (rank key) table))) seen →
      lowerTable order rank (rank key) seen = lowerTable order rank (rank key) table := by
    intro table value seen agrees
    funext entry
    by_cases below : order.lt (rank entry) (rank key)
    · have different : entry ≠ key := fun same => order.irrefl _ (same ▸ below)
      rw [lowerTable_below below, lowerTable_below below,
        agrees entry (table entry) ((pin_other different value _).trans
          ((ite_eq_left below).trans (lowerTable_below below table)))]
    · rw [lowerTable_above below, lowerTable_above below]
  have left : lintegral (residual order rank keyed selection (input, clamp))
      (fun table => ENNReal.mul (weight (table key)) (test table)) =
      ENNReal.add
        (lintegral (residual order rank keyed selection (input, clamp))
          (fun table => reducedStay (lowerTable order rank (rank key) table)))
        (lintegral (residual order rank keyed selection (input, clamp))
          (fun table => reducedRise (lowerTable order rank (rank key) table))) := by
    refine (lintegral_residual_split order rank keyed selection input clamp key free leftTest).trans ?_
    refine (lintegral_congr_ae (Measure.AE.mono support fun table holds => ?_)).trans
      (lintegral_add _ (reducedStayMeas.comp lowered) (reducedRiseMeas.comp lowered))
    have inner : ∀ value, lintegral (upper order rank keyed selection input key clamp
        (lowerTable order rank (rank key) table, value))
        (fun seen => ENNReal.mul (weight value) (test seen)) =
        ENNReal.mul (weight value) (above (lowerTable order rank (rank key) table, value)) :=
      fun value => lintegral_smul _ (weight value) measurable
    refine (lintegral_congr _ inner).trans ?_
    refine (Measure.lintegral_withDensity (body (key, lowerTable order rank (rank key) table, input))
      weightMeasurable (aboveSection (lowerTable order rank (rank key) table))).symm.trans ?_
    rw [tilts _ holds, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
  have rightStay : lintegral (residual order rank keyed staySelection (input, clamp))
      (fun table => ENNReal.mul (stayMass (lowerTable order rank (rank key) table)) (test table)) =
      lintegral (residual order rank keyed staySelection (input, clamp))
        (fun table => reducedStay (lowerTable order rank (rank key) table)) := by
    refine (lintegral_residual_split order rank keyed staySelection input clamp key free
      stayTest).trans ?_
    refine lintegral_congr _ fun table => ?_
    have inner : ∀ value, lintegral (upper order rank keyed staySelection input key clamp
        (lowerTable order rank (rank key) table, value))
        (fun seen => ENNReal.mul (stayMass (lowerTable order rank (rank key) seen)) (test seen)) =
        ENNReal.mul (stayMass (lowerTable order rank (rank key) table))
          (above (lowerTable order rank (rank key) table, value)) := by
      intro value
      rw [← upper_congr order rank keyed selection staySelection key clamp equalStay]
      refine (lintegral_residual_congr order rank keyed selection input _
        (ENNRealMeasurable.mul (stayMeasurable.comp lowered) measurable)
        (ENNRealMeasurable.mul (ENNRealMeasurable.constant _ _) measurable)
        fun seen agrees => by rw [lowerSame table value seen agrees]).trans ?_
      exact lintegral_smul _ _ measurable
    refine (lintegral_congr _ inner).trans ?_
    exact lintegral_smul _ _ (aboveSection _)
  have rightRise : lintegral (residual order rank keyed riseSelection (input, clamp))
      (fun table => ENNReal.mul (riseMass (lowerTable order rank (rank key) table)) (test table)) =
      lintegral (residual order rank keyed riseSelection (input, clamp))
        (fun table => reducedRise (lowerTable order rank (rank key) table)) := by
    refine (lintegral_residual_split order rank keyed riseSelection input clamp key free
      riseTest).trans ?_
    refine lintegral_congr _ fun table => ?_
    have inner : ∀ value, lintegral (upper order rank keyed riseSelection input key clamp
        (lowerTable order rank (rank key) table, value))
        (fun seen => ENNReal.mul (riseMass (lowerTable order rank (rank key) seen)) (test seen)) =
        ENNReal.mul (riseMass (lowerTable order rank (rank key) table))
          (above (lowerTable order rank (rank key) table, value)) := by
      intro value
      rw [← upper_congr order rank keyed selection riseSelection key clamp equalRise]
      refine (lintegral_residual_congr order rank keyed selection input _
        (ENNRealMeasurable.mul (riseMeasurable.comp lowered) measurable)
        (ENNRealMeasurable.mul (ENNRealMeasurable.constant _ _) measurable)
        fun seen agrees => by rw [lowerSame table value seen agrees]).trans ?_
      exact lintegral_smul _ _ measurable
    refine (lintegral_congr _ inner).trans ?_
    exact lintegral_smul _ _ (aboveSection _)
  rw [left, rightStay, rightRise]
  have h1 := lintegral_residual_lower_congr order rank keyed selection staySelection key clamp
    equalStay reducedStayMeas
  have h2 := lintegral_residual_lower_congr order rank keyed selection riseSelection key clamp
    equalRise reducedRiseMeas
  rw [h1, h2]

/-- Two-branch franchise generalizing `Franchise` to discounted Pitman-Yor
stores where seating an observation at an existing table (`seatStay`) and
opening a new table rising to the parent (`seatRise`) produce distinct
posterior stores. -/
structure TwoBranchFranchise (keyed : Keyed keySpace)
    (cell : σ → Kernel (RecSource keySpace source target) target)
    (selection : ∀ store, Randomizer (cell store)) (input : α) (score : β → ENNReal) where
  /-- The key whose entry a key's cell reads, or none at a root. -/
  parent : κ → Option κ
  /-- A parent ranks below its child. -/
  lowers : ∀ key above, parent key = some above → order.lt (rank above) (rank key)
  /-- The store with the observation seated at an existing table at a key. -/
  seatStay : κ → σ → σ
  /-- The store with the observation opening a new table at a key and rising. -/
  seatRise : κ → σ → σ
  /-- The observation's score at what a root's cell reads. -/
  base : κ → σ → ENNReal
  /-- The mass of the observation that stays at the key. -/
  stay : κ → σ → ENNReal
  /-- The mass of the observation that rises to the parent, before its score. -/
  rise : κ → σ → ENNReal
  /-- The lower tables at which the cell's identity holds. -/
  valid : κ → Masked κ β → Prop
  /-- Seating in the stay branch changes the cell at that key alone. -/
  frameStay : ∀ key store entry, entry ≠ key → ∀ lower,
    cell store (entry, lower, input) = cell (seatStay key store) (entry, lower, input)
  /-- Seating in the rise branch changes the cell at that key alone. -/
  frameRise : ∀ key store entry, entry ≠ key → ∀ lower,
    cell store (entry, lower, input) = cell (seatRise key store) (entry, lower, input)
  /-- The discounted two-branch cell identity: weighting the cell by the
  observation's score yields the stay mass times the `seatStay` cell plus the
  risen mass times the `seatRise` cell. -/
  step : ∀ key store lower, valid key lower →
    (cell store (key, lower, input)).withDensity score =
      Measure.add
        (Measure.smul (stay key store)
          (cell (seatStay key store) (key, lower, input)))
        (Measure.smul
          (ENNReal.mul (rise key store)
            (parentScore score (base key store) (parent key) lower))
          (cell (seatRise key store) (key, lower, input)))
  /-- Almost every lower table of the table's law is one where the identity
  holds. -/
  support : ∀ key store,
    (tableLaw order rank keyed selection input store).AE
      (fun table => valid key (lowerTable order rank (rank key) table))

variable {order rank}

/-- Every single-branch `Franchise` (such as Dirichlet `d = 0`) embeds into
`TwoBranchFranchise` with `seatStay = seatRise = seat`. -/
@[expose] def Franchise.toTwoBranch
    (franchise : Franchise order rank keyed cell selection input score) :
    TwoBranchFranchise order rank keyed cell selection input score where
  parent := franchise.parent
  lowers := franchise.lowers
  seatStay := franchise.seat
  seatRise := franchise.seat
  base := franchise.base
  stay := franchise.stay
  rise := franchise.rise
  valid := franchise.valid
  frameStay := franchise.frame
  frameRise := franchise.frame
  step key store lower valid := by
    rw [franchise.step key store lower valid]
    apply Measure.ext
    intro set measurable
    rw [Measure.add_apply_measurable _ _ measurable,
      Measure.smul_apply_measurable _ _ measurable,
      Measure.smul_apply_measurable _ _ measurable,
      Measure.smul_apply_measurable _ _ measurable,
      ENNReal.mul_comm (ENNReal.add _ _), ENNReal.mul_add,
      ENNReal.mul_comm _ (franchise.stay _ _),
      ENNReal.mul_comm _ (ENNReal.mul (franchise.rise _ _) _)]
  support := franchise.support

/-- Two-branch ABSORB, one step. Scoring the observation at a key is the stay
mass times the table at `seatStay`, plus the rise mass times the table at
`seatRise` with the observation scored at the parent. -/
@[trust_claim] theorem TwoBranchFranchise.lintegral_absorb
    (franchise : TwoBranchFranchise order rank keyed cell selection input score)
    (scoreMeasurable : ENNRealMeasurable target score) (key : κ) (store : σ)
    {test : (κ → β) → ENNReal}
    (measurable : ENNRealMeasurable (Space.pi fun _ : κ => target) test) :
    lintegral (tableLaw order rank keyed selection input store)
        (fun table => ENNReal.mul (score (table key)) (test table)) =
      ENNReal.add
        (ENNReal.mul (franchise.stay key store)
          (lintegral (tableLaw order rank keyed selection input (franchise.seatStay key store)) test))
        (ENNReal.mul (franchise.rise key store)
          (lintegral (tableLaw order rank keyed selection input (franchise.seatRise key store))
            (fun table => ENNReal.mul
              (aboveScore score (franchise.base key store) (franchise.parent key) table)
              (test table)))) := by
  have aboveMeasurable := aboveScore_measurable (κ := κ) scoreMeasurable
    (franchise.base key store) (franchise.parent key)
  have tilted := lintegral_residual_tilt_two order rank keyed (selection store)
    (selection (franchise.seatStay key store))
    (selection (franchise.seatRise key store))
    (input := input) (fun _ => Sum.inl ()) key rfl
    (franchise.frameStay key store) (franchise.frameRise key store)
    scoreMeasurable
    (stayMass := fun _ => franchise.stay key store)
    (riseMass := fun lower => ENNReal.mul (franchise.rise key store)
      (parentScore score (franchise.base key store) (franchise.parent key) lower))
    (ENNRealMeasurable.constant _ _)
    (ENNRealMeasurable.mul (ENNRealMeasurable.constant _ _)
      (parentScore_measurable scoreMeasurable _ _))
    (franchise.support key store) (franchise.step key store) measurable
  refine tilted.trans ?_
  have first := lintegral_smul
    (residual order rank keyed (selection (franchise.seatStay key store)) (input, fun _ => Sum.inl ()))
    (franchise.stay key store) measurable
  have secondPoint : ∀ table : κ → β,
      ENNReal.mul
        (ENNReal.mul (franchise.rise key store)
          (parentScore score (franchise.base key store) (franchise.parent key)
            (lowerTable order rank (rank key) table)))
        (test table) =
      ENNReal.mul (franchise.rise key store)
        (ENNReal.mul (aboveScore score (franchise.base key store) (franchise.parent key) table)
          (test table)) := fun table => by
    rw [parentScore_lowerTable order rank score _ _ (rank key) (franchise.lowers key) table,
      ENNReal.mul_assoc]
  have second := (lintegral_congr _ secondPoint).trans
    (lintegral_smul
      (residual order rank keyed (selection (franchise.seatRise key store)) (input, fun _ => Sum.inl ()))
      (franchise.rise key store) (ENNRealMeasurable.mul aboveMeasurable measurable))
  exact first ▸ second ▸ rfl

/-- The table below a key has one law at a store and at `seatRise`, so what the
key's cell reads has one predictive mass. -/
theorem TwoBranchFranchise.lintegral_aboveScore
    (franchise : TwoBranchFranchise order rank keyed cell selection input score)
    (scoreMeasurable : ENNRealMeasurable target score) (key : κ) (store : σ) (base : ENNReal)
    (parent : Option κ)
    (below : ∀ above, parent = some above → order.lt (rank above) (rank key)) :
    lintegral (tableLaw order rank keyed selection input (franchise.seatRise key store))
        (aboveScore score base parent) =
      aboveMass base parent (predictive order rank keyed selection input score store) := by
  cases parent with
  | none =>
      show lintegral (tableLaw order rank keyed selection input (franchise.seatRise key store))
        (fun _ => base) = base
      rw [lintegral_const, (tableLaw_probability order rank keyed selection input _).univ_eq_one,
        ENNReal.mul_one]
  | some above =>
      have elim : ENNRealMeasurable (Space.sum (Space.discrete Unit) target)
          (Sum.elim (fun _ => ENNReal.zero) score) := fun threshold =>
        ⟨Space.discrete_measurable _, scoreMeasurable threshold⟩
      have shown : ∀ table : κ → β,
          Sum.elim (fun _ => ENNReal.zero) score
              (lowerTable order rank (rank key) table above) = score (table above) :=
        fun table => congrArg (Sum.elim (fun _ => ENNReal.zero) score)
          (lowerTable_below (below above rfl) table)
      have moved := lintegral_residual_lower_congr order rank keyed (selection store)
        (selection (franchise.seatRise key store)) (input := input) (rightInput := input) key
        (fun _ => Sum.inl ()) (franchise.frameRise key store)
        (function := fun lower => Sum.elim (fun _ => ENNReal.zero) score (lower above))
        (elim.comp (Space.coordinate_measurable
          (fun _ : κ => Space.sum (Space.discrete Unit) target) above))
      exact ((lintegral_congr
          (tableLaw order rank keyed selection input (franchise.seatRise key store)) shown).symm.trans
        moved.symm).trans
          (lintegral_congr (tableLaw order rank keyed selection input store) shown)

/-- Predictive recursion for any `TwoBranchFranchise`: the predictive mass at
a key equals `stay + rise * aboveMass base parent predictive`. -/
@[trust_claim] theorem TwoBranchFranchise.predictive_step
    (franchise : TwoBranchFranchise order rank keyed cell selection input score)
    (scoreMeasurable : ENNRealMeasurable target score) (key : κ) (store : σ) :
    predictive order rank keyed selection input score store key =
      ENNReal.add (franchise.stay key store)
        (ENNReal.mul (franchise.rise key store)
          (aboveMass (franchise.base key store) (franchise.parent key)
            (predictive order rank keyed selection input score store))) := by
  have absorbed := franchise.lintegral_absorb scoreMeasurable key store
    (test := fun _ => ENNReal.one) (ENNRealMeasurable.constant _ _)
  have left : lintegral (tableLaw order rank keyed selection input store)
      (fun table => ENNReal.mul (score (table key)) ENNReal.one) =
      predictive order rank keyed selection input score store key :=
    lintegral_congr _ fun table => ENNReal.mul_one _
  have whole : lintegral (tableLaw order rank keyed selection input (franchise.seatStay key store))
      (fun _ : κ → β => ENNReal.one) = ENNReal.one := by
    rw [lintegral_const, (tableLaw_probability order rank keyed selection input _).univ_eq_one,
      ENNReal.mul_one]
  have above : lintegral (tableLaw order rank keyed selection input (franchise.seatRise key store))
      (fun table => ENNReal.mul
        (aboveScore score (franchise.base key store) (franchise.parent key) table) ENNReal.one) =
      aboveMass (franchise.base key store) (franchise.parent key)
        (predictive order rank keyed selection input score store) :=
    (lintegral_congr _ fun table => ENNReal.mul_one _).trans
      (franchise.lintegral_aboveScore scoreMeasurable key store _ _ (franchise.lowers key))
  exact left.symm.trans (absorbed.trans (by rw [whole, above, ENNReal.mul_one]))

/-- The two-branch walk of an observation towards the root: staying seats via
`seatStay`, while rising seats via `seatRise` and climbs to the parent. -/
@[expose] noncomputable def TwoBranchFranchise.walk
    (franchise : TwoBranchFranchise order rank keyed cell selection input score)
    (test : (κ → β) → ENNReal) : Nat → κ → σ → ENNReal
  | 0, key, store => lintegral (tableLaw order rank keyed selection input store)
      (fun table => ENNReal.mul (score (table key)) (test table))
  | fuel + 1, key, store =>
      ENNReal.add
        (ENNReal.mul (franchise.stay key store)
          (lintegral (tableLaw order rank keyed selection input (franchise.seatStay key store)) test))
        (ENNReal.mul (franchise.rise key store)
          (climb (franchise.base key store) (franchise.parent key)
            (lintegral (tableLaw order rank keyed selection input (franchise.seatRise key store)) test)
            (fun above => franchise.walk test fuel above (franchise.seatRise key store))))

/-- Two-branch ABSORB walk: scoring the observation at a key equals its walk
towards the root across `stay` (`seatStay`) and `rise` (`seatRise`) branches. -/
@[trust_claim] theorem TwoBranchFranchise.lintegral_walk
    (franchise : TwoBranchFranchise order rank keyed cell selection input score)
    (scoreMeasurable : ENNRealMeasurable target score) {test : (κ → β) → ENNReal}
    (measurable : ENNRealMeasurable (Space.pi fun _ : κ => target) test) :
    ∀ (fuel : Nat) (key : κ) (store : σ),
      lintegral (tableLaw order rank keyed selection input store)
          (fun table => ENNReal.mul (score (table key)) (test table)) =
        franchise.walk test fuel key store
  | 0, _, _ => rfl
  | fuel + 1, key, store =>
      have risen : (fun above => lintegral
          (tableLaw order rank keyed selection input (franchise.seatRise key store))
          (fun table => ENNReal.mul (score (table above)) (test table))) =
          fun above => franchise.walk test fuel above (franchise.seatRise key store) :=
        funext fun above =>
          franchise.lintegral_walk scoreMeasurable measurable fuel above (franchise.seatRise key store)
      (franchise.lintegral_absorb scoreMeasurable key store measurable).trans
        (congrArg (fun mass => ENNReal.add
            (ENNReal.mul (franchise.stay key store)
              (lintegral (tableLaw order rank keyed selection input (franchise.seatStay key store)) test))
            (ENNReal.mul (franchise.rise key store) mass))
          ((lintegral_climb (franchise.base key store) (franchise.parent key)
              (tableLaw order rank keyed selection input (franchise.seatRise key store))
              measurable).trans
            (congrArg (climb (franchise.base key store) (franchise.parent key)
              (lintegral (tableLaw order rank keyed selection input (franchise.seatRise key store))
                test)) risen)))

end TwoBranch

end

end Probability.Measure.Exchangeable.Franchise
