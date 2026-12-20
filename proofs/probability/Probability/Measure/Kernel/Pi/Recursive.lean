module

public import Probability.Measure.Kernel.Pi.Basic
public import Probability.Measure.Kernel.Pi.Collapse
public import Probability.Measure.Kernel.Pi.Reads
public import Probability.Measure.Kernel.Measurable
public import Probability.Measure.Kernel.Product
public import Probability.Measure.Space.Sum
import Probability.Measure.Kernel.Product.Transport
import Probability.Measure.Integral.Lebesgue.Transport
import Probability.Measure.Integral.Lebesgue.Algebra
import Probability.Measure.Extended.Algebra.Binary

set_option autoImplicit false

/-!
# Countable tables whose entries read the entries of lower rank

A rank sends each key of a countable key type into a well-order. A body kernel
draws the entry at a key from the key, the input, and the table masked to the
keys of strictly lower rank. `piRec` builds the table from one sequence of
independent uniform seeds: each key pushes its own seed through the body's
randomizer at the masked table its lower keys produced.

A law on tables is layered when, at every rank, the entries of that rank are
independent given the lower table and each has the body's law there. `piRec` is
layered, and a layered probability law is unique, so `piRec` depends neither on
the randomizer nor on the key coding. When no key lies below another the table
is the product of the body's laws at the empty lower table.
-/

namespace Probability.Measure.Kernel
public section
open Probability.Real Probability.Measure.Real

universe u v w x y
variable {α : Type u} {κ : Type v} {β : Type w} {ι : Type x}
  {source : Space α} {keySpace : Space κ} {target : Space β}

attribute [local instance] Classical.propDecidable

/-- A linear order without infinite descending chains. -/
structure WellOrder (ι : Type x) where
  lt : ι → ι → Prop
  wf : WellFounded lt
  trans : ∀ {first second third}, lt first second → lt second third → lt first third
  total : ∀ first second, lt first second ∨ first = second ∨ lt second first

namespace WellOrder

theorem irrefl (order : WellOrder ι) (value : ι) : ¬order.lt value value :=
  order.wf.induction (C := fun value => ¬order.lt value value) value
    fun value previous self => previous value self self

/-- The natural numbers under their usual order. -/
@[expose] def nat : WellOrder Nat where
  lt := fun first second => first < second
  wf := Nat.lt_wfRel.wf
  trans := Nat.lt_trans
  total := Nat.lt_trichotomy

/-- Pairs ordered by the first component, then by the second. -/
@[expose] def lex {ι' : Type y} (outer : WellOrder ι) (inner : WellOrder ι') :
    WellOrder (ι × ι') where
  lt := fun first second =>
    outer.lt first.1 second.1 ∨ (first.1 = second.1 ∧ inner.lt first.2 second.2)
  wf := Subrelation.wf
    (r := Prod.Lex outer.lt inner.lt)
    (fun {first second} below => by
      obtain ⟨firstOuter, firstInner⟩ := first
      obtain ⟨secondOuter, secondInner⟩ := second
      rcases below with above | ⟨same, within⟩
      · exact Prod.Lex.left _ _ above
      · cases same
        exact Prod.Lex.right _ within)
    (Prod.lex ⟨outer.lt, outer.wf⟩ ⟨inner.lt, inner.wf⟩).wf
  trans := fun {first second third} lower upper => by
    rcases lower with above | ⟨same, within⟩
    · rcases upper with over | ⟨equal, _⟩
      · exact Or.inl (outer.trans above over)
      · exact Or.inl (equal ▸ above)
    · rcases upper with over | ⟨equal, further⟩
      · exact Or.inl (same ▸ over)
      · exact Or.inr ⟨same.trans equal, inner.trans within further⟩
  total := fun first second => by
    obtain ⟨firstOuter, firstInner⟩ := first
    obtain ⟨secondOuter, secondInner⟩ := second
    rcases outer.total firstOuter secondOuter with below | same | above
    · exact Or.inl (Or.inl below)
    · cases same
      rcases inner.total firstInner secondInner with below | same | above
      · exact Or.inl (Or.inr ⟨rfl, below⟩)
      · cases same
        exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, above⟩))
    · exact Or.inr (Or.inr (Or.inl above))

end WellOrder

/-- A table in which a key either is hidden or holds a value. -/
abbrev Masked (κ : Type v) (β : Type w) : Type (max v w) := κ → Sum Unit β

/-- The product space of masked tables. -/
abbrev maskedSpace (κ : Type v) (target : Space β) : Space (Masked κ β) :=
  Space.pi fun _ : κ => Space.sum (Space.discrete Unit) target

/-- A table masked to the keys of rank below `bound`. -/
@[expose] noncomputable def lowerTable (order : WellOrder ι) (rank : κ → ι) (bound : ι)
    (table : κ → β) : Masked κ β :=
  fun key => if order.lt (rank key) bound then Sum.inr (table key) else Sum.inl ()

theorem lowerTable_below {order : WellOrder ι} {rank : κ → ι} {bound : ι} {key : κ}
    (below : order.lt (rank key) bound) (table : κ → β) :
    lowerTable order rank bound table key = Sum.inr (table key) :=
  ite_eq_left below

theorem lowerTable_above {order : WellOrder ι} {rank : κ → ι} {bound : ι} {key : κ}
    (above : ¬order.lt (rank key) bound) (table : κ → β) :
    lowerTable order rank bound table key = Sum.inl () :=
  ite_eq_right above

/-- A family of tables is measurably masked when its visible entries are measurable. -/
theorem lowerTable_comp_measurable {γ : Type y} {domain : Space γ} (order : WellOrder ι)
    (rank : κ → ι) (bound : ι) {table : γ → κ → β}
    (measurable : ∀ key, order.lt (rank key) bound →
      MeasurableMap domain target (fun point => table point key)) :
    MeasurableMap domain (maskedSpace κ target)
      (fun point => lowerTable order rank bound (table point)) := by
  refine Space.pi_measurable fun key => ?_
  by_cases below : order.lt (rank key) bound
  · have same : (fun point => lowerTable order rank bound (table point) key) =
        fun point => Sum.inr (table point key) :=
      funext fun point => lowerTable_below below _
    have inner : MeasurableMap domain (Space.sum (Space.discrete Unit) target)
        (fun point => lowerTable order rank bound (table point) key) := by
      rw [same]
      exact MeasurableMap.comp (MeasurableMap.inr (Space.discrete Unit) target)
        (measurable key below)
    exact inner
  · have same : (fun point => lowerTable order rank bound (table point) key) =
        fun _ => Sum.inl () :=
      funext fun point => lowerTable_above below _
    have inner : MeasurableMap domain (Space.sum (Space.discrete Unit) target)
        (fun point => lowerTable order rank bound (table point) key) := by
      rw [same]
      exact MeasurableMap.constant _ _ _
    exact inner

theorem lowerTable_measurable (order : WellOrder ι) (rank : κ → ι) (bound : ι) :
    MeasurableMap (Space.pi fun _ : κ => target) (maskedSpace κ target)
      (lowerTable order rank bound) :=
  lowerTable_comp_measurable order rank bound (table := fun table => table)
    fun key _ => Space.coordinate_measurable (fun _ : κ => target) key

/-- What a recursive body reads: its key, the lower table, and the input. -/
abbrev RecSource (keySpace : Space κ) (source : Space α) (target : Space β) :
    Space (κ × Masked κ β × α) :=
  Space.product keySpace (Space.product (maskedSpace κ target) source)

/-- The whole table: each key draws from its seed at the table of its lower keys. -/
@[expose] noncomputable def recTable
    {body : Kernel (RecSource keySpace source target) target}
    (order : WellOrder ι) (rank : κ → ι) (encode : κ → Nat) (selection : Randomizer body)
    (pair : α × (Nat → UnitInterval)) : κ → β :=
  (InvImage.wf rank order.wf).fix fun key recurse =>
    selection.function
      ((key, (fun other => if below : order.lt (rank other) (rank key)
          then Sum.inr (recurse other below) else Sum.inl ()), pair.1),
        pair.2 (encode key))

/-- Each entry is the body's draw at the table masked to lower ranks. -/
theorem recTable_unfold
    {body : Kernel (RecSource keySpace source target) target}
    (order : WellOrder ι) (rank : κ → ι) (encode : κ → Nat) (selection : Randomizer body)
    (pair : α × (Nat → UnitInterval)) (key : κ) :
    recTable order rank encode selection pair key =
      selection.function
        ((key, lowerTable order rank (rank key) (recTable order rank encode selection pair),
          pair.1), pair.2 (encode key)) := by
  have same : (fun other => if below : order.lt (rank other) (rank key)
      then (Sum.inr (recTable order rank encode selection pair other) : Sum Unit β)
      else Sum.inl ()) =
      lowerTable order rank (rank key) (recTable order rank encode selection pair) := by
    funext other
    by_cases below : order.lt (rank other) (rank key)
    · rw [dite_eq_left below, lowerTable_below below]
    · rw [dite_eq_right below, lowerTable_above below]
  refine (WellFounded.fix_eq _ _ key).trans ?_
  show selection.function
      ((key, (fun other => if below : order.lt (rank other) (rank key)
          then (Sum.inr (recTable order rank encode selection pair other) : Sum Unit β)
          else Sum.inl ()), pair.1), pair.2 (encode key)) = _
  rw [same]

theorem recTable_coordinate_measurable
    {body : Kernel (RecSource keySpace source target) target}
    (order : WellOrder ι) (rank : κ → ι) (encode : κ → Nat) (selection : Randomizer body)
    (key : κ) :
    MeasurableMap (Space.product source (Space.pi fun _ : Nat => unitBorel)) target
      (fun pair => recTable order rank encode selection pair key) := by
  refine (InvImage.wf rank order.wf).induction
    (C := fun key => MeasurableMap (Space.product source (Space.pi fun _ : Nat => unitBorel))
      target (fun pair => recTable order rank encode selection pair key)) key ?_
  intro key previous
  have unfolded : (fun pair => recTable order rank encode selection pair key) =
      fun pair : α × (Nat → UnitInterval) => selection.function
        ((key, lowerTable order rank (rank key) (recTable order rank encode selection pair),
          pair.1), pair.2 (encode key)) :=
    funext fun pair => recTable_unfold order rank encode selection pair key
  have inner : MeasurableMap (Space.product source (Space.pi fun _ : Nat => unitBorel))
      (Space.product (RecSource keySpace source target) unitBorel)
      (fun pair => ((key, lowerTable order rank (rank key)
        (recTable order rank encode selection pair), pair.1), pair.2 (encode key))) :=
    Space.pair_measurable
      (Space.pair_measurable (MeasurableMap.constant _ keySpace key)
        (Space.pair_measurable
          (lowerTable_comp_measurable order rank (rank key)
            fun other below => previous other below)
          (Space.first_measurable source (Space.pi fun _ : Nat => unitBorel))))
      (MeasurableMap.comp
        (Space.coordinate_measurable (fun _ : Nat => unitBorel) (encode key))
        (Space.second_measurable source (Space.pi fun _ : Nat => unitBorel)))
  have composed : MeasurableMap (Space.product source (Space.pi fun _ : Nat => unitBorel)) target
      (fun pair => selection.function
        ((key, lowerTable order rank (rank key) (recTable order rank encode selection pair),
          pair.1), pair.2 (encode key))) :=
    MeasurableMap.comp selection.measurable inner
  show MeasurableMap (Space.product source (Space.pi fun _ : Nat => unitBorel)) target
    (fun pair => recTable order rank encode selection pair key)
  rw [unfolded]
  exact composed

theorem recTable_measurable
    {body : Kernel (RecSource keySpace source target) target}
    (order : WellOrder ι) (rank : κ → ι) (encode : κ → Nat) (selection : Randomizer body) :
    MeasurableMap (Space.product source (Space.pi fun _ : Nat => unitBorel))
      (Space.pi fun _ : κ => target) (recTable order rank encode selection) :=
  Space.pi_measurable fun key => recTable_coordinate_measurable order rank encode selection key

/-- The recursive table kernel of a randomized body under a rank. -/
@[expose] noncomputable def piRec
    {body : Kernel (RecSource keySpace source target) target}
    (order : WellOrder ι) (rank : κ → ι) (encode : κ → Nat) (selection : Randomizer body) :
    Kernel source (Space.pi fun _ : κ => target) :=
  ((Kernel.const source Memo.uniformSequence).attach
    (Kernel.IsSFinite.const source
      (Measure.SFinite.ofFinite Memo.uniformSequence_probability.to_finite))).map
    (recTable order rank encode selection) (recTable_measurable order rank encode selection)

theorem recTable_seed_measurable
    {body : Kernel (RecSource keySpace source target) target}
    (order : WellOrder ι) (rank : κ → ι) (encode : κ → Nat) (selection : Randomizer body)
    (input : α) :
    MeasurableMap (Space.pi fun _ : Nat => unitBorel) (Space.pi fun _ : κ => target)
      (fun seeds => recTable order rank encode selection (input, seeds)) :=
  MeasurableMap.comp (recTable_measurable order rank encode selection)
    (Kernel.pair_left_measurable (source := source)
      (target := Space.pi fun _ : Nat => unitBorel) input)

theorem piRec_apply
    {body : Kernel (RecSource keySpace source target) target}
    (order : WellOrder ι) (rank : κ → ι) (encode : κ → Nat) (selection : Randomizer body)
    (input : α) :
    piRec order rank encode selection input =
      Memo.uniformSequence.map (fun seeds => recTable order rank encode selection (input, seeds))
        (recTable_seed_measurable order rank encode selection input) :=
  Measure.map_comp Memo.uniformSequence (fun seeds => (input, seeds))
    (recTable order rank encode selection)
    (Kernel.pair_left_measurable (source := source)
      (target := Space.pi fun _ : Nat => unitBorel) input)
    (recTable_measurable order rank encode selection)

theorem piRec_probability
    {body : Kernel (RecSource keySpace source target) target}
    (order : WellOrder ι) (rank : κ → ι) (encode : κ → Nat) (selection : Randomizer body)
    (input : α) :
    (piRec order rank encode selection input).IsProbability := by
  rw [piRec_apply]
  exact Memo.uniformSequence_probability.map _ _

/-- An entry ignores the seed of every other key that is not below it. -/
theorem recTable_hidden
    {body : Kernel (RecSource keySpace source target) target}
    (order : WellOrder ι) (rank : κ → ι) (encode : κ → Nat)
    (injective : Function.Injective encode) (selection : Randomizer body) (input : α)
    (seeds : Nat → UnitInterval) {key : κ} (value : UnitInterval) (other : κ) :
    other ≠ key → ¬order.lt (rank key) (rank other) →
      recTable order rank encode selection (input, Pi.replace seeds (encode key) value) other =
        recTable order rank encode selection (input, seeds) other := by
  refine (InvImage.wf rank order.wf).induction
    (C := fun other => other ≠ key → ¬order.lt (rank key) (rank other) →
      recTable order rank encode selection (input, Pi.replace seeds (encode key) value) other =
        recTable order rank encode selection (input, seeds) other) other ?_
  intro other previous different notAbove
  have lower : lowerTable order rank (rank other)
      (recTable order rank encode selection (input, Pi.replace seeds (encode key) value)) =
      lowerTable order rank (rank other) (recTable order rank encode selection (input, seeds)) := by
    funext entry
    by_cases below : order.lt (rank entry) (rank other)
    · rw [lowerTable_below below, lowerTable_below below]
      exact congrArg Sum.inr (previous entry below (fun same => notAbove (same ▸ below))
        (fun above => notAbove (order.trans above below)))
    · rw [lowerTable_above below, lowerTable_above below]
  have read : Pi.replace seeds (encode key) value (encode other) = seeds (encode other) :=
    Pi.replace_other _ _ fun same => different (injective same)
  rw [recTable_unfold, recTable_unfold]
  show selection.function
      ((other, lowerTable order rank (rank other)
        (recTable order rank encode selection (input, Pi.replace seeds (encode key) value)),
        input), Pi.replace seeds (encode key) value (encode other)) =
    selection.function
      ((other, lowerTable order rank (rank other)
        (recTable order rank encode selection (input, seeds)), input), seeds (encode other))
  rw [lower, read]

/-- The table below a bound ignores the seed of every key not below it. -/
theorem lowerTable_hidden
    {body : Kernel (RecSource keySpace source target) target}
    (order : WellOrder ι) (rank : κ → ι) (encode : κ → Nat)
    (injective : Function.Injective encode) (selection : Randomizer body) (input : α)
    (seeds : Nat → UnitInterval) {key : κ} (bound : ι) (above : ¬order.lt (rank key) bound)
    (value : UnitInterval) :
    lowerTable order rank bound
        (recTable order rank encode selection (input, Pi.replace seeds (encode key) value)) =
      lowerTable order rank bound (recTable order rank encode selection (input, seeds)) := by
  funext entry
  by_cases below : order.lt (rank entry) bound
  · rw [lowerTable_below below, lowerTable_below below]
    exact congrArg Sum.inr (recTable_hidden order rank encode injective selection input seeds
      value entry (fun same => above (same ▸ below))
      (fun over => above (order.trans over below)))
  · rw [lowerTable_above below, lowerTable_above below]

private theorem rotate (first second third : ENNReal) :
    ENNReal.mul (ENNReal.mul first second) third =
      ENNReal.mul (ENNReal.mul second third) first := by
  rw [ENNReal.mul_comm first second, ENNReal.mul_assoc, ENNReal.mul_comm first third,
    ← ENNReal.mul_assoc]

/-- Under the seed law, the entries at one rank integrate as independent draws
from the body at the lower table, against any weight that ignores their seeds. -/
theorem lintegral_layer
    {body : Kernel (RecSource keySpace source target) target}
    (order : WellOrder ι) (rank : κ → ι) (encode : κ → Nat)
    (injective : Function.Injective encode)
    (selection : Randomizer body) (bound : ι) (input : α)
    {keys : List κ} (distinctKeys : keys.Nodup) (level : ∀ key ∈ keys, rank key = bound)
    {functions : κ → β → ENNReal}
    (measurable : ∀ key ∈ keys, ENNRealMeasurable target (functions key))
    {weight : (Nat → UnitInterval) → ENNReal}
    (weightMeasurable : ENNRealMeasurable (Space.pi fun _ : Nat => unitBorel) weight)
    (hidden : ∀ key ∈ keys, ∀ seeds value,
      weight (Pi.replace seeds (encode key) value) = weight seeds) :
    lintegral Memo.uniformSequence (fun seeds => ENNReal.mul (weight seeds)
        (Pi.massProduct keys fun key =>
          functions key (recTable order rank encode selection (input, seeds) key))) =
      lintegral Memo.uniformSequence (fun seeds => ENNReal.mul (weight seeds)
        (Pi.massProduct keys fun key =>
          lintegral (body (key, lowerTable order rank bound
            (recTable order rank encode selection (input, seeds)), input))
            (functions key))) := by
  induction keys generalizing weight with
  | nil => rfl
  | cons key rest induction =>
      have split := List.nodup_cons.mp distinctKeys
      have keyLevel : rank key = bound := level key (List.Mem.head _)
      have restLevel : ∀ other ∈ rest, rank other = bound :=
        fun other member => level other (List.Mem.tail _ member)
      have restMeasurable : ∀ other ∈ rest, ENNRealMeasurable target (functions other) :=
        fun other member => measurable other (List.Mem.tail _ member)
      have keyMeasurable : ENNRealMeasurable target (functions key) :=
        measurable key (List.Mem.head _)
      have seedSFinite : Measure.SFinite Memo.uniformSequence :=
        Measure.SFinite.ofFinite Memo.uniformSequence_probability.to_finite
      have uniformSFinite : Measure.SFinite uniform01 :=
        Measure.SFinite.ofFinite uniform01_isProbability.to_finite
      let lower : (Nat → UnitInterval) → Masked κ β :=
        fun seeds => lowerTable order rank bound
          (recTable order rank encode selection (input, seeds))
      have stageMeasurable : MeasurableMap (Space.pi fun _ : Nat => unitBorel)
          (maskedSpace κ target) lower :=
        MeasurableMap.comp (lowerTable_measurable order rank bound)
          (recTable_seed_measurable order rank encode selection input)
      let drawn : UnitInterval → (Nat → UnitInterval) → ENNReal :=
        fun value seeds => functions key (selection.function ((key, lower seeds, input), value))
      let tail : (Nat → UnitInterval) → ENNReal :=
        fun seeds => Pi.massProduct rest fun other =>
          functions other (recTable order rank encode selection (input, seeds) other)
      let settled : (Nat → UnitInterval) → ENNReal :=
        fun seeds => Pi.massProduct rest fun other =>
          lintegral (body (other, lower seeds, input)) (functions other)
      have sourceMeasurable : MeasurableMap
          (Space.product unitBorel (Space.pi fun _ : Nat => unitBorel))
          (Space.product (RecSource keySpace source target) unitBorel)
          (fun pair => ((key, lower pair.2, input), pair.1)) :=
        Space.pair_measurable
          (Space.pair_measurable (MeasurableMap.constant _ keySpace key)
            (Space.pair_measurable
              (MeasurableMap.comp stageMeasurable (Space.second_measurable _ _))
              (MeasurableMap.constant _ source input)))
          (Space.first_measurable _ _)
      have drawnMeasurable : ENNRealMeasurable
          (Space.product unitBorel (Space.pi fun _ : Nat => unitBorel))
          (fun pair => drawn pair.1 pair.2) :=
        keyMeasurable.comp (MeasurableMap.comp selection.measurable sourceMeasurable)
      have drawnSlice : ∀ value, ENNRealMeasurable (Space.pi fun _ : Nat => unitBorel)
          (drawn value) := fun value =>
        drawnMeasurable.comp (Kernel.pair_left_measurable (source := unitBorel)
          (target := Space.pi fun _ : Nat => unitBorel) value)
      have tailMeasurable : ENNRealMeasurable (Space.pi fun _ : Nat => unitBorel) tail :=
        Pi.massProduct_measurable rest fun other member =>
          (restMeasurable other member).comp
            (MeasurableMap.comp (Space.coordinate_measurable (fun _ : κ => target) other)
              (recTable_seed_measurable order rank encode selection input))
      have settledMeasurable : ENNRealMeasurable (Space.pi fun _ : Nat => unitBorel) settled :=
        Pi.massProduct_measurable rest fun other member =>
          (Kernel.lintegral_measurable body (restMeasurable other member)).comp
            (Space.pair_measurable (MeasurableMap.constant _ keySpace other)
              (Space.pair_measurable stageMeasurable (MeasurableMap.constant _ source input)))
      have lowerHidden : ∀ other, rank other = bound → ∀ seeds value,
          lower (Pi.replace seeds (encode other) value) = lower seeds :=
        fun other atLevel seeds value =>
          lowerTable_hidden order rank encode injective selection input seeds bound
            (fun below => order.irrefl bound (by rw [atLevel] at below; exact below)) value
      have atKey : ∀ seeds, recTable order rank encode selection (input, seeds) key =
          selection.function ((key, lower seeds, input), seeds (encode key)) := by
        intro seeds
        rw [recTable_unfold, keyLevel]
      have read := Pi.IsProduct.lintegral_read Memo.uniformSequence_isProduct (encode key)
        seedSFinite uniformSFinite
        (function := fun pair =>
          ENNReal.mul (ENNReal.mul (drawn pair.1 pair.2) (weight pair.2)) (tail pair.2))
        (ENNRealMeasurable.mul
          (ENNRealMeasurable.mul drawnMeasurable
            (weightMeasurable.comp (Space.second_measurable _ _)))
          (tailMeasurable.comp (Space.second_measurable _ _)))
        (fun value seeds => by
          show ENNReal.mul (ENNReal.mul
              (functions key (selection.function
                ((key, lower (Pi.replace seeds (encode key) value), input), value)))
              (weight (Pi.replace seeds (encode key) value)))
              (Pi.massProduct rest fun other => functions other
                (recTable order rank encode selection
                  (input, Pi.replace seeds (encode key) value) other)) = _
          rw [lowerHidden key keyLevel, hidden key (List.Mem.head _)]
          exact congrArg _ (Pi.massProduct_congr fun other member => by
            rw [recTable_hidden order rank encode injective selection input seeds value other
              (fun same => split.1 (by rw [← same]; exact member))
              (fun below => order.irrefl bound
                (by rw [keyLevel, restLevel other member] at below; exact below))]))
      calc lintegral Memo.uniformSequence (fun seeds => ENNReal.mul (weight seeds)
              (Pi.massProduct (key :: rest) fun other =>
                functions other (recTable order rank encode selection (input, seeds) other)))
          = lintegral Memo.uniformSequence (fun seeds =>
              ENNReal.mul (ENNReal.mul (drawn (seeds (encode key)) seeds) (weight seeds))
                (tail seeds)) := by
            apply lintegral_congr
            intro seeds
            rw [Pi.massProduct_cons, atKey seeds, ← ENNReal.mul_assoc,
              ENNReal.mul_comm (weight seeds)]
        _ = lintegral uniform01 (fun value => lintegral Memo.uniformSequence fun seeds =>
              ENNReal.mul (ENNReal.mul (drawn value seeds) (weight seeds)) (tail seeds)) := read
        _ = lintegral uniform01 (fun value => lintegral Memo.uniformSequence fun seeds =>
              ENNReal.mul (ENNReal.mul (drawn value seeds) (weight seeds)) (settled seeds)) := by
            apply lintegral_congr
            intro value
            exact induction split.2 restLevel restMeasurable
              (weight := fun seeds => ENNReal.mul (drawn value seeds) (weight seeds))
              ((drawnSlice value).mul weightMeasurable)
              (fun other member seeds replaced => by
                show ENNReal.mul
                    (functions key (selection.function
                      ((key, lower (Pi.replace seeds (encode other) replaced), input), value)))
                    (weight (Pi.replace seeds (encode other) replaced)) = _
                rw [lowerHidden other (restLevel other member),
                  hidden other (List.Mem.tail _ member)])
        _ = lintegral Memo.uniformSequence (fun seeds => lintegral uniform01 fun value =>
              ENNReal.mul (ENNReal.mul (drawn value seeds) (weight seeds)) (settled seeds)) := by
            have joint : ENNRealMeasurable
                (Space.product (Space.pi fun _ : Nat => unitBorel) unitBorel)
                (fun pair : (Nat → UnitInterval) × UnitInterval =>
                  ENNReal.mul (ENNReal.mul (drawn pair.2 pair.1) (weight pair.1))
                    (settled pair.1)) :=
              ENNRealMeasurable.mul
                (ENNRealMeasurable.mul
                  (drawnMeasurable.comp (Space.swap_measurable _ _))
                  (weightMeasurable.comp (Space.first_measurable _ _)))
                (settledMeasurable.comp (Space.first_measurable _ _))
            exact (lintegral_prod_symm Memo.uniformSequence uniform01 seedSFinite uniformSFinite
              joint).symm.trans
              (lintegral_prod Memo.uniformSequence uniform01 uniformSFinite joint)
        _ = lintegral Memo.uniformSequence (fun seeds => ENNReal.mul (weight seeds)
              (Pi.massProduct (key :: rest) fun other =>
                lintegral (body (other, lower seeds, input)) (functions other))) := by
            apply lintegral_congr
            intro seeds
            have inner : lintegral uniform01 (fun value => drawn value seeds) =
                lintegral (body (key, lower seeds, input)) (functions key) :=
              ((congrArg (fun law => lintegral law (functions key))
                (selection.law (key, lower seeds, input))).symm.trans
                (lintegral_map uniform01 _ _ keyMeasurable)).symm
            rw [lintegral_congr uniform01 fun value =>
                rotate (drawn value seeds) (weight seeds) (settled seeds),
              lintegral_smul _ _ (keyMeasurable.comp
                (selection.fiber_measurable (key, lower seeds, input))),
              inner, Pi.massProduct_cons, ENNReal.mul_assoc,
              ENNReal.mul_comm (settled seeds)]

/-- At every rank, the entries of that rank are independent given the lower
table, and each has the body's law there. -/
@[expose] def IsLayered (order : WellOrder ι) (rank : κ → ι)
    (body : Kernel (RecSource keySpace source target) target) (input : α)
    (measure : Measure (Space.pi fun _ : κ => target)) : Prop :=
  ∀ (bound : ι) (keys : List κ), keys.Nodup → (∀ key ∈ keys, rank key = bound) →
    ∀ functions : κ → β → ENNReal,
      (∀ key ∈ keys, ENNRealMeasurable target (functions key)) →
      ∀ test : Masked κ β → ENNReal, ENNRealMeasurable (maskedSpace κ target) test →
        lintegral measure (fun table => ENNReal.mul (test (lowerTable order rank bound table))
            (Pi.massProduct keys fun key => functions key (table key))) =
          lintegral measure (fun table => ENNReal.mul (test (lowerTable order rank bound table))
            (Pi.massProduct keys fun key =>
              lintegral (body (key, lowerTable order rank bound table, input)) (functions key)))

/-- The recursive table kernel is layered. -/
theorem piRec_isLayered
    {body : Kernel (RecSource keySpace source target) target}
    (order : WellOrder ι) (rank : κ → ι) (encode : κ → Nat)
    (injective : Function.Injective encode)
    (selection : Randomizer body) (input : α) :
    IsLayered order rank body input (piRec order rank encode selection input) := by
  intro bound keys distinctKeys level functions measurable test testMeasurable
  have leftMeasurable : ENNRealMeasurable (Space.pi fun _ : κ => target)
      (fun table => ENNReal.mul (test (lowerTable order rank bound table))
        (Pi.massProduct keys fun key => functions key (table key))) :=
    ENNRealMeasurable.mul (testMeasurable.comp (lowerTable_measurable order rank bound))
      (Pi.massProduct_measurable keys fun key member =>
        (measurable key member).comp (Space.coordinate_measurable (fun _ : κ => target) key))
  have rightMeasurable : ENNRealMeasurable (Space.pi fun _ : κ => target)
      (fun table => ENNReal.mul (test (lowerTable order rank bound table))
        (Pi.massProduct keys fun key =>
          lintegral (body (key, lowerTable order rank bound table, input)) (functions key))) :=
    ENNRealMeasurable.mul (testMeasurable.comp (lowerTable_measurable order rank bound))
      (Pi.massProduct_measurable keys fun key member =>
        (Kernel.lintegral_measurable body (measurable key member)).comp
          (Space.pair_measurable (MeasurableMap.constant _ keySpace key)
            (Space.pair_measurable (lowerTable_measurable order rank bound)
              (MeasurableMap.constant _ source input))))
  have layer := lintegral_layer order rank encode injective selection bound input distinctKeys
    level measurable
    (weight := fun seeds => test (lowerTable order rank bound
      (recTable order rank encode selection (input, seeds))))
    (testMeasurable.comp (MeasurableMap.comp (lowerTable_measurable order rank bound)
      (recTable_seed_measurable order rank encode selection input)))
    (fun key member seeds value => congrArg test
      (lowerTable_hidden order rank encode injective selection input seeds bound
        (fun below => order.irrefl bound
          (by rw [level key member] at below; exact below)) value))
  rw [piRec_apply, lintegral_map _ _ _ leftMeasurable, lintegral_map _ _ _ rightMeasurable]
  exact layer

namespace IsLayered

variable {order : WellOrder ι} {rank : κ → ι}
  {body : Kernel (RecSource keySpace source target) target} {input : α}

/-- Given the table below a key's rank, the entry at the key has the body's law. -/
theorem lintegral_coordinate {measure : Measure (Space.pi fun _ : κ => target)}
    (layered : IsLayered order rank body input measure) (key : κ)
    {function : β → ENNReal} (measurable : ENNRealMeasurable target function)
    {test : Masked κ β → ENNReal}
    (testMeasurable : ENNRealMeasurable (maskedSpace κ target) test) :
    lintegral measure (fun table =>
        ENNReal.mul (test (lowerTable order rank (rank key) table)) (function (table key))) =
      lintegral measure (fun table =>
        ENNReal.mul (test (lowerTable order rank (rank key) table))
          (lintegral (body (key, lowerTable order rank (rank key) table, input)) function)) := by
  have law := layered (rank key) [key] (List.Pairwise.cons (fun _ member => nomatch member)
    List.Pairwise.nil) (fun other member => by rw [List.mem_singleton.mp member])
    (fun _ => function) (fun _ _ => measurable) test testMeasurable
  simpa only [Pi.massProduct_cons, Pi.massProduct_nil, ENNReal.mul_one] using law

/-- A layered law's mass on a cylinder whose keys have rank at most `top` is an
integral over the table below `top` that the law enters only through that
lower table. -/
theorem cylinder {measure : Measure (Space.pi fun _ : κ => target)}
    (layered : IsLayered order rank body input measure) (top : ι)
    {keys : List κ} (distinctKeys : keys.Nodup)
    (bounded : ∀ key ∈ keys, rank key = top ∨ order.lt (rank key) top)
    {sets : κ → Set β} (setsMeasurable : ∀ key ∈ keys, target.Measurable (sets key)) :
    measure (Pi.cylinder keys sets) =
      lintegral (measure.map (lowerTable order rank top) (lowerTable_measurable order rank top))
        (fun lower => ENNReal.mul
          (Pi.massProduct (keys.filter fun key => !decide (rank key = top)) fun key =>
            ennrealIndicator (Sum.elim (fun _ => False) (sets key)) (fun _ => ENNReal.one)
              (lower key))
          (Pi.massProduct (keys.filter fun key => decide (rank key = top)) fun key =>
            lintegral (body (key, lower, input))
              (ennrealIndicator (sets key) fun _ => ENNReal.one))) := by
  let layer := keys.filter fun key => decide (rank key = top)
  let others := keys.filter fun key => !decide (rank key = top)
  let inside : κ → β → ENNReal := fun key => ennrealIndicator (sets key) fun _ => ENNReal.one
  let test : Masked κ β → ENNReal := fun lower =>
    Pi.massProduct others fun key =>
      ennrealIndicator (Sum.elim (fun _ => False) (sets key)) (fun _ => ENNReal.one) (lower key)
  have layerLevel : ∀ key ∈ layer, rank key = top :=
    fun key member => of_decide_eq_true (List.mem_filter.mp member).2
  have layerDistinct : layer.Nodup := List.Pairwise.filter _ distinctKeys
  have layerMeasurable : ∀ key ∈ layer, ENNRealMeasurable target (inside key) :=
    fun key member => ENNRealMeasurable.indicator
      (setsMeasurable key (List.mem_filter.mp member).1)
      (ENNRealMeasurable.constant target ENNReal.one)
  have testMeasurable : ENNRealMeasurable (maskedSpace κ target) test :=
    Pi.massProduct_measurable others fun key member =>
      (ENNRealMeasurable.indicator
        (show (Space.sum (Space.discrete Unit) target).Measurable
            (Sum.elim (fun _ => False) (sets key)) from
          ⟨Space.discrete_measurable _, setsMeasurable key (List.mem_filter.mp member).1⟩)
        (ENNRealMeasurable.constant _ ENNReal.one)).comp
        (Space.coordinate_measurable (fun _ : κ => Space.sum (Space.discrete Unit) target) key)
  have settledMeasurable : ENNRealMeasurable (maskedSpace κ target) (fun lower =>
      ENNReal.mul (test lower) (Pi.massProduct layer fun key =>
        lintegral (body (key, lower, input)) (inside key))) :=
    ENNRealMeasurable.mul testMeasurable (Pi.massProduct_measurable layer fun key member =>
      (Kernel.lintegral_measurable body (layerMeasurable key member)).comp
        (Space.pair_measurable (MeasurableMap.constant _ keySpace key)
          (Space.pair_measurable (MeasurableMap.identity _)
            (MeasurableMap.constant _ source input))))
  have pointwise : ∀ table : κ → β,
      ennrealIndicator (Pi.cylinder keys sets) (fun _ => ENNReal.one) table =
        ENNReal.mul (test (lowerTable order rank top table))
          (Pi.massProduct layer fun key => inside key (table key)) := by
    intro table
    have product := Pi.massProduct_indicator keys sets (fun _ _ => ENNReal.one) table
    simp only [Pi.massProduct_one] at product
    have othersEqual : (Pi.massProduct others fun key =>
        ennrealIndicator (sets key) (fun _ => ENNReal.one) (table key)) =
        test (lowerTable order rank top table) :=
      Pi.massProduct_congr fun key member => by
        have parts := List.mem_filter.mp member
        have different : rank key ≠ top := by simpa using parts.2
        have below : order.lt (rank key) top :=
          (bounded key parts.1).resolve_left different
        show ennrealIndicator (sets key) (fun _ => ENNReal.one) (table key) =
          ennrealIndicator (Sum.elim (fun _ => False) (sets key)) (fun _ => ENNReal.one)
            (lowerTable order rank top table key)
        rw [lowerTable_below below]
        rfl
    rw [← product, Pi.massProduct_perm
      (List.filter_append_perm (fun key => decide (rank key = top)) keys).symm,
      Pi.massProduct_append]
    exact (congrArg (ENNReal.mul _) othersEqual).trans (ENNReal.mul_comm _ _)
  calc measure (Pi.cylinder keys sets)
      = lintegral measure (ennrealIndicator (Pi.cylinder keys sets) fun _ => ENNReal.one) :=
        apply_eq_lintegral_indicator _ (Pi.cylinder_measurable setsMeasurable)
    _ = lintegral measure (fun table => ENNReal.mul (test (lowerTable order rank top table))
          (Pi.massProduct layer fun key => inside key (table key))) :=
        lintegral_congr measure pointwise
    _ = lintegral measure (fun table => ENNReal.mul (test (lowerTable order rank top table))
          (Pi.massProduct layer fun key =>
            lintegral (body (key, lowerTable order rank top table, input)) (inside key))) :=
        layered top layer layerDistinct layerLevel inside layerMeasurable test testMeasurable
    _ = lintegral (measure.map (lowerTable order rank top) (lowerTable_measurable order rank top))
          (fun lower => ENNReal.mul (test lower) (Pi.massProduct layer fun key =>
            lintegral (body (key, lower, input)) (inside key))) :=
        (lintegral_map _ _ _ settledMeasurable).symm

end IsLayered

private theorem exists_top (order : WellOrder ι) (rank : κ → ι) (key : κ) (rest : List κ) :
    ∃ top, (∃ member ∈ key :: rest, rank member = top) ∧
      ∀ other ∈ key :: rest, rank other = top ∨ order.lt (rank other) top := by
  induction rest with
  | nil =>
      refine ⟨rank key, ⟨key, List.Mem.head _, rfl⟩, fun other member => ?_⟩
      rw [List.mem_singleton.mp member]
      exact Or.inl rfl
  | cons next rest induction =>
      obtain ⟨top, ⟨witness, inside, equal⟩, bounded⟩ := induction
      have keep : ∀ other, other ∈ key :: rest → other ∈ key :: next :: rest := by
        intro other member
        rcases List.mem_cons.mp member with same | later
        · exact same ▸ List.Mem.head _
        · exact List.Mem.tail _ (List.Mem.tail _ later)
      have split : ∀ other, other ∈ key :: next :: rest →
          other = next ∨ other ∈ key :: rest := by
        intro other member
        rcases List.mem_cons.mp member with same | later
        · exact Or.inr (same ▸ List.Mem.head _)
        · rcases List.mem_cons.mp later with same | further
          · exact Or.inl same
          · exact Or.inr (List.Mem.tail _ further)
      rcases order.total (rank next) top with below | same | above
      · refine ⟨top, ⟨witness, keep witness inside, equal⟩, fun other member => ?_⟩
        rcases split other member with same | earlier
        · exact Or.inr (same ▸ below)
        · exact bounded other earlier
      · refine ⟨top, ⟨witness, keep witness inside, equal⟩, fun other member => ?_⟩
        rcases split other member with equalNext | earlier
        · exact Or.inl (equalNext ▸ same)
        · exact bounded other earlier
      · refine ⟨rank next, ⟨next, List.Mem.tail _ (List.Mem.head _), rfl⟩,
          fun other member => ?_⟩
        rcases split other member with same | earlier
        · exact Or.inl (congrArg rank same)
        · rcases bounded other earlier with atTop | under
          · exact Or.inr (atTop ▸ above)
          · exact Or.inr (order.trans under above)

private theorem lower_agree
    {order : WellOrder ι} {rank : κ → ι}
    {left right : Measure (Space.pi fun _ : κ => target)}
    (leftProbability : left.IsProbability) (rightProbability : right.IsProbability)
    (bound : ι)
    (previous : ∀ top, order.lt top bound → ∀ keys : List κ, keys.Nodup →
      (∀ key ∈ keys, rank key = top ∨ order.lt (rank key) top) →
      ∀ sets : κ → Set β, (∀ key ∈ keys, target.Measurable (sets key)) →
        left (Pi.cylinder keys sets) = right (Pi.cylinder keys sets)) :
    left.map (lowerTable order rank bound) (lowerTable_measurable order rank bound) =
      right.map (lowerTable order rank bound) (lowerTable_measurable order rank bound) := by
  apply Measure.ext_of_generate (Pi.cylinders κ (Space.sum (Space.discrete Unit) target))
    Pi.cylinders_generate Pi.cylinders_pi Pi.cylinders_univ
    (leftProbability.map _ _).to_finite (rightProbability.map _ _).to_finite
  intro set member
  obtain ⟨keys, sets, setsMeasurable, rfl⟩ := member
  rw [Measure.map_apply _ _ _ (Pi.cylinder_measurable setsMeasurable),
    Measure.map_apply _ _ _ (Pi.cylinder_measurable setsMeasurable)]
  let visible := (Pi.distinct keys).filter fun key => decide (order.lt (rank key) bound)
  let inner : κ → Set β := fun key => Set.preimage Sum.inr (sets key)
  have visibleDistinct : visible.Nodup := List.Pairwise.filter _ (Pi.nodup_distinct keys)
  have innerMeasurable : ∀ key ∈ visible, target.Measurable (inner key) :=
    fun key member =>
      (setsMeasurable key (Pi.mem_distinct.mp (List.mem_filter.mp member).1)).2
  by_cases hidden : ∀ key ∈ keys, ¬order.lt (rank key) bound → sets key (Sum.inl ())
  · have equal : Set.preimage (lowerTable order rank bound) (Pi.cylinder keys sets) =
        Pi.cylinder visible inner := by
      apply Set.ext
      intro table
      constructor
      · intro inside key member
        have parts := List.mem_filter.mp member
        have below : order.lt (rank key) bound := of_decide_eq_true parts.2
        have read : sets key (lowerTable order rank bound table key) :=
          inside key (Pi.mem_distinct.mp parts.1)
        rw [lowerTable_below below] at read
        exact read
      · intro inside key member
        show sets key (lowerTable order rank bound table key)
        by_cases below : order.lt (rank key) bound
        · rw [lowerTable_below below]
          exact inside key (List.mem_filter.mpr
            ⟨Pi.mem_distinct.mpr member, decide_eq_true below⟩)
        · rw [lowerTable_above below]
          exact hidden key member below
    rw [equal]
    by_cases empty : visible = []
    · rw [empty, Pi.cylinder_nil, leftProbability.univ_eq_one, rightProbability.univ_eq_one]
    · obtain ⟨key, rest, shape⟩ := List.exists_cons_of_ne_nil empty
      obtain ⟨top, ⟨witness, inside, equal⟩, bounded⟩ := exists_top order rank key rest
      rw [← shape] at inside bounded
      have below : order.lt top bound :=
        equal ▸ of_decide_eq_true (List.mem_filter.mp inside).2
      exact previous top below visible visibleDistinct bounded inner innerMeasurable
  · have none : Set.preimage (lowerTable order rank bound) (Pi.cylinder keys sets) =
        Set.empty := by
      apply Set.ext
      intro table
      constructor
      · intro inside
        exact hidden fun key member above => by
          have read : sets key (lowerTable order rank bound table key) := inside key member
          rw [lowerTable_above above] at read
          exact read
      · exact False.elim
    rw [none, Measure.empty_apply, Measure.empty_apply]

namespace IsLayered

variable {order : WellOrder ι} {rank : κ → ι}
  {body : Kernel (RecSource keySpace source target) target} {input : α}
  {left right : Measure (Space.pi fun _ : κ => target)}

/-- Layered probability laws agree on every cylinder. -/
theorem cylinder_eq
    (leftLayered : IsLayered order rank body input left)
    (rightLayered : IsLayered order rank body input right)
    (leftProbability : left.IsProbability) (rightProbability : right.IsProbability)
    (top : ι) :
    ∀ keys : List κ, keys.Nodup →
      (∀ key ∈ keys, rank key = top ∨ order.lt (rank key) top) →
      ∀ sets : κ → Set β, (∀ key ∈ keys, target.Measurable (sets key)) →
        left (Pi.cylinder keys sets) = right (Pi.cylinder keys sets) := by
  refine order.wf.induction (C := fun top => ∀ keys : List κ, keys.Nodup →
      (∀ key ∈ keys, rank key = top ∨ order.lt (rank key) top) →
      ∀ sets : κ → Set β, (∀ key ∈ keys, target.Measurable (sets key)) →
        left (Pi.cylinder keys sets) = right (Pi.cylinder keys sets)) top ?_
  intro top previous keys distinctKeys bounded sets setsMeasurable
  rw [leftLayered.cylinder top distinctKeys bounded setsMeasurable,
    rightLayered.cylinder top distinctKeys bounded setsMeasurable,
    lower_agree leftProbability rightProbability top previous]

/-- Layered probability laws agree on the table below every bound. -/
theorem lower_eq
    (leftLayered : IsLayered order rank body input left)
    (rightLayered : IsLayered order rank body input right)
    (leftProbability : left.IsProbability) (rightProbability : right.IsProbability)
    (bound : ι) :
    left.map (lowerTable order rank bound) (lowerTable_measurable order rank bound) =
      right.map (lowerTable order rank bound) (lowerTable_measurable order rank bound) :=
  lower_agree leftProbability rightProbability bound
    fun top _ => cylinder_eq leftLayered rightLayered leftProbability rightProbability top

/-- A layered probability law is unique. -/
theorem ext
    (leftLayered : IsLayered order rank body input left)
    (rightLayered : IsLayered order rank body input right)
    (leftProbability : left.IsProbability) (rightProbability : right.IsProbability) :
    left = right := by
  apply Measure.ext_of_generate (Pi.cylinders κ target) Pi.cylinders_generate Pi.cylinders_pi
    Pi.cylinders_univ leftProbability.to_finite rightProbability.to_finite
  intro set member
  obtain ⟨keys, sets, setsMeasurable, rfl⟩ := member
  rw [← Pi.cylinder_distinct keys sets]
  by_cases empty : Pi.distinct keys = []
  · rw [empty, Pi.cylinder_nil, leftProbability.univ_eq_one, rightProbability.univ_eq_one]
  · obtain ⟨key, rest, shape⟩ := List.exists_cons_of_ne_nil empty
    obtain ⟨top, _, bounded⟩ := exists_top order rank key rest
    rw [← shape] at bounded
    exact cylinder_eq leftLayered rightLayered leftProbability rightProbability top _
      (Pi.nodup_distinct keys) bounded sets
      fun key member => setsMeasurable key (Pi.mem_distinct.mp member)

/-- When no key lies below another, a layered probability law is the product
of the body's laws at the empty lower table. -/
theorem isProduct_of_flat {measure : Measure (Space.pi fun _ : κ => target)}
    (layered : IsLayered order rank body input measure) (probability : measure.IsProbability)
    (flat : ∀ key other, ¬order.lt (rank other) (rank key)) :
    Pi.IsProduct measure fun key => body (key, (fun _ => Sum.inl ()), input) := by
  intro keys distinctKeys sets setsMeasurable
  cases keys with
  | nil =>
      rw [Pi.cylinder_nil, probability.univ_eq_one]
      rfl
  | cons head rest =>
      have level : ∀ key ∈ head :: rest, rank key = rank head := fun key _ => by
        rcases order.total (rank key) (rank head) with below | same | above
        · exact absurd below (flat head key)
        · exact same
        · exact absurd above (flat key head)
      have hiddenAll : ∀ table : κ → β,
          lowerTable order rank (rank head) table = fun _ => Sum.inl () :=
        fun table => funext fun key => lowerTable_above (flat head key) table
      have law := layered (rank head) (head :: rest) distinctKeys level
        (fun key => ennrealIndicator (sets key) fun _ => ENNReal.one)
        (fun key member => ENNRealMeasurable.indicator (setsMeasurable key member)
          (ENNRealMeasurable.constant _ ENNReal.one))
        (fun _ => ENNReal.one) (ENNRealMeasurable.constant _ ENNReal.one)
      rw [apply_eq_lintegral_indicator measure (Pi.cylinder_measurable setsMeasurable)]
      calc lintegral measure
              (ennrealIndicator (Pi.cylinder (head :: rest) sets) fun _ => ENNReal.one)
          = lintegral measure (fun table => ENNReal.mul ENNReal.one
              (Pi.massProduct (head :: rest) fun key =>
                ennrealIndicator (sets key) (fun _ => ENNReal.one) (table key))) := by
            apply lintegral_congr
            intro table
            have product := Pi.massProduct_indicator (head :: rest) sets
              (fun _ _ => ENNReal.one) table
            simp only [Pi.massProduct_one] at product
            rw [ENNReal.one_mul, product]
        _ = lintegral measure (fun table => ENNReal.mul ENNReal.one
              (Pi.massProduct (head :: rest) fun key =>
                lintegral (body (key, lowerTable order rank (rank head) table, input))
                  (ennrealIndicator (sets key) fun _ => ENNReal.one))) := law
        _ = lintegral measure (fun _ => Pi.massProduct (head :: rest) fun key =>
              body (key, (fun _ => Sum.inl ()), input) (sets key)) := by
            apply lintegral_congr
            intro table
            rw [ENNReal.one_mul, hiddenAll table]
            exact Pi.massProduct_congr fun key member =>
              (apply_eq_lintegral_indicator _ (setsMeasurable key member)).symm
        _ = _ := by
            rw [lintegral_const, probability.univ_eq_one, ENNReal.mul_one]

end IsLayered

/-- Every layered probability law is the recursive table kernel's. -/
theorem piRec_unique
    {body : Kernel (RecSource keySpace source target) target}
    (order : WellOrder ι) (rank : κ → ι) (encode : κ → Nat)
    (injective : Function.Injective encode)
    (selection : Randomizer body) (input : α)
    {measure : Measure (Space.pi fun _ : κ => target)} (probability : measure.IsProbability)
    (layered : IsLayered order rank body input measure) :
    measure = piRec order rank encode selection input :=
  IsLayered.ext layered (piRec_isLayered order rank encode injective selection input) probability
    (piRec_probability order rank encode selection input)

/-- The recursive table kernel depends neither on the key coding nor on the
randomizer. -/
theorem piRec_congr
    {body : Kernel (RecSource keySpace source target) target}
    (order : WellOrder ι) (rank : κ → ι) {first second : κ → Nat}
    (firstInjective : Function.Injective first)
    (secondInjective : Function.Injective second) (left right : Randomizer body) (input : α) :
    piRec order rank first left input = piRec order rank second right input :=
  piRec_unique order rank second secondInjective right input
    (piRec_probability order rank first left input)
    (piRec_isLayered order rank first firstInjective left input)

/-- When no key lies below another the recursive table is the product of the
body's laws at the empty lower table. -/
theorem piRec_flat_isProduct
    {body : Kernel (RecSource keySpace source target) target}
    (order : WellOrder ι) (rank : κ → ι) (encode : κ → Nat)
    (injective : Function.Injective encode)
    (selection : Randomizer body) (flat : ∀ key other, ¬order.lt (rank other) (rank key))
    (input : α) :
    Pi.IsProduct (piRec order rank encode selection input)
      fun key => body (key, (fun _ => Sum.inl ()), input) :=
  (piRec_isLayered order rank encode injective selection input).isProduct_of_flat
    (piRec_probability order rank encode selection input) flat

/-- Every probability kernel into a standard Borel space has a recursive table
over any ranked key type that injects into the naturals. -/
theorem exists_piRec_of_standardBorel (order : WellOrder ι) (rank : κ → ι)
    (encode : κ → Nat) (injective : Function.Injective encode)
    (body : Kernel (RecSource keySpace source target) target) (presentation : StandardBorel target)
    (normalized : ∀ input, (body input).IsProbability) :
    ∃ kernel : Kernel source (Space.pi fun _ : κ => target),
      ∀ input, (kernel input).IsProbability ∧ IsLayered order rank body input (kernel input) :=
  ⟨piRec order rank encode (Randomizer.ofStandardBorel body presentation normalized),
    fun input => ⟨piRec_probability order rank encode _ input,
      piRec_isLayered order rank encode injective _ input⟩⟩

end
end Probability.Measure.Kernel
