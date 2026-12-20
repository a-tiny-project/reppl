module

public import Probability.Measure.Kernel.Pi.Recursive.Rows

set_option autoImplicit false

/-!
# Example: independent Markov rows under an interleaved column rank

A non-Columns row-local recursive table over `Nat × Nat`. Every row runs a
Markov chain driven by a transition kernel `step` from its own initial state
`init row`, with rank `fun key => key.2` interleaving all rows at each column.
Applying `piRec_rows_isProduct` shows the curried row law is the product of its
row marginals.
-/

namespace Probability.Measure.Kernel.RowsExample
public section

open Probability.Real Probability.Measure.Real Probability.Measure.Kernel

/-- Bijective encoding of `Nat × Nat` into positive naturals via `2^row * (2*col + 1)`. -/
@[expose] def pairCode (key : Nat × Nat) : Nat :=
  2 ^ key.1 * (2 * key.2 + 1)

/-- Left inverse of `pairCode`. -/
@[expose] def stripTwos : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
      if (n + 1) % 2 = 0 then
        let rest := stripTwos ((n + 1) / 2)
        (rest.1 + 1, rest.2)
      else
        (0, n / 2)

theorem stripTwos_pairCode (row col : Nat) : stripTwos (pairCode (row, col)) = (row, col) := by
  induction row with
  | zero =>
      unfold pairCode
      have eq : 2 ^ 0 * (2 * col + 1) = (2 * col) + 1 := by omega
      rw [eq]
      unfold stripTwos
      have odd : (2 * col + 1) % 2 ≠ 0 := by omega
      rw [ite_eq_right odd]
      have half : 2 * col / 2 = col := by omega
      rw [half]
  | succ r ih =>
      unfold pairCode at ih ⊢
      have twice : 2 ^ (r + 1) * (2 * col + 1) = 2 * (2 ^ r * (2 * col + 1)) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, Nat.mul_assoc]
      have pos : 0 < 2 ^ (r + 1) * (2 * col + 1) := by
        have h : 0 < 2 ^ (r + 1) := Nat.pow_pos (by omega)
        exact Nat.mul_pos h (by omega)
      cases hval : 2 ^ (r + 1) * (2 * col + 1) with
      | zero => omega
      | succ m =>
          have eqTwo : m + 1 = 2 * (2 ^ r * (2 * col + 1)) := by
            rw [← hval, twice]
          unfold stripTwos
          have even : (m + 1) % 2 = 0 := by omega
          rw [ite_eq_left even]
          have half : (m + 1) / 2 = 2 ^ r * (2 * col + 1) := by omega
          rw [half, ih]

theorem pairCode_injective : Function.Injective pairCode := by
  intro first second same
  have stripped := congrArg stripTwos same
  rw [stripTwos_pairCode, stripTwos_pairCode] at stripped
  exact stripped

/-- State read by cell `(row, col)` from its own row in the lower table. -/
@[expose] def prevState (init : Nat → Nat) (key : Nat × Nat) (table : Masked (Nat × Nat) Nat) : Nat :=
  match key.2 with
  | 0 => init key.1
  | col + 1 =>
      match table (key.1, col) with
      | Sum.inr value => value
      | Sum.inl () => init key.1

theorem prevState_fixed_measurable (init : Nat → Nat) (key : Nat × Nat) :
    MeasurableMap (maskedSpace (Nat × Nat) (Space.discrete Nat)) (Space.discrete Nat)
      (prevState init key) := by
  cases key with
  | mk row col =>
      cases col with
      | zero =>
          exact MeasurableMap.constant _ _ (init row)
      | succ c =>
          have coord : MeasurableMap (maskedSpace (Nat × Nat) (Space.discrete Nat))
              (Space.sum (Space.discrete Unit) (Space.discrete Nat))
              (fun table => table (row, c)) :=
            Space.coordinate_measurable
              (fun _ : Nat × Nat => Space.sum (Space.discrete Unit) (Space.discrete Nat)) (row, c)
          have decode : MeasurableMap (Space.sum (Space.discrete Unit) (Space.discrete Nat))
              (Space.discrete Nat)
              (fun entry => match entry with | Sum.inr value => value | Sum.inl () => init row) := by
            intro set _
            show (Space.sum (Space.discrete Unit) (Space.discrete Nat)).Measurable _
            exact ⟨True.intro, True.intro⟩
          intro set h
          exact (MeasurableMap.comp decode coord) h

theorem prevState_measurable (init : Nat → Nat) :
    MeasurableMap (RecSource (Space.discrete (Nat × Nat)) (Space.discrete Unit) (Space.discrete Nat))
      (Space.discrete Nat) (fun point => prevState init point.1 point.2.1) := by
  intro set _
  have keyMap : MeasurableMap
      (RecSource (Space.discrete (Nat × Nat)) (Space.discrete Unit) (Space.discrete Nat))
      (Space.discrete (Nat × Nat)) Prod.fst :=
    Space.first_measurable _ _
  have tableMap : MeasurableMap
      (RecSource (Space.discrete (Nat × Nat)) (Space.discrete Unit) (Space.discrete Nat))
      (maskedSpace (Nat × Nat) (Space.discrete Nat)) (fun point => point.2.1) :=
    MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _)
  have same : Set.preimage (fun point : (Nat × Nat) × Masked (Nat × Nat) Nat × Unit =>
        prevState init point.1 point.2.1) set =
      Set.iUnion fun code =>
        Set.inter (Set.preimage Prod.fst (fun key => key = stripTwos code))
          (Set.preimage (fun point => prevState init (stripTwos code) point.2.1) set) := by
    apply Set.ext
    intro point
    constructor
    · intro member
      refine ⟨pairCode point.1, ?_, ?_⟩
      · show point.1 = stripTwos (pairCode point.1)
        exact (stripTwos_pairCode point.1.1 point.1.2).symm
      · show set (prevState init (stripTwos (pairCode point.1)) point.2.1)
        rw [stripTwos_pairCode]
        exact member
    · intro ⟨code, eqKey, member⟩
      show set (prevState init point.1 point.2.1)
      have h : point.1 = stripTwos code := eqKey
      rw [h]
      exact member
  rw [same]
  refine Space.iUnion _ fun code => Space.inter _ ?_ ?_
  · exact keyMap (Space.discrete_measurable _)
  · exact (MeasurableMap.comp (prevState_fixed_measurable init (stripTwos code)) tableMap)
      (Space.discrete_measurable _)

/-- Row-local Markov body kernel over `Nat × Nat`: each cell steps from the
previous column in its own row. -/
@[expose] noncomputable def rowMarkovBody (init : Nat → Nat)
    (step : Kernel (Space.discrete Nat) (Space.discrete Nat)) :
    Kernel (RecSource (Space.discrete (Nat × Nat)) (Space.discrete Unit) (Space.discrete Nat))
      (Space.discrete Nat) where
  toFun := fun point => step (prevState init point.1 point.2.1)
  measurable := fun {_} measurable bound =>
    prevState_measurable init (step.measurable measurable bound)

theorem rowMarkovBody_local (init : Nat → Nat)
    (step : Kernel (Space.discrete Nat) (Space.discrete Nat)) :
    RowLocal (rowMarkovBody init step) := by
  intro key table input
  cases key with
  | mk row col =>
      cases col with
      | zero => rfl
      | succ c =>
          show step (prevState init (row, c + 1) (rowMask row table)) =
            step (prevState init (row, c + 1) table)
          dsimp only [prevState, rowMask]
          rw [ite_eq_left rfl]

/-- Randomizer for `rowMarkovBody` lifted from a randomizer of `step`. -/
@[expose] noncomputable def rowMarkovRandomizer (init : Nat → Nat)
    {step : Kernel (Space.discrete Nat) (Space.discrete Nat)}
    (stepSelection : Randomizer step) :
    Randomizer (rowMarkovBody init step) where
  function := fun pair => stepSelection.function (prevState init pair.1.1 pair.1.2.1, pair.2)
  measurable := MeasurableMap.comp stepSelection.measurable
    (Space.pair_measurable
      (MeasurableMap.comp (prevState_measurable init) (Space.first_measurable _ _))
      (Space.second_measurable _ _))
  law := fun input => stepSelection.law (prevState init input.1 input.2.1)

/-- Under the interleaved column rank `fun key => key.2`, the row-local Markov
table's rows are independent (`Pi.IsProduct`). -/
theorem rowMarkov_rows_isProduct (init : Nat → Nat)
    {step : Kernel (Space.discrete Nat) (Space.discrete Nat)}
    (stepSelection : Randomizer step) :
    Pi.IsProduct
      ((piRec WellOrder.nat (fun key : Nat × Nat => key.2) pairCode
          (rowMarkovRandomizer init stepSelection) ()).map _ curry_measurable)
      fun row =>
        (piRec WellOrder.nat (fun key : Nat × Nat => key.2) pairCode
            (rowMarkovRandomizer init stepSelection) ()).map _ (row_measurable row) :=
  piRec_rows_isProduct WellOrder.nat (fun key : Nat × Nat => key.2) pairCode
    (rowMarkovRandomizer init stepSelection)
    (rowMarkovBody_local init step)
    (fun _ => Space.discrete_measurable _)
    pairCode_injective ()

end
end Probability.Measure.Kernel.RowsExample
