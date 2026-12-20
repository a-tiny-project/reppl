module

public import Probability.Real.Extended.Approximation
public import Probability.Real.Extended.Deficit
public import Probability.Real.Extended.Infimum
public import Probability.Real.Extended.Natural
public import Probability.Real.Extended.Power

/-! # Subcritical deficits

A step that, from sort `k`, makes on average `calls k j / scale k` calls at
sort `j` has mean offspring matrix `M`. When `M`'s spectral radius is below one,
the step loses no mass in the limit. The certificate is a positive witness `v`
with `M v < v` strictly in every row, checked over ℕ (`check`). Given it,
deficits that start at most one and satisfy
`scale k · dₙ₊₁ k ≤ Σⱼ calls k j · dₙ j` shrink geometrically, so their infimum
is zero at every sort (`vanishes`).

Approximant masses at most one whose deficits vanish reach one in the limit
(`completes`). `certifies` combines the two for masses over any set of points
sorted by the certificate's rows: each step's deficit at a point of sort `k` is
bounded by row `k`'s calls against any bound on the previous deficits by sort.
-/

namespace Probability.Analysis.Subcritical

universe u

open Probability.Algebra Probability.Real
open Probability.Real.ENNReal (natural natural_finite natural_one natural_mul natural_le
  natural_positive natural_finSum finSum_le)

set_option autoImplicit false

/-! ### The certificate over ℕ -/

/-- Row `row` of `M v`, scaled by the row's `scale`: `Σⱼ calls row j · v j`. -/
@[expose] public def rowWeight {count : Nat} (calls : Fin count → Fin count → Nat)
    (witness : Fin count → Nat) (row : Fin count) : Nat :=
  AdditiveCommutativeMonoidLaws.nat.finSum count fun column => calls row column * witness column

/-- Strict subcriticality over ℕ. At every row, the scale and the witness are
positive and `Σⱼ calls row j · v j < scale row · v row`. Mv ≤ v with only some
rows strict fails. -/
@[expose] public def check (count : Nat) (calls : Fin count → Fin count → Nat)
    (scale witness : Fin count → Nat) : Bool :=
  (List.finRange count).all fun row =>
    decide (0 < scale row) && decide (0 < witness row) &&
      decide (rowWeight calls witness row < scale row * witness row)

/-- What `check` asserts at each row. -/
public theorem check_row {count : Nat} {calls : Fin count → Fin count → Nat}
    {scale witness : Fin count → Nat} (certified : check count calls scale witness = true)
    (row : Fin count) :
    0 < scale row ∧ 0 < witness row ∧ rowWeight calls witness row < scale row * witness row := by
  have holds := List.all_eq_true.mp certified row (List.mem_finRange row)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at holds
  exact ⟨holds.1.1, holds.1.2, holds.2⟩

/-! ### Geometric decay -/

section Decay

variable {count : Nat} {calls : Fin count → Fin count → Nat} {scale witness : Fin count → Nat}

/-- The certificate's total, which bounds every row's `scale · v`. -/
def bound (scale witness : Fin count → Nat) : Nat :=
  AdditiveCommutativeMonoidLaws.nat.finSum count fun row => scale row * witness row

/-- Each row's weight is at most the contraction factor times its `scale · v`. -/
theorem row_contracts (certified : check count calls scale witness = true) (row : Fin count) :
    ENNReal.le (natural (rowWeight calls witness row))
      (ENNReal.mul (ENNReal.ratio (bound scale witness - 1) (bound scale witness)) (natural (scale row * witness row))) := by
  obtain ⟨scalePositive, witnessPositive, strict⟩ := check_row certified row
  let total := bound scale witness
  let row' := scale row * witness row
  have rowBelow : row' ≤ total :=
    AdditiveCommutativeMonoidLaws.le_finSum_nat count (fun other => scale other * witness other) row
  have rowPositive : 0 < row' := Nat.mul_pos scalePositive witnessPositive
  have totalPositive : 0 < total := Nat.lt_of_lt_of_le rowPositive rowBelow
  -- B·a ≤ B·(c − 1) = B·c − B ≤ B·c − c = (B − 1)·c.
  have scaled : total * rowWeight calls witness row ≤ (total - 1) * row' := by
    refine Nat.le_trans (Nat.mul_le_mul_left total (Nat.le_sub_one_of_lt strict)) ?_
    rw [Nat.mul_sub_one, Nat.sub_one_mul]
    exact Nat.sub_le_sub_left rowBelow _
  have lifted := natural_le scaled
  rw [natural_mul, natural_mul, ← ENNReal.ratio_mul (total - 1) totalPositive,
    ENNReal.mul_comm (ENNReal.ratio (total - 1) total) (natural total), ENNReal.mul_assoc] at lifted
  exact (ENNReal.mul_le_mul_left_iff (natural_finite total) (natural_positive totalPositive)).mp
    lifted

/-- SUBCRITICAL. Deficits that start at most one and shrink by the certified
rows at every step vanish at every sort. -/
public theorem vanishes (certified : check count calls scale witness = true)
    (deficit : Nat → Fin count → ENNReal)
    (start : ∀ row, ENNReal.le (deficit 0 row) ENNReal.one)
    (step : ∀ steps row, ENNReal.le (ENNReal.mul (natural (scale row)) (deficit (steps + 1) row))
      (ENNReal.additiveLaws.finSum count fun column =>
        ENNReal.mul (natural (calls row column)) (deficit steps column))) :
    ∀ row, ENNReal.iInf (fun steps => deficit steps row) = ENNReal.zero := by
  let factor := ENNReal.ratio (bound scale witness - 1) (bound scale witness)
  have geometric : ∀ steps row, ENNReal.le (deficit steps row)
      (ENNReal.mul (ENNReal.pow factor steps) (natural (witness row))) := by
    intro steps
    induction steps with
    | zero =>
        intro row
        rw [ENNReal.pow_zero, ENNReal.one_mul]
        refine ENNReal.le_trans (start row) ?_
        rw [← natural_one]
        exact natural_le (check_row certified row).2.1
    | succ steps previous =>
        intro row
        obtain ⟨scalePositive, _, _⟩ := check_row certified row
        refine (ENNReal.mul_le_mul_left_iff (natural_finite (scale row))
          (natural_positive scalePositive)).mp ?_
        refine ENNReal.le_trans (step steps row) ?_
        -- Σⱼ cⱼ dⱼ ≤ Σⱼ cⱼ λⁿ vⱼ = λⁿ · weight ≤ λⁿ · λ · s v.
        refine ENNReal.le_trans (finSum_le count fun column =>
          ENNReal.mul_le_mul_left (previous column) (natural (calls row column))) ?_
        have pulled : (ENNReal.additiveLaws.finSum count fun column =>
            ENNReal.mul (natural (calls row column))
              (ENNReal.mul (ENNReal.pow factor steps) (natural (witness column)))) =
            ENNReal.mul (ENNReal.pow factor steps) (natural (rowWeight calls witness row)) := by
          unfold rowWeight
          rw [natural_finSum]
          refine Eq.trans ?_ (CommutativeSemiringLaws.finSum_mul_left ENNReal.semiring count _ _)
          refine AdditiveCommutativeMonoidLaws.finSum_congr _ count fun column => ?_
          show ENNReal.mul _ (ENNReal.mul _ _) = ENNReal.mul _ _
          rw [natural_mul, ← ENNReal.mul_assoc, ENNReal.mul_comm (natural (calls row column)),
            ENNReal.mul_assoc]
        rw [pulled]
        refine ENNReal.le_trans (ENNReal.mul_le_mul_left (row_contracts certified row) _) ?_
        rw [natural_mul, ENNReal.pow_succ]
        -- λⁿ (λ (s v)) = s (λ λⁿ v).
        rw [← ENNReal.mul_assoc, ENNReal.mul_comm (ENNReal.pow factor steps) factor,
          ← ENNReal.mul_assoc, ENNReal.mul_comm (ENNReal.mul factor (ENNReal.pow factor steps)),
          ENNReal.mul_assoc]
        exact ENNReal.le_refl _
  intro row
  have positiveWitness := (check_row certified row).2.1
  refine ENNReal.le_zero_iff.mp (ENNReal.le_of_forall_positive_le_add fun error errorPositive => ?_)
  rw [ENNReal.zero_add]
  cases error with
  | top => exact ENNReal.le_top _
  | finite errorValue =>
      obtain ⟨small, smallFinite, smallPositive, fits⟩ :=
        ENNReal.exists_positive_scale (budget := .finite errorValue)
          (natural_finite (witness row)) True.intro errorPositive
      have totalPositive : 0 < bound scale witness :=
        Nat.lt_of_lt_of_le (Nat.mul_pos (check_row certified row).1 positiveWitness)
          (AdditiveCommutativeMonoidLaws.le_finSum_nat count
            (fun other => scale other * witness other) row)
      obtain ⟨stage, below⟩ := ENNReal.pow_eventually_lt (ENNReal.ratio_lt_one (Nat.sub_lt totalPositive Nat.one_pos)) smallPositive
      refine ENNReal.le_trans (ENNReal.iInf_le _ stage) ?_
      refine ENNReal.le_trans (geometric stage row) ?_
      exact ENNReal.le_trans
        (ENNReal.mul_le_mul_right (below stage (Nat.le_refl stage)).1 _) fits

end Decay

/-- Masses at most one whose deficits vanish have supremum one. -/
public theorem completes {mass : Nat → ENNReal}
    (below : ∀ steps, ENNReal.le (mass steps) ENNReal.one)
    (vanishing : ENNReal.iInf (fun steps => ENNReal.sub ENNReal.one (mass steps)) = ENNReal.zero) :
    ENNReal.iSup mass = ENNReal.one := by
  have cancel : ∀ steps,
      ENNReal.sub ENNReal.one (ENNReal.sub ENNReal.one (mass steps)) = mass steps := by
    intro steps
    have restored := ENNReal.add_sub_cancel_left (right := mass steps)
      (ENNReal.sub_finite_of_finite_left (left := ENNReal.one) (right := mass steps) True.intro)
    rw [ENNReal.sub_add_cancel (below steps)] at restored
    exact restored
  have whole := ENNReal.sub_iInf ENNReal.one (fun steps => ENNReal.sub ENNReal.one (mass steps))
  rw [vanishing, ENNReal.sub_zero] at whole
  exact (congrArg ENNReal.iSup (funext cancel)).symm.trans whole.symm

/-- CERTIFIED MASS ONE. Approximant masses at most one, sorted by a certified
mean offspring matrix, reach one at every point: each step's deficit at a
point of sort k is at most row k's calls against any bound on the previous
step's deficits by sort, over the row's scale. -/
public theorem certifies {Point : Sort u} {count : Nat} {calls : Fin count → Fin count → Nat}
    {scale witness : Fin count → Nat} (certified : check count calls scale witness = true)
    (sort : Point → Fin count) (mass : Nat → Point → ENNReal)
    (below : ∀ steps point, ENNReal.le (mass steps point) ENNReal.one)
    (step : ∀ steps (bound : Fin count → ENNReal),
      (∀ point, ENNReal.le (ENNReal.sub ENNReal.one (mass steps point)) (bound (sort point))) →
      ∀ point, ENNReal.le
        (ENNReal.mul (natural (scale (sort point))) (ENNReal.sub ENNReal.one (mass (steps + 1) point)))
        (ENNReal.additiveLaws.finSum count fun column =>
          ENNReal.mul (natural (calls (sort point) column)) (bound column))) :
    ∀ point, ENNReal.iSup (fun steps => mass steps point) = ENNReal.one := by
  let deficit : Nat → Fin count → ENNReal := fun steps row => ENNReal.supremum fun value =>
    ∃ point, sort point = row ∧ value = ENNReal.sub ENNReal.one (mass steps point)
  have member : ∀ steps point,
      ENNReal.le (ENNReal.sub ENNReal.one (mass steps point)) (deficit steps (sort point)) :=
    fun _ point => ENNReal.le_supremum ⟨point, rfl, rfl⟩
  have vanishing := vanishes certified deficit
    (fun _ => ENNReal.supremum_le fun _ ⟨_, _, equal⟩ => equal ▸ ENNReal.sub_le_self _ _)
    (fun steps row => by
      show ENNReal.le (ENNReal.mul _ (ENNReal.supremum _)) _
      rw [ENNReal.mul_supremum]
      refine ENNReal.supremum_le ?_
      rintro _ ⟨_, ⟨point, sorted, rfl⟩, rfl⟩
      subst sorted
      exact step steps (deficit steps) (member steps) point)
  intro point
  refine completes (below · point) (ENNReal.le_zero_iff.mp ?_)
  rw [← vanishing (sort point)]
  exact ENNReal.iInf_mono fun steps => member steps point

end Probability.Analysis.Subcritical
