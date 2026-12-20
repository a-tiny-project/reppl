module

public import Probability.Analysis.Real.FiniteVector
public import Probability.Real.Grind.Basic
import Probability.Real.Grind

/-! Bounded linear maps between finite real vector spaces.

A derivative of a map between vector spaces is a linear map, and every estimate
that reads one needs a bound on how far it stretches a vector. A
`BoundedLinear` is that map with its two linearity laws and a sup-norm bound.
It is a function, not a matrix: identity, composition and difference are built
from the laws alone, so the same structure serves every dimension. A matrix
enters by proving its action is one of these.
-/

set_option autoImplicit false

namespace Probability.Analysis.Real.FiniteVector

open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real

noncomputable section

/-- A linear map between finite vector spaces, with a sup-norm bound. -/
public structure BoundedLinear (source target : Nat) where
  map : carrier source → carrier target
  additive : ∀ left right,
    map (addVector left right) = addVector (map left) (map right)
  homogeneous : ∀ scalar value,
    map (scaleVector scalar value) = scaleVector scalar (map value)
  bound : selection.Carrier
  boundNonnegative : le zero bound
  bounded : ∀ value, le (supNorm (map value)) (mul bound (supNorm value))

namespace BoundedLinear

/-- A linear map carries differences to differences. -/
public theorem map_sub {source target : Nat} (linear : BoundedLinear source target)
    (left right : carrier source) :
    linear.map (subVector left right) = subVector (linear.map left) (linear.map right) := by
  have split := linear.additive (subVector left right) right
  have rejoined : addVector (subVector left right) right = left := by
    funext coordinate
    exact sub_add_cancel _ _
  rw [rejoined] at split
  funext coordinate
  have atCoordinate := congrFun split coordinate
  simp only [addVector] at atCoordinate
  show linear.map (subVector left right) coordinate =
    sub (linear.map left coordinate) (linear.map right coordinate)
  rw [atCoordinate]
  real_grind

/-- A linear map stretches distances by at most its bound. -/
public theorem bounded_sub {source target : Nat} (linear : BoundedLinear source target)
    (left right : carrier source) :
    le (supNorm (subVector (linear.map left) (linear.map right)))
      (mul linear.bound (supNorm (subVector left right))) := by
  rw [← linear.map_sub]
  exact linear.bounded _

/-- The identity map. -/
@[expose] public def identity (dimension : Nat) : BoundedLinear dimension dimension where
  map := fun value => value
  additive := fun _ _ => rfl
  homogeneous := fun _ _ => rfl
  bound := one
  boundNonnegative := le_of_lt one_positive
  bounded := fun value => by
    rw [one_mul]
    exact le_refl _

/-- Apply `inner`, then `outer`. -/
@[expose] public def compose {source middle target : Nat}
    (outer : BoundedLinear middle target) (inner : BoundedLinear source middle) :
    BoundedLinear source target where
  map := fun value => outer.map (inner.map value)
  additive := fun left right => by
    rw [inner.additive, outer.additive]
  homogeneous := fun scalar value => by
    rw [inner.homogeneous, outer.homogeneous]
  bound := mul outer.bound inner.bound
  boundNonnegative := mul_nonnegative outer.boundNonnegative inner.boundNonnegative
  bounded := fun value => by
    refine le_trans (outer.bounded (inner.map value)) ?_
    rw [mul_assoc]
    exact mul_le_mul_nonnegative_left (inner.bounded value) outer.boundNonnegative

/-- The pointwise difference of two maps. -/
@[expose] public def difference {source target : Nat}
    (left right : BoundedLinear source target) : BoundedLinear source target where
  map := fun value => subVector (left.map value) (right.map value)
  additive := fun first second => by
    rw [left.additive, right.additive]
    funext coordinate
    simp only [addVector, subVector]
    real_grind
  homogeneous := fun scalar value => by
    rw [left.homogeneous, right.homogeneous]
    funext coordinate
    simp only [scaleVector, subVector]
    real_grind
  bound := add left.bound right.bound
  boundNonnegative := add_nonnegative left.boundNonnegative right.boundNonnegative
  bounded := fun value => by
    refine le_trans (supNorm_sub_triangle (left.map value) (zeroVector target)
      (right.map value)) ?_
    have leftZero : subVector (left.map value) (zeroVector target) = left.map value := by
      funext coordinate
      exact sub_zero _
    have zeroRight : supNorm (subVector (zeroVector target) (right.map value)) =
        supNorm (right.map value) := by
      rw [supNorm_sub_comm]
      congr 1
      funext coordinate
      exact sub_zero _
    rw [leftZero, zeroRight]
    have := add_le_add (left.bounded value) (right.bounded value)
    have distributed : add (mul left.bound (supNorm value)) (mul right.bound (supNorm value)) =
        mul (add left.bound right.bound) (supNorm value) := by
      real_grind
    rwa [distributed] at this

end BoundedLinear

/-! ### Pairing with fixed weights -/

/-- Pairing with fixed weights is additive in the other argument. -/
public theorem dotVector_addVector : {dimension : Nat} →
    (weights left right : carrier dimension) →
    dotVector weights (addVector left right) =
      add (dotVector weights left) (dotVector weights right)
  | 0, _, _, _ => (add_zero zero).symm
  | dimension + 1, weights, left, right => by
      show add (dotVector (fun coordinate : Fin dimension => weights coordinate.castSucc)
            (addVector (fun coordinate => left coordinate.castSucc)
              (fun coordinate => right coordinate.castSucc)))
          (mul (weights (Fin.last dimension))
            (add (left (Fin.last dimension)) (right (Fin.last dimension)))) =
        add (add (dotVector (fun coordinate : Fin dimension => weights coordinate.castSucc)
              (fun coordinate => left coordinate.castSucc))
            (mul (weights (Fin.last dimension)) (left (Fin.last dimension))))
          (add (dotVector (fun coordinate : Fin dimension => weights coordinate.castSucc)
              (fun coordinate => right coordinate.castSucc))
            (mul (weights (Fin.last dimension)) (right (Fin.last dimension))))
      rw [dotVector_addVector]
      real_grind

/-- Pairing with fixed weights commutes with scaling the other argument. -/
public theorem dotVector_scaleVector : {dimension : Nat} →
    (weights : carrier dimension) → (scalar : selection.Carrier) →
    (value : carrier dimension) →
    dotVector weights (scaleVector scalar value) = mul scalar (dotVector weights value)
  | 0, _, scalar, _ => (mul_zero scalar).symm
  | dimension + 1, weights, scalar, value => by
      show add (dotVector (fun coordinate : Fin dimension => weights coordinate.castSucc)
            (scaleVector scalar (fun coordinate => value coordinate.castSucc)))
          (mul (weights (Fin.last dimension)) (mul scalar (value (Fin.last dimension)))) =
        mul scalar (add (dotVector (fun coordinate : Fin dimension => weights coordinate.castSucc)
            (fun coordinate => value coordinate.castSucc))
          (mul (weights (Fin.last dimension)) (value (Fin.last dimension))))
      rw [dotVector_scaleVector]
      real_grind

/-- The sum of the weights' magnitudes. -/
@[expose] public def absoluteSum {dimension : Nat} (weights : carrier dimension) :
    selection.Carrier :=
  dotVector (fun coordinate => abs (weights coordinate)) fun _ => one

public theorem absoluteSum_nonnegative : {dimension : Nat} → (weights : carrier dimension) →
    le zero (absoluteSum weights)
  | 0, _ => le_refl zero
  | dimension + 1, weights => by
      show le zero (add (absoluteSum fun coordinate : Fin dimension => weights coordinate.castSucc)
        (mul (abs (weights (Fin.last dimension))) one))
      rw [mul_one]
      exact add_nonnegative (absoluteSum_nonnegative _) (abs_nonnegative _)

/-- Pairing with fixed weights is at most their absolute sum times a bound on
the other argument's coordinates. -/
public theorem abs_dotVector_le : {dimension : Nat} → (weights value : carrier dimension) →
    {bound : selection.Carrier} → le zero bound →
    (∀ coordinate, le (abs (value coordinate)) bound) →
    le (abs (dotVector weights value)) (mul (absoluteSum weights) bound)
  | 0, _, _, bound, _, _ => by
      show le (abs zero) (mul zero bound)
      rw [abs_zero, zero_mul]
      exact le_refl zero
  | dimension + 1, weights, value, bound, nonnegative, bounded => by
      show le (abs (add (dotVector (fun coordinate : Fin dimension => weights coordinate.castSucc)
            (fun coordinate => value coordinate.castSucc))
          (mul (weights (Fin.last dimension)) (value (Fin.last dimension)))))
        (mul (add (absoluteSum fun coordinate : Fin dimension => weights coordinate.castSucc)
          (mul (abs (weights (Fin.last dimension))) one)) bound)
      have earlier := abs_dotVector_le (fun coordinate : Fin dimension => weights coordinate.castSucc)
        (fun coordinate => value coordinate.castSucc) nonnegative fun coordinate => bounded _
      have last : le (abs (mul (weights (Fin.last dimension)) (value (Fin.last dimension))))
          (mul (abs (weights (Fin.last dimension))) bound) := by
        rw [abs_mul]
        exact mul_le_mul_nonnegative_left (bounded _) (abs_nonnegative _)
      refine le_trans (abs_add_le _ _) (le_trans (add_le_add earlier last) (le_of_equal ?_))
      rw [mul_one, add_mul]

/-- Pairing with the zero vector gives zero. -/
public theorem dotVector_zeroVector : {dimension : Nat} → (weights : carrier dimension) →
    dotVector weights (zeroVector dimension) = zero
  | 0, _ => rfl
  | dimension + 1, weights => by
      show add (dotVector (fun coordinate : Fin dimension => weights coordinate.castSucc)
          (zeroVector dimension)) (mul (weights (Fin.last dimension)) zero) = zero
      rw [dotVector_zeroVector, mul_zero, add_zero]

/-- The vector that is one at a coordinate and zero at the others. -/
@[expose] public def basisVector {dimension : Nat} (coordinate : Fin dimension) :
    carrier dimension :=
  fun other => if other = coordinate then one else zero

/-- Pairing with a basis vector reads the weight at its coordinate. -/
public theorem dotVector_basisVector : {dimension : Nat} → (weights : carrier dimension) →
    (coordinate : Fin dimension) → dotVector weights (basisVector coordinate) = weights coordinate
  | 0, _, coordinate => coordinate.elim0
  | dimension + 1, weights, coordinate => by
      show add (dotVector (fun other : Fin dimension => weights other.castSucc)
          (fun other => basisVector coordinate other.castSucc))
        (mul (weights (Fin.last dimension)) (basisVector coordinate (Fin.last dimension))) =
        weights coordinate
      induction coordinate using Fin.lastCases with
      | last =>
          have rest : (fun other : Fin dimension =>
              basisVector (Fin.last dimension) other.castSucc) = zeroVector dimension :=
            funext fun other => ite_eq_right (Fin.ne_of_lt (Fin.castSucc_lt_last other))
          have atLast : basisVector (Fin.last dimension) (Fin.last dimension) = one :=
            ite_eq_left rfl
          rw [rest, dotVector_zeroVector, atLast, mul_one, zero_add]
      | cast inner =>
          have rest : (fun other : Fin dimension => basisVector inner.castSucc other.castSucc) =
              basisVector inner :=
            funext fun other => by
              show (if other.castSucc = inner.castSucc then one else zero) =
                if other = inner then one else zero
              by_cases same : other = inner
              · rw [ite_eq_left same, ite_eq_left (congrArg Fin.castSucc same)]
              · rw [ite_eq_right same,
                  ite_eq_right fun equal => same (Fin.castSucc_inj.mp equal)]
          have atLast : basisVector inner.castSucc (Fin.last dimension) = zero :=
            ite_eq_right (Fin.ne_of_lt (Fin.castSucc_lt_last inner)).symm
          rw [rest, dotVector_basisVector, atLast, mul_zero, add_zero]

/-- A basis vector has size one. -/
public theorem supNorm_basisVector {dimension : Nat} (coordinate : Fin dimension) :
    supNorm (basisVector coordinate) = one := by
  refine le_antisymm (supNorm_le (le_of_lt one_positive) fun other => ?_) ?_
  · show le (abs (if other = coordinate then one else zero)) one
    by_cases same : other = coordinate
    · rw [ite_eq_left same, abs_of_nonnegative (le_of_lt one_positive)]
      exact le_refl one
    · rw [ite_eq_right same, abs_zero]
      exact le_of_lt one_positive
  · have reached := coordinate_le_supNorm (basisVector coordinate) coordinate
    rwa [show basisVector coordinate coordinate = one from ite_eq_left rfl,
      abs_of_nonnegative (le_of_lt one_positive)] at reached

/-- Pairing with fixed weights, a bounded linear map into the line. -/
@[expose] public def BoundedLinear.dot {dimension : Nat} (weights : carrier dimension) :
    BoundedLinear dimension 1 where
  map := fun value _ => dotVector weights value
  additive := fun left right => funext fun _ => dotVector_addVector weights left right
  homogeneous := fun scalar value => funext fun _ => dotVector_scaleVector weights scalar value
  bound := absoluteSum weights
  boundNonnegative := absoluteSum_nonnegative weights
  bounded := fun value => supNorm_le
    (mul_nonnegative (absoluteSum_nonnegative weights) (supNorm_nonnegative value))
    fun _ => abs_dotVector_le weights value (supNorm_nonnegative value)
      (coordinate_le_supNorm value)

/-- `right` undoes `left` on both sides. -/
@[expose] public def InverseOperators {dimension : Nat}
    (left right : BoundedLinear dimension dimension) : Prop :=
  (∀ value, right.map (left.map value) = value) ∧
    (∀ value, left.map (right.map value) = value)

/-- Two inverses of one map agree at every vector. -/
public theorem InverseOperators.map_eq {dimension : Nat}
    {left first second : BoundedLinear dimension dimension}
    (firstInverse : InverseOperators left first)
    (secondInverse : InverseOperators left second) (value : carrier dimension) :
    first.map value = second.map value := by
  calc first.map value = first.map (left.map (second.map value)) := by
        rw [secondInverse.right value]
    _ = second.map value := firstInverse.left _

end

end Probability.Analysis.Real.FiniteVector
