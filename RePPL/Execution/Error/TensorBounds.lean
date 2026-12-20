module

public import RePPL.Execution.Error.QuotientBounds
public import RePPL.Execution.Error.LocalRefinement
public import RePPL.Ch.Syntax.Shape
public import Probability.Analysis.Exponential.Derivative
public import Probability.Analysis.Real.Monotone
import Probability.Real.Grind
meta import Trust.Claim

@[expose] public section

/-! # Uniform infinity-norm tensor error budgets and Higham contraction bounds

Provides `O(1)`-proof-size infinity-norm (`L∞`), multiplicative ratio, and
log-ratio error relations over `Shape.Index shape → DomainReal` together with
bridges to `ValueRelations.BoundedValueRel.uniformTensor`, elementwise tensor
operations parameterized by `FloatSpec` and `OpULPSpec`, depth-`⌈log2 K⌉`
Higham tree summation bounds, and batched `dotGeneral` / `matmul` forward
error bounds whose proof size is independent of tensor dimensions. -/

set_option autoImplicit false

namespace RePPL.Execution.Error.TensorBounds

open RePPL.Ch RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Domain
open RePPL.Choir.Binary64 RePPL.Choir.Binary64.Format
open RePPL.Execution.Identity RePPL.Execution.ProfileSemantics
open RePPL.Execution.Error.FloatInstructionLaws
open RePPL.Execution.Error.ValueRelations
open RePPL.Execution.Error.CombineTrees
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open Probability.Analysis Probability.Analysis.Real

private theorem rat_le_max_left (a b : Rat) : a ≤ max a b := by
  show a ≤ if a ≤ b then b else a
  split <;> grind

private theorem rat_le_max_right (a b : Rat) : b ≤ max a b := by
  show b ≤ if a ≤ b then b else a
  split <;> grind

private theorem rat_min_le_left (a b : Rat) : min a b ≤ a := by
  show (if a ≤ b then a else b) ≤ a
  split <;> grind

private theorem rat_min_le_right (a b : Rat) : min a b ≤ b := by
  show (if a ≤ b then a else b) ≤ b
  split <;> grind

private theorem rat_lt_min {c a b : Rat} (ha : c < a) (hb : c < b) : c < min a b := by
  show c < if a ≤ b then a else b
  split <;> assumption

private theorem rat_pow_monotone_of_one_le {a : Rat} (geOne : 1 ≤ a) :
    ∀ {m n : Nat}, m ≤ n → a ^ m ≤ a ^ n := by
  intro m n ordered
  induction ordered with
  | refl => exact Rat.le_refl
  | @step k _ ih =>
      rw [Rat.pow_succ]
      have nonneg : 0 ≤ a ^ k := Rat.pow_nonneg (Rat.le_trans (by decide) geOne)
      have raised := Rat.mul_le_mul_of_nonneg_left geOne nonneg
      rw [Rat.mul_one] at raised
      exact Rat.le_trans ih raised

private theorem one_le_pow_of_one_le {a : Rat} (geOne : 1 ≤ a) (n : Nat) : 1 ≤ a ^ n := by
  have h := rat_pow_monotone_of_one_le geOne (Nat.zero_le n)
  simpa only [Rat.pow_zero] using h

private theorem rat_pow_pos {a : Rat} (pos : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => by rw [Rat.pow_zero]; decide
  | n + 1 => by rw [Rat.pow_succ]; exact Rat.mul_pos (rat_pow_pos pos n) pos

private theorem rat_pow_antitone_of_le_one {a : Rat} (nonneg : 0 ≤ a) (leOne : a ≤ 1) :
    ∀ {m n : Nat}, m ≤ n → a ^ n ≤ a ^ m := by
  intro m n ordered
  induction ordered with
  | refl => exact Rat.le_refl
  | @step k _ ih =>
      rw [Rat.pow_succ]
      have powNonneg : 0 ≤ a ^ k := Rat.pow_nonneg nonneg
      have shrunk := Rat.mul_le_mul_of_nonneg_left leOne powNonneg
      rw [Rat.mul_one] at shrunk
      exact Rat.le_trans shrunk ih

private theorem rat_add_nonneg_pow_ge_one {u : Rat} (uNonneg : 0 ≤ u) (n : Nat) :
    1 ≤ (1 + u) ^ n :=
  one_le_pow_of_one_le (by grind) n

/-! ### Shape sizing and tree reduction depth (`O(1)` in shape rank) -/

/-- Total number of coordinates in `shape`, computed in `O(shape.length)` without
enumerating indices. -/
def shapeSize (shape : Shape) : Nat :=
  shape.foldr Nat.mul 1

/-- Structural identity equating `shapeSize` with the length of `Shape.enumerate`. -/
@[trust_claim] theorem shapeSize_eq_length_enumerate (shape : Shape) :
    shapeSize shape = (Shape.enumerate shape).length :=
  (Shape.length_enumerate shape).symm

/-- Every shape with positive extents has positive `shapeSize`. -/
@[trust_claim] theorem shapeSize_pos (shape : Shape) (positive : ∀ extent ∈ shape, 0 < extent) :
    0 < shapeSize shape := by
  rw [shapeSize_eq_length_enumerate]
  exact Shape.enumerate_positive shape positive

/-- Ceiling base-2 logarithm `⌈log2 n⌉`, matching balanced binary reduction depth. -/
def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- Balanced binary reduction tree depth `⌈log2 (shapeSize shape)⌉` for `shape`. -/
def shapeDepth (shape : Shape) : Nat :=
  ceilLog2 (shapeSize shape)

/-- Every positive integer `n` fits inside a balanced binary tree of depth `ceilLog2 n`. -/
@[trust_claim] theorem le_pow_ceilLog2 {n : Nat} (_pos : 0 < n) : n ≤ 2 ^ ceilLog2 n := by
  unfold ceilLog2
  by_cases small : n ≤ 1
  · simp only [small, ↓reduceIte, Nat.pow_zero]
  · simp only [small, ↓reduceIte]
    have ltBound : n - 1 < 2 ^ (Nat.log2 (n - 1) + 1) := Nat.lt_log2_self
    omega

/-! ### Uniform infinity-norm, ratio, and log-ratio tensor relations -/

/-- Uniform infinity-norm magnitude bound `‖t‖_∞ ≤ bound` across all coordinates of `shape`. -/
def TensorInfBound (shape : Shape) (bound : Rat) (t : Shape.Index shape → DomainReal) : Prop :=
  0 ≤ bound ∧ ∀ index, le (abs (t index)) (selection.ofRat bound)

/-- Uniform infinity-norm additive error bound `‖actual - ideal‖_∞ ≤ radius`. -/
def TensorInfClose (shape : Shape) (radius : Rat)
    (actual ideal : Shape.Index shape → DomainReal) : Prop :=
  0 ≤ radius ∧ ∀ index, RealClose radius (actual index) (ideal index)

/-- Uniform multiplicative ratio error bound across all coordinates of a nonnegative tensor. -/
def TensorRatioClose (shape : Shape) (lo hi : Rat)
    (actual ideal : Shape.Index shape → DomainReal) : Prop :=
  0 < lo ∧ lo ≤ 1 ∧ 1 ≤ hi ∧ ∀ index, RatioClose lo hi (actual index) (ideal index)

/-- Uniform log-ratio error bound across all coordinates of a nonnegative tensor. -/
def TensorLogClose (shape : Shape) (radius : Rat)
    (actual ideal : Shape.Index shape → DomainReal) : Prop :=
  0 ≤ radius ∧ ∀ index, LogClose radius (actual index) (ideal index)

theorem TensorInfBound.mono {shape : Shape} {bound larger : Rat}
    {t : Shape.Index shape → DomainReal} (bounded : TensorInfBound shape bound t)
    (increase : bound ≤ larger) : TensorInfBound shape larger t :=
  ⟨Rat.le_trans bounded.1 increase,
    fun index => le_trans (bounded.2 index) ((ofRat_le_iff _ _).mpr increase)⟩

theorem TensorInfClose.refl (shape : Shape) (t : Shape.Index shape → DomainReal) :
    TensorInfClose shape 0 t t :=
  ⟨by decide, fun index => RealClose.refl (t index)⟩

theorem TensorInfClose.symm {shape : Shape} {radius : Rat}
    {actual ideal : Shape.Index shape → DomainReal}
    (close : TensorInfClose shape radius actual ideal) :
    TensorInfClose shape radius ideal actual :=
  ⟨close.1, fun index => (close.2 index).symm⟩

theorem TensorInfClose.mono {shape : Shape} {radius larger : Rat}
    {actual ideal : Shape.Index shape → DomainReal}
    (close : TensorInfClose shape radius actual ideal) (increase : radius ≤ larger) :
    TensorInfClose shape larger actual ideal :=
  ⟨Rat.le_trans close.1 increase, fun index => (close.2 index).mono increase⟩

@[trust_claim] theorem TensorInfClose.trans {shape : Shape} {first second : Rat}
    {actual middle ideal : Shape.Index shape → DomainReal}
    (head : TensorInfClose shape first actual middle)
    (tail : TensorInfClose shape second middle ideal) :
    TensorInfClose shape (first + second) actual ideal :=
  ⟨Rat.add_nonneg head.1 tail.1, fun index => (head.2 index).trans (tail.2 index)⟩

/-- Triangle inequality lifting an ideal `L∞` bound to the perturbed actual tensor. -/
@[trust_claim] theorem TensorInfClose.actual_infBound {shape : Shape} {radius bound : Rat}
    {actual ideal : Shape.Index shape → DomainReal}
    (close : TensorInfClose shape radius actual ideal)
    (idealBound : TensorInfBound shape bound ideal) :
    TensorInfBound shape (radius + bound) actual := by
  refine ⟨Rat.add_nonneg close.1 idealBound.1, fun index => ?_⟩
  have tri := abs_add_le (Dedekind.sub (actual index) (ideal index)) (ideal index)
  rw [sub_add_cancel] at tri
  rw [ofRat_add]
  exact le_trans tri (add_le_add (close.2 index).2 (idealBound.2 index))

@[trust_claim] theorem TensorLogClose.toRatioClose {shape : Shape} {radius : Rat}
    {actual ideal : Shape.Index shape → DomainReal}
    (close : TensorLogClose shape radius actual ideal) (small : radius < 1) :
    TensorRatioClose shape (1 - radius) (1 / (1 - radius)) actual ideal := by
  have loPos : 0 < 1 - radius := by grind
  have loLeOne : 1 - radius ≤ 1 := by have := close.1; grind
  have hiGeOne : 1 ≤ 1 / (1 - radius) :=
    (Probability.Analysis.Enclosure.le_div_iff_mul_le loPos).mpr
      (by rw [Rat.one_mul]; exact loLeOne)
  exact ⟨loPos, loLeOne, hiGeOne, fun index => (close.2 index).toRatioClose small⟩

@[trust_claim] theorem TensorLogClose.toInfClose_unit {shape : Shape} {radius : Rat}
    {actual ideal : Shape.Index shape → DomainReal}
    (close : TensorLogClose shape radius actual ideal) (small : radius < 1)
    (unit : ∀ index, le (ideal index) one) :
    TensorInfClose shape (radius / (1 - radius)) actual ideal := by
  have nonneg : 0 ≤ radius / (1 - radius) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg close.1 (Rat.le_of_lt (Rat.inv_pos.mpr (by grind)))
  exact ⟨nonneg, fun index => (close.2 index).toRealClose_unit small (unit index)⟩

@[trust_claim] theorem TensorRatioClose.toInfClose_unit {shape : Shape} {lo hi : Rat}
    {actual ideal : Shape.Index shape → DomainReal}
    (close : TensorRatioClose shape lo hi actual ideal)
    (unit : ∀ index, le (ideal index) one) :
    TensorInfClose shape (max (1 - lo) (hi - 1)) actual ideal := by
  have nonneg : 0 ≤ max (1 - lo) (hi - 1) :=
    Rat.le_trans (by have := close.2.1; grind) (rat_le_max_left (1 - lo) (hi - 1))
  exact ⟨nonneg, fun index => (close.2.2.2 index).toRealClose_unit (unit index)⟩

/-! ### `O(1)` bridges to `BoundedValueRel.uniformTensor` and `ValueRel` -/

/-- Lift a decoded uniform `L∞` tensor relation to `ValueRel` over `.real .all` in `O(1)`. -/
@[trust_claim] theorem TensorInfClose.toValueRel_all (profile : Identity.ProfileKey)
    {shape : Shape} {radius : Rat}
    {actualWords : ProfileValue profile (.tensor shape (.real .all))}
    {decoded : Shape.Index shape → Rat}
    {ideal : (Ty.tensor shape (.real .all)).denote Carrier.Base.base}
    (represented : ∀ index, (actualWords index).meaning = .finite (decoded index))
    (close : TensorInfClose shape radius (fun index => selection.ofRat (decoded index))
      (fun index => (ideal index).val)) :
    ValueRel profile (ty := .tensor shape (.real .all))
      (.bounded (.uniformTensor shape (.real .all radius))) actualWords ideal :=
  BoundedValueRel.uniformTensor fun index =>
    BoundedValueRel.real (represented index) rfl (close.2 index)

/-- Lift a decoded uniform `L∞` tensor relation to `ValueRel` over any domain in `O(1)`. -/
@[trust_claim] theorem TensorInfClose.toValueRel_domain (profile : Identity.ProfileKey)
    {shape : Shape} {domain : Domain} {radius : Rat}
    {actualWords : ProfileValue profile (.tensor shape (.real domain))}
    {decoded : Shape.Index shape → Rat}
    {ideal : (Ty.tensor shape (.real domain)).denote Carrier.Base.base}
    (represented : ∀ index, (actualWords index).meaning = .finite (decoded index))
    (holds : ∀ index, domain.HoldsRat (decoded index) = true)
    (close : TensorInfClose shape radius (fun index => selection.ofRat (decoded index))
      (fun index => (ideal index).val)) :
    ValueRel profile (ty := .tensor shape (.real domain))
      (.bounded (.uniformTensor shape (.real domain radius))) actualWords ideal :=
  BoundedValueRel.uniformTensor fun index =>
    BoundedValueRel.real (represented index) (holds index) (close.2 index)

/-- Lift a decoded uniform log-ratio tensor relation on `.positive` reals to `ValueRel` in `O(1)`. -/
@[trust_claim] theorem TensorLogClose.toValueRel_positive (profile : Identity.ProfileKey)
    {shape : Shape} {radius : Rat}
    {actualWords : ProfileValue profile (.tensor shape (.real .positive))}
    {decoded : Shape.Index shape → Rat}
    {ideal : (Ty.tensor shape (.real .positive)).denote Carrier.Base.base}
    (represented : ∀ index, (actualWords index).meaning = .finite (decoded index))
    (close : TensorLogClose shape radius (fun index => selection.ofRat (decoded index))
      (fun index => (ideal index).val)) :
    ValueRel profile (ty := .tensor shape (.real .positive))
      (.bounded (.uniformTensor shape (.log .positive radius))) actualWords ideal := by
  refine BoundedValueRel.uniformTensor fun index => ?_
  have posReal := (close.2 index).pos_iff.mpr (ideal index).property
  rw [← ofRat_zero] at posReal
  have posRat : (0 : Rat) < decoded index := (ofRat_lt_iff _ _).mp posReal
  exact BoundedValueRel.log (represented index)
    (by simp only [Domain.HoldsRat, decide_eq_true_eq]; exact posRat) (close.2 index)

/-- Lift a decoded uniform multiplicative ratio tensor relation on `.nonneg` reals to `ValueRel`
in `O(1)`. -/
@[trust_claim] theorem TensorRatioClose.toValueRel_nonneg (profile : Identity.ProfileKey)
    {shape : Shape} {lo hi : Rat}
    {actualWords : ProfileValue profile (.tensor shape (.real .nonneg))}
    {decoded : Shape.Index shape → Rat}
    {ideal : (Ty.tensor shape (.real .nonneg)).denote Carrier.Base.base}
    (represented : ∀ index, (actualWords index).meaning = .finite (decoded index))
    (close : TensorRatioClose shape lo hi (fun index => selection.ofRat (decoded index))
      (fun index => (ideal index).val)) :
    ValueRel profile (ty := .tensor shape (.real .nonneg))
      (.bounded (.uniformTensor shape (.ratio .nonneg lo hi))) actualWords ideal := by
  refine BoundedValueRel.uniformTensor fun index => ?_
  have nonnegReal := (close.2.2.2 index).actual_nonneg
  rw [← ofRat_zero] at nonnegReal
  have nonnegRat : (0 : Rat) ≤ decoded index := (ofRat_le_iff _ _).mp nonnegReal
  exact BoundedValueRel.ratio (represented index)
    (by simp only [Domain.HoldsRat, decide_eq_true_eq]; exact nonnegRat) (close.2.2.2 index)

/-- Extract a uniform `TensorInfClose` relation from a `BoundedValueRel.uniformTensor` witness. -/
@[trust_claim] theorem BoundedValueRel.toTensorInfClose {profile : Identity.ProfileKey}
    {shape : Shape} {domain : Domain} {radius : Rat}
    {actualWords : ProfileValue profile (.tensor shape (.real domain))}
    {ideal : (Ty.tensor shape (.real domain)).denote Carrier.Base.base}
    (nonneg : 0 ≤ radius)
    (related : BoundedValueRel profile (.uniformTensor shape (.real domain radius))
      actualWords ideal) :
    ∃ decoded : Shape.Index shape → Rat,
      (∀ index, (actualWords index).meaning = .finite (decoded index)) ∧
      TensorInfClose shape radius (fun index => selection.ofRat (decoded index))
        (fun index => (ideal index).val) := by
  have each : ∀ index, ∃ d : Rat, (actualWords index).meaning = .finite d ∧
      RealClose radius (selection.ofRat d) (ideal index).val := by
    intro index
    cases related.uniformTensor_at index with
    | real represented _ close => exact ⟨_, represented, close⟩
  refine ⟨fun index => Classical.choose (each index),
    fun index => (Classical.choose_spec (each index)).1,
    nonneg,
    fun index => (Classical.choose_spec (each index)).2⟩

/-! ### Exact Lipschitz constants (`ReLU`, `clamp`, `logistic`, `tanh`) -/

/-- Maximum of two Dedekind reals. -/
noncomputable def realMax (a b : DomainReal) : DomainReal := by
  classical
  exact if le a b then b else a

/-- Minimum of two Dedekind reals. -/
noncomputable def realMin (a b : DomainReal) : DomainReal := by
  classical
  exact if le a b then a else b

/-- Exact rectified linear unit `max(0, x)` over Dedekind reals. -/
noncomputable def realRelu (x : DomainReal) : DomainReal :=
  realMax zero x

/-- Exact interval clamping `max(lo, min(hi, x))` over Dedekind reals. -/
noncomputable def realClamp (lo hi x : DomainReal) : DomainReal :=
  realMax lo (realMin hi x)

/-- Exact logistic sigmoid `1 / (1 + exp (-x))` over Dedekind reals. -/
noncomputable def realLogistic (x : DomainReal) : DomainReal :=
  inverse (Dedekind.add one (exp (Dedekind.neg x)))

/-- Exact `max(c, ·)` is 1-Lipschitz. -/
@[trust_claim] theorem realMax_right_lipschitz (c a x : DomainReal) :
    le (abs (Dedekind.sub (realMax c a) (realMax c x))) (abs (Dedekind.sub a x)) := by
  classical
  unfold realMax
  by_cases ha : le c a <;> by_cases hx : le c x
  · simp only [ite_eq_left ha, ite_eq_left hx]
    exact le_refl _
  · simp only [ite_eq_left ha, ite_eq_right hx]
    have hxLt : le x c := le_of_lt (lt_of_not_le hx)
    have diffNonneg : le zero (Dedekind.sub a c) := sub_nonnegative ha
    have axNonneg : le zero (Dedekind.sub a x) := sub_nonnegative (le_trans hxLt ha)
    rw [abs_of_nonnegative diffNonneg, abs_of_nonnegative axNonneg]
    real_grind
  · simp only [ite_eq_right ha, ite_eq_left hx]
    have haLt : le a c := le_of_lt (lt_of_not_le ha)
    have diffNonpos : le (Dedekind.sub c x) zero := by real_grind
    have axNonpos : le (Dedekind.sub a x) zero := by real_grind
    rw [abs_of_nonpositive diffNonpos, abs_of_nonpositive axNonpos]
    real_grind
  · simp only [ite_eq_right ha, ite_eq_right hx, sub_self, abs_zero]
    exact abs_nonnegative _

/-- Exact `min(c, ·)` is 1-Lipschitz. -/
@[trust_claim] theorem realMin_right_lipschitz (c a x : DomainReal) :
    le (abs (Dedekind.sub (realMin c a) (realMin c x))) (abs (Dedekind.sub a x)) := by
  classical
  unfold realMin
  by_cases ha : le c a <;> by_cases hx : le c x
  · simp only [ite_eq_left ha, ite_eq_left hx, sub_self, abs_zero]
    exact abs_nonnegative _
  · simp only [ite_eq_left ha, ite_eq_right hx]
    have hxLe : le x c := le_of_lt (lt_of_not_le hx)
    have diffNonneg : le zero (Dedekind.sub c x) := sub_nonnegative hxLe
    have axNonneg : le zero (Dedekind.sub a x) := sub_nonnegative (le_trans hxLe ha)
    rw [abs_of_nonnegative diffNonneg, abs_of_nonnegative axNonneg]
    real_grind
  · simp only [ite_eq_right ha, ite_eq_left hx]
    have haLe : le a c := le_of_lt (lt_of_not_le ha)
    have diffNonpos : le (Dedekind.sub a c) zero := by real_grind
    have axNonpos : le (Dedekind.sub a x) zero := by real_grind
    rw [abs_of_nonpositive diffNonpos, abs_of_nonpositive axNonpos]
    real_grind
  · simp only [ite_eq_right ha, ite_eq_right hx]
    exact le_refl _

/-- `ReLU` is 1-Lipschitz on the whole real line. -/
@[trust_claim] theorem realRelu_lipschitz_one (a x : DomainReal) :
    le (abs (Dedekind.sub (realRelu a) (realRelu x))) (abs (Dedekind.sub a x)) :=
  realMax_right_lipschitz zero a x

/-- `clamp(lo, hi, ·)` is 1-Lipschitz on the whole real line. -/
@[trust_claim] theorem realClamp_lipschitz_one (lo hi a x : DomainReal) :
    le (abs (Dedekind.sub (realClamp lo hi a) (realClamp lo hi x))) (abs (Dedekind.sub a x)) :=
  le_trans (realMax_right_lipschitz lo (realMin hi a) (realMin hi x))
    (realMin_right_lipschitz hi a x)

/-- `realLogistic x` strictly lies in `(0, 1)`. -/
@[trust_claim] theorem realLogistic_bounds (x : DomainReal) :
    lt zero (realLogistic x) ∧ lt (realLogistic x) one := by
  have ePos := exp_positive (Dedekind.neg x)
  have denomGtOne : lt one (Dedekind.add one (exp (Dedekind.neg x))) := by
    have h := add_lt_add_left one ePos
    rwa [add_zero] at h
  have denomPos : lt zero (Dedekind.add one (exp (Dedekind.neg x))) :=
    lt_trans one_positive denomGtOne
  refine ⟨inverse_of_positive_positive denomPos, ?_⟩
  unfold realLogistic
  have step := mul_lt_mul_positive_right denomGtOne (inverse_of_positive_positive denomPos)
  rw [one_mul, mul_inverse_cancel (nonzero_of_positive denomPos)] at step
  exact step

private theorem hasDerivative_realLogistic (point : DomainReal) :
    HasDerivative realLogistic point
      (Dedekind.div (exp point)
        (Dedekind.mul (Dedekind.add (exp point) one) (Dedekind.add (exp point) one))) := by
  have ePos := exp_positive point
  have eNz := nonzero_of_positive ePos
  have denomPos : lt zero (Dedekind.add (exp point) one) := add_positive ePos one_positive
  have denomNz := nonzero_of_positive denomPos
  have invDenomPos : lt zero (Dedekind.add one (inverse (exp point))) :=
    add_positive one_positive (inverse_of_positive_positive ePos)
  have invDenomNz := nonzero_of_positive invDenomPos
  have eqForm : realLogistic = fun t => inverse (Dedekind.add one (inverse (exp t))) := by
    funext t
    unfold realLogistic
    rw [exp_neg]
  rw [eqForm]
  have dInvExp := hasDerivative_inverse (hasDerivative_exp point) eNz
  have dDenom := hasDerivative_add (hasDerivative_const one point) dInvExp
  have dLog := hasDerivative_inverse dDenom invDenomNz
  have derivEq :
      Dedekind.neg (Dedekind.div (Dedekind.add zero
          (Dedekind.neg (Dedekind.div (exp point) (Dedekind.mul (exp point) (exp point)))))
        (Dedekind.mul (Dedekind.add one (inverse (exp point)))
          (Dedekind.add one (inverse (exp point))))) =
      Dedekind.div (exp point)
        (Dedekind.mul (Dedekind.add (exp point) one) (Dedekind.add (exp point) one)) := by
    have sqNz : Dedekind.mul (Dedekind.add (exp point) one) (Dedekind.add (exp point) one) ≠ zero :=
      fun h => (mul_eq_zero_iff.mp h).elim denomNz denomNz
    have invSqNz : Dedekind.mul (Dedekind.add one (inverse (exp point)))
        (Dedekind.add one (inverse (exp point))) ≠ zero :=
      fun h => (mul_eq_zero_iff.mp h).elim invDenomNz invDenomNz
    have simpTop : Dedekind.add zero
        (Dedekind.neg (Dedekind.div (exp point) (Dedekind.mul (exp point) (exp point)))) =
        Dedekind.neg (inverse (exp point)) := by
      rw [zero_add]
      congr 1
      apply mul_right_cancel_of_nonzero eNz
      rw [inverse_mul_cancel eNz, div_eq_mul_inverse, inverse_mul eNz eNz]
      calc
        Dedekind.mul (Dedekind.mul (exp point)
            (Dedekind.mul (inverse (exp point)) (inverse (exp point)))) (exp point)
            = Dedekind.mul (Dedekind.mul (exp point) (inverse (exp point)))
                (Dedekind.mul (inverse (exp point)) (exp point)) := by real_grind
        _ = one := by rw [mul_inverse_cancel eNz, inverse_mul_cancel eNz, one_mul]
    rw [simpTop, neg_div, neg_neg]
    have denomScale : Dedekind.mul (exp point) (Dedekind.add one (inverse (exp point))) =
        Dedekind.add (exp point) one := by
      rw [mul_add, mul_one, mul_inverse_cancel eNz]
    have sqScale : Dedekind.mul (Dedekind.mul (exp point) (exp point))
        (Dedekind.mul (Dedekind.add one (inverse (exp point)))
          (Dedekind.add one (inverse (exp point)))) =
        Dedekind.mul (Dedekind.add (exp point) one) (Dedekind.add (exp point) one) := by
      rw [← denomScale, mul_mul_mul_comm]
    apply mul_right_cancel_of_nonzero sqNz
    rw [div_mul_cancel _ sqNz, ← sqScale, div_eq_mul_inverse]
    have assoc : Dedekind.mul (Dedekind.mul (inverse (exp point))
        (inverse (Dedekind.mul (Dedekind.add one (inverse (exp point)))
          (Dedekind.add one (inverse (exp point))))))
        (Dedekind.mul (Dedekind.mul (exp point) (exp point))
          (Dedekind.mul (Dedekind.add one (inverse (exp point)))
            (Dedekind.add one (inverse (exp point))))) =
        Dedekind.mul (Dedekind.mul (inverse (exp point)) (Dedekind.mul (exp point) (exp point)))
          (Dedekind.mul (inverse (Dedekind.mul (Dedekind.add one (inverse (exp point)))
            (Dedekind.add one (inverse (exp point)))))
            (Dedekind.mul (Dedekind.add one (inverse (exp point)))
              (Dedekind.add one (inverse (exp point))))) :=
      mul_mul_mul_comm _ _ _ _
    rw [assoc, inverse_mul_cancel invSqNz, mul_one, ← mul_assoc, inverse_mul_cancel eNz, one_mul]
  rw [derivEq] at dLog
  exact dLog

private theorem logistic_deriv_le_quarter (e : DomainReal) (ePos : lt zero e) :
    le (Dedekind.div e (Dedekind.mul (Dedekind.add e one) (Dedekind.add e one)))
      (selection.ofRat (1 / 4)) := by
  have denomPos : lt zero (Dedekind.add e one) := add_positive ePos one_positive
  have sqPos : lt zero (Dedekind.mul (Dedekind.add e one) (Dedekind.add e one)) :=
    mul_positive denomPos denomPos
  have sqNz := nonzero_of_positive sqPos
  have fourPos : lt zero (selection.ofRat 4) := by
    rw [← ofRat_zero]; exact (ofRat_lt_iff _ _).mpr (by decide)
  have diffSq : le zero (Dedekind.mul (Dedekind.sub e one) (Dedekind.sub e one)) :=
    mul_self_nonnegative _
  have fourEq : selection.ofRat (4 : Rat) =
      Dedekind.add (Dedekind.add one one) (Dedekind.add one one) := by
    rw [← ofRat_one, ← ofRat_add, ← ofRat_add]
    congr 1
    decide +kernel
  have expand : Dedekind.mul (Dedekind.sub e one) (Dedekind.sub e one) =
      Dedekind.sub (Dedekind.mul (Dedekind.add e one) (Dedekind.add e one))
        (Dedekind.mul (selection.ofRat 4) e) := by
    rw [fourEq]
    real_grind
  have ineq : le (Dedekind.mul (selection.ofRat 4) e)
      (Dedekind.mul (Dedekind.add e one) (Dedekind.add e one)) := by
    rw [expand] at diffSq
    real_grind
  have qEq : Dedekind.mul (selection.ofRat (1 / 4)) (selection.ofRat 4) = one := by
    rw [← ofRat_mul, show (1 / 4 : Rat) * 4 = 1 by decide +kernel, ofRat_one]
  have scaled := mul_le_mul_nonnegative_left ineq (le_of_lt (by
    rw [← ofRat_zero]; exact (ofRat_lt_iff _ _).mpr (by decide +kernel : (0 : Rat) < 1 / 4)))
  rw [← mul_assoc, qEq, one_mul] at scaled
  have divStep := div_le_div_right sqPos scaled
  rw [mul_div_assoc, div_self sqNz, mul_one] at divStep
  exact divStep

private theorem realLogistic_monotone_and_lip {x a : DomainReal} (ordered : le x a) :
    le (realLogistic x) (realLogistic a) ∧
      le (Dedekind.sub (realLogistic a) (realLogistic x))
        (Dedekind.mul (selection.ofRat (1 / 4)) (Dedekind.sub a x)) := by
  have loLt : lt (Dedekind.sub x one) x := by
    have := one_positive; real_grind
  have hiLt : lt a (Dedekind.add a one) := by
    have := one_positive; real_grind
  have mono := le_of_hasDerivative_nonnegative
    (fun point _ _ => hasDerivative_realLogistic point)
    (fun point _ _ => by
      have ePos := exp_positive point
      have sqPos := mul_positive (add_positive ePos one_positive) (add_positive ePos one_positive)
      rw [div_eq_mul_inverse]
      exact mul_nonnegative (le_of_lt ePos) (le_of_lt (inverse_of_positive_positive sqPos)))
    loLt hiLt ordered
  have gapMono := le_of_hasDerivative_nonnegative
    (function := fun t => Dedekind.sub (Dedekind.mul (selection.ofRat (1 / 4)) t) (realLogistic t))
    (derivative := fun t => Dedekind.sub (selection.ofRat (1 / 4))
      (Dedekind.div (exp t) (Dedekind.mul (Dedekind.add (exp t) one) (Dedekind.add (exp t) one))))
    (fun point _ _ => by
      have dLin := hasDerivative_smul (selection.ofRat (1 / 4)) (hasDerivative_identity point)
      rw [mul_one] at dLin
      exact hasDerivative_sub dLin (hasDerivative_realLogistic point))
    (fun point _ _ => sub_nonnegative (logistic_deriv_le_quarter (exp point) (exp_positive point)))
    loLt hiLt ordered
  refine ⟨mono, ?_⟩
  have rearranged : le (Dedekind.sub (realLogistic a) (realLogistic x))
      (Dedekind.sub (Dedekind.mul (selection.ofRat (1 / 4)) a)
        (Dedekind.mul (selection.ofRat (1 / 4)) x)) := by
    real_grind
  rwa [← mul_sub] at rearranged

/-- `realLogistic` has optimal Lipschitz constant `1 / 4` on the whole real line. -/
@[trust_claim] theorem realLogistic_lipschitz_quarter (a x : DomainReal) :
    le (abs (Dedekind.sub (realLogistic a) (realLogistic x)))
      (Dedekind.mul (selection.ofRat (1 / 4)) (abs (Dedekind.sub a x))) := by
  rcases le_total x a with ordered | reverse
  · have h := realLogistic_monotone_and_lip ordered
    rw [abs_of_nonnegative (sub_nonnegative h.1), abs_of_nonnegative (sub_nonnegative ordered)]
    exact h.2
  · have h := realLogistic_monotone_and_lip reverse
    rw [abs_sub_comm (realLogistic a), abs_sub_comm a,
      abs_of_nonnegative (sub_nonnegative h.1), abs_of_nonnegative (sub_nonnegative reverse)]
    exact h.2

/-- Exact algebraic identity `tanh x = 2 * logistic (2 * x) - 1`. -/
@[trust_claim] theorem realTanh_eq_logistic (x : DomainReal) :
    ValueRelations.realTanh x =
      Dedekind.sub (Dedekind.mul (Dedekind.add one one) (realLogistic (Dedekind.add x x))) one := by
  unfold ValueRelations.realTanh realLogistic
  have ePos := exp_positive x
  have eNegPos := exp_positive (Dedekind.neg x)
  have sumPos := add_positive ePos eNegPos
  have sumNz := nonzero_of_positive sumPos
  have lDenomPos := add_positive one_positive (exp_positive (Dedekind.neg (Dedekind.add x x)))
  have lDenomNz := nonzero_of_positive lDenomPos
  have expProd : Dedekind.mul (exp x) (exp (Dedekind.neg (Dedekind.add x x))) =
      exp (Dedekind.neg x) := by
    rw [← exp_add]
    congr 1
    real_grind
  have denomRel : Dedekind.mul (exp x)
      (Dedekind.add one (exp (Dedekind.neg (Dedekind.add x x)))) =
      Dedekind.add (exp x) (exp (Dedekind.neg x)) := by
    rw [mul_add, mul_one, expProd]
  apply mul_right_cancel_of_nonzero sumNz
  rw [div_mul_cancel _ sumNz, sub_mul, one_mul]
  have prodEq : Dedekind.mul
      (Dedekind.mul (Dedekind.add one one)
        (inverse (Dedekind.add one (exp (Dedekind.neg (Dedekind.add x x))))))
      (Dedekind.add (exp x) (exp (Dedekind.neg x))) =
      Dedekind.mul (Dedekind.add one one) (exp x) := by
    rw [← denomRel, mul_comm (exp x)]
    calc
      Dedekind.mul
          (Dedekind.mul (Dedekind.add one one)
            (inverse (Dedekind.add one (exp (Dedekind.neg (Dedekind.add x x))))))
          (Dedekind.mul (Dedekind.add one (exp (Dedekind.neg (Dedekind.add x x)))) (exp x))
          = Dedekind.mul
              (Dedekind.mul (Dedekind.add one one)
                (Dedekind.mul
                  (inverse (Dedekind.add one (exp (Dedekind.neg (Dedekind.add x x)))))
                  (Dedekind.add one (exp (Dedekind.neg (Dedekind.add x x))))))
              (exp x) := by real_grind
      _ = Dedekind.mul (Dedekind.add one one) (exp x) := by
            rw [inverse_mul_cancel lDenomNz, mul_one]
  rw [prodEq]
  real_grind

/-- `realTanh` has optimal Lipschitz constant `1` on the whole real line. -/
@[trust_claim] theorem realTanh_lipschitz_one (a x : DomainReal) :
    le (abs (Dedekind.sub (ValueRelations.realTanh a) (ValueRelations.realTanh x)))
      (abs (Dedekind.sub a x)) := by
  rw [realTanh_eq_logistic a, realTanh_eq_logistic x]
  have diffEq : Dedekind.sub
      (Dedekind.sub (Dedekind.mul (Dedekind.add one one) (realLogistic (Dedekind.add a a))) one)
      (Dedekind.sub (Dedekind.mul (Dedekind.add one one) (realLogistic (Dedekind.add x x))) one) =
      Dedekind.mul (Dedekind.add one one)
        (Dedekind.sub (realLogistic (Dedekind.add a a)) (realLogistic (Dedekind.add x x))) := by
    real_grind
  have twoPos : lt zero (Dedekind.add one one) := add_positive one_positive one_positive
  rw [diffEq, abs_mul, abs_of_nonnegative (le_of_lt twoPos)]
  have lip := realLogistic_lipschitz_quarter (Dedekind.add a a) (Dedekind.add x x)
  have scaled := mul_le_mul_nonnegative_left lip (le_of_lt twoPos)
  have argEq : Dedekind.sub (Dedekind.add a a) (Dedekind.add x x) =
      Dedekind.mul (Dedekind.add one one) (Dedekind.sub a x) := by
    real_grind
  rw [argEq, abs_mul, abs_of_nonnegative (le_of_lt twoPos)] at scaled
  have constEq : Dedekind.mul (Dedekind.add one one)
      (Dedekind.mul (selection.ofRat (1 / 4))
        (Dedekind.mul (Dedekind.add one one) (abs (Dedekind.sub a x)))) =
      abs (Dedekind.sub a x) := by
    have twoRat : Dedekind.add one one = selection.ofRat 2 := by
      rw [← ofRat_one, ← ofRat_add]; congr 1; decide +kernel
    rw [twoRat, ← mul_assoc, ← mul_assoc, ← ofRat_mul, ← ofRat_mul,
      show (2 : Rat) * (1 / 4) * 2 = 1 by decide +kernel, ofRat_one, one_mul]
  rwa [constEq] at scaled

/-- Generic Lipschitz error propagation for `RealClose`. -/
@[trust_claim] theorem _root_.RePPL.Execution.Error.ValueRelations.RealClose.of_lipschitz
    {f : DomainReal → DomainReal} {lip radius : Rat} {actual ideal : DomainReal}
    (lipNonneg : 0 ≤ lip)
    (lipschitz : ∀ u v, le (abs (Dedekind.sub (f u) (f v)))
      (Dedekind.mul (selection.ofRat lip) (abs (Dedekind.sub u v))))
    (close : RealClose radius actual ideal) :
    RealClose (lip * radius) (f actual) (f ideal) := by
  refine ⟨Rat.mul_nonneg lipNonneg close.1, ?_⟩
  rw [ofRat_mul]
  exact le_trans (lipschitz actual ideal)
    (mul_le_mul_nonnegative_left close.2
      (by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr lipNonneg))

/-! ### Compositional elementwise tensor laws under `FloatSpec` and `OpULPSpec` -/

/-- Exact elementwise tensor addition preserves `L∞` closeness. -/
@[trust_claim] theorem TensorInfClose.add_exact {shape : Shape} {eA eB : Rat}
    {a b x y : Shape.Index shape → DomainReal}
    (left : TensorInfClose shape eA a x) (right : TensorInfClose shape eB b y) :
    TensorInfClose shape (eA + eB)
      (fun index => Dedekind.add (a index) (b index))
      (fun index => Dedekind.add (x index) (y index)) :=
  ⟨Rat.add_nonneg left.1 right.1, fun index => (left.2 index).add (right.2 index)⟩

/-- Exact elementwise tensor subtraction preserves `L∞` closeness. -/
@[trust_claim] theorem TensorInfClose.sub_exact {shape : Shape} {eA eB : Rat}
    {a b x y : Shape.Index shape → DomainReal}
    (left : TensorInfClose shape eA a x) (right : TensorInfClose shape eB b y) :
    TensorInfClose shape (eA + eB)
      (fun index => Dedekind.sub (a index) (b index))
      (fun index => Dedekind.sub (x index) (y index)) :=
  ⟨Rat.add_nonneg left.1 right.1, fun index => (left.2 index).sub (right.2 index)⟩

/-- Exact elementwise tensor multiplication preserves `L∞` closeness using ideal `L∞` norms. -/
@[trust_claim] theorem TensorInfClose.mul_exact {shape : Shape} {eA eB mA mB : Rat}
    {a b x y : Shape.Index shape → DomainReal}
    (left : TensorInfClose shape eA a x) (right : TensorInfClose shape eB b y)
    (boundA : TensorInfBound shape mA x) (boundB : TensorInfBound shape mB y) :
    TensorInfClose shape (eA * (eB + mB) + mA * eB)
      (fun index => Dedekind.mul (a index) (b index))
      (fun index => Dedekind.mul (x index) (y index)) :=
  ⟨Rat.add_nonneg (Rat.mul_nonneg left.1 (Rat.add_nonneg right.1 boundB.1))
      (Rat.mul_nonneg boundA.1 right.1),
    fun index => (left.2 index).mul (right.2 index) boundA.1 boundB.1
      (boundA.2 index) (boundB.2 index)⟩

/-- Rounded elementwise binary tensor addition under `OpULPSpec`. -/
@[trust_claim] theorem TensorInfClose.add_op {shape : Shape} {ops : OpULPSpec}
    {eA eB mA mB : Rat} {a b x y : Shape.Index shape → DomainReal}
    {out : Shape.Index shape → Rat}
    (left : TensorInfClose shape eA a x) (right : TensorInfClose shape eB b y)
    (boundA : TensorInfBound shape mA x) (boundB : TensorInfBound shape mB y)
    (noOverflow : (eA + mA) + (eB + mB) < ops.format.overflowThreshold)
    (rounded : ∀ index,
      OpBinaryRoundLaw ops .add (Dedekind.add (a index) (b index)) (out index)) :
    TensorInfClose shape
      ((ops.binary .add).relError ops.format * ((eA + mA) + (eB + mB)) +
        (ops.binary .add).absError ops.format + (eA + eB))
      (fun index => selection.ofRat (out index))
      (fun index => Dedekind.add (x index) (y index)) := by
  have actA := left.actual_infBound boundA
  have actB := right.actual_infBound boundB
  have exactClose := left.add_exact right
  have boundOutNonneg : 0 ≤ (eA + mA) + (eB + mB) := Rat.add_nonneg actA.1 actB.1
  refine ⟨Rat.add_nonneg
      (Rat.add_nonneg (Rat.mul_nonneg ((ops.binary .add).relError_nonneg ops.format) boundOutNonneg)
        ((ops.binary .add).absError_nonneg ops.format))
      exactClose.1,
    fun index => ?_⟩
  have sumBound : le (abs (Dedekind.add (a index) (b index)))
      (selection.ofRat ((eA + mA) + (eB + mB))) := by
    rw [ofRat_add]
    exact le_trans (abs_add_le (a index) (b index)) (add_le_add (actA.2 index) (actB.2 index))
  have roundClose := (rounded index).toRealClose
    (lt_of_le_of_lt sumBound ((ofRat_lt_iff _ _).mpr noOverflow)) boundOutNonneg sumBound
  exact roundClose.trans (exactClose.2 index)

/-- Rounded elementwise binary tensor subtraction under `OpULPSpec`. -/
@[trust_claim] theorem TensorInfClose.sub_op {shape : Shape} {ops : OpULPSpec}
    {eA eB mA mB : Rat} {a b x y : Shape.Index shape → DomainReal}
    {out : Shape.Index shape → Rat}
    (left : TensorInfClose shape eA a x) (right : TensorInfClose shape eB b y)
    (boundA : TensorInfBound shape mA x) (boundB : TensorInfBound shape mB y)
    (noOverflow : (eA + mA) + (eB + mB) < ops.format.overflowThreshold)
    (rounded : ∀ index,
      OpBinaryRoundLaw ops .sub (Dedekind.sub (a index) (b index)) (out index)) :
    TensorInfClose shape
      ((ops.binary .sub).relError ops.format * ((eA + mA) + (eB + mB)) +
        (ops.binary .sub).absError ops.format + (eA + eB))
      (fun index => selection.ofRat (out index))
      (fun index => Dedekind.sub (x index) (y index)) := by
  have actA := left.actual_infBound boundA
  have actB := right.actual_infBound boundB
  have exactClose := left.sub_exact right
  have boundOutNonneg : 0 ≤ (eA + mA) + (eB + mB) := Rat.add_nonneg actA.1 actB.1
  refine ⟨Rat.add_nonneg
      (Rat.add_nonneg (Rat.mul_nonneg ((ops.binary .sub).relError_nonneg ops.format) boundOutNonneg)
        ((ops.binary .sub).absError_nonneg ops.format))
      exactClose.1,
    fun index => ?_⟩
  have subBound : le (abs (Dedekind.sub (a index) (b index)))
      (selection.ofRat ((eA + mA) + (eB + mB))) := by
    rw [sub_eq_add_neg, ofRat_add]
    have tri := abs_add_le (a index) (Dedekind.neg (b index))
    rw [abs_neg] at tri
    exact le_trans tri (add_le_add (actA.2 index) (actB.2 index))
  have roundClose := (rounded index).toRealClose
    (lt_of_le_of_lt subBound ((ofRat_lt_iff _ _).mpr noOverflow)) boundOutNonneg subBound
  exact roundClose.trans (exactClose.2 index)

/-- Rounded elementwise binary tensor multiplication under `OpULPSpec`. -/
@[trust_claim] theorem TensorInfClose.mul_op {shape : Shape} {ops : OpULPSpec}
    {eA eB mA mB : Rat} {a b x y : Shape.Index shape → DomainReal}
    {out : Shape.Index shape → Rat}
    (left : TensorInfClose shape eA a x) (right : TensorInfClose shape eB b y)
    (boundA : TensorInfBound shape mA x) (boundB : TensorInfBound shape mB y)
    (noOverflow : (eA + mA) * (eB + mB) < ops.format.overflowThreshold)
    (rounded : ∀ index,
      OpBinaryRoundLaw ops .mul (Dedekind.mul (a index) (b index)) (out index)) :
    TensorInfClose shape
      ((ops.binary .mul).relError ops.format * ((eA + mA) * (eB + mB)) +
        (ops.binary .mul).absError ops.format + (eA * (eB + mB) + mA * eB))
      (fun index => selection.ofRat (out index))
      (fun index => Dedekind.mul (x index) (y index)) := by
  have actA := left.actual_infBound boundA
  have actB := right.actual_infBound boundB
  have exactClose := left.mul_exact right boundA boundB
  have boundOutNonneg : 0 ≤ (eA + mA) * (eB + mB) := Rat.mul_nonneg actA.1 actB.1
  refine ⟨Rat.add_nonneg
      (Rat.add_nonneg (Rat.mul_nonneg ((ops.binary .mul).relError_nonneg ops.format) boundOutNonneg)
        ((ops.binary .mul).absError_nonneg ops.format))
      exactClose.1,
    fun index => ?_⟩
  have mulBound : le (abs (Dedekind.mul (a index) (b index)))
      (selection.ofRat ((eA + mA) * (eB + mB))) := by
    rw [ofRat_mul]
    exact abs_mul_le_of_le (actA.2 index) (actB.2 index)
  have roundClose := (rounded index).toRealClose
    (lt_of_le_of_lt mulBound ((ofRat_lt_iff _ _).mpr noOverflow)) boundOutNonneg mulBound
  exact roundClose.trans (exactClose.2 index)

/-- Generic elementwise Lipschitz unary tensor map with per-entry rounding slack `roundErr`. -/
@[trust_claim] theorem TensorInfClose.map_lipschitz {shape : Shape}
    {f : DomainReal → DomainReal} {lip inputErr roundErr : Rat}
    {a x out : Shape.Index shape → DomainReal}
    (lipNonneg : 0 ≤ lip) (roundNonneg : 0 ≤ roundErr)
    (lipschitz : ∀ u v, le (abs (Dedekind.sub (f u) (f v)))
      (Dedekind.mul (selection.ofRat lip) (abs (Dedekind.sub u v))))
    (inputClose : TensorInfClose shape inputErr a x)
    (rounded : ∀ index, RealClose roundErr (out index) (f (a index))) :
    TensorInfClose shape (roundErr + lip * inputErr) out (fun index => f (x index)) :=
  ⟨Rat.add_nonneg roundNonneg (Rat.mul_nonneg lipNonneg inputClose.1),
    fun index => (rounded index).trans ((inputClose.2 index).of_lipschitz lipNonneg lipschitz)⟩

/-- Elementwise `tanh` under `OpULPSpec`, exploiting Lipschitz constant `1` and `|tanh| < 1`. -/
@[trust_claim] theorem TensorInfClose.tanh_op {shape : Shape} {ops : OpULPSpec}
    {inputErr : Rat} {a x : Shape.Index shape → DomainReal} {out : Shape.Index shape → Rat}
    (inputClose : TensorInfClose shape inputErr a x)
    (noOverflow : (1 : Rat) < ops.format.overflowThreshold)
    (rounded : ∀ index,
      OpUnaryRoundLaw ops .tanh (ValueRelations.realTanh (a index)) (out index)) :
    TensorInfClose shape
      ((ops.unary .tanh).relError ops.format + (ops.unary .tanh).absError ops.format + inputErr)
      (fun index => selection.ofRat (out index))
      (fun index => ValueRelations.realTanh (x index)) := by
  have roundNonneg : 0 ≤ (ops.unary .tanh).relError ops.format +
      (ops.unary .tanh).absError ops.format :=
    Rat.add_nonneg ((ops.unary .tanh).relError_nonneg ops.format)
      ((ops.unary .tanh).absError_nonneg ops.format)
  have res := inputClose.map_lipschitz (f := ValueRelations.realTanh) (lip := 1)
    (roundErr := (ops.unary .tanh).relError ops.format + (ops.unary .tanh).absError ops.format)
    (by decide) roundNonneg
    (fun u v => by rw [ofRat_one, one_mul]; exact realTanh_lipschitz_one u v)
    (fun index => by
      have ltOne : lt (abs (ValueRelations.realTanh (a index))) (selection.ofRat 1) := by
        rw [ofRat_one]; exact ValueRelations.realTanh_abs_lt_one (a index)
      have rc := (rounded index).toRealClose
        (lt_trans ltOne ((ofRat_lt_iff _ _).mpr noOverflow)) (by decide) (le_of_lt ltOne)
      simpa only [Rat.mul_one] using rc)
  simpa only [Rat.one_mul] using res

/-- Exact elementwise `ReLU` is nonexpansive in `L∞`. -/
@[trust_claim] theorem TensorInfClose.relu_exact {shape : Shape} {inputErr : Rat}
    {a x : Shape.Index shape → DomainReal} (inputClose : TensorInfClose shape inputErr a x) :
    TensorInfClose shape inputErr (fun index => realRelu (a index))
      (fun index => realRelu (x index)) := by
  have res := inputClose.map_lipschitz (f := realRelu) (lip := 1) (roundErr := 0)
    (by decide) (by decide)
    (fun u v => by rw [ofRat_one, one_mul]; exact realRelu_lipschitz_one u v)
    (fun index => RealClose.refl _)
  simpa only [Rat.zero_add, Rat.one_mul] using res

/-- Exact elementwise `clamp(lo, hi, ·)` is nonexpansive in `L∞`. -/
@[trust_claim] theorem TensorInfClose.clamp_exact {shape : Shape} (lo hi : DomainReal)
    {inputErr : Rat} {a x : Shape.Index shape → DomainReal}
    (inputClose : TensorInfClose shape inputErr a x) :
    TensorInfClose shape inputErr (fun index => realClamp lo hi (a index))
      (fun index => realClamp lo hi (x index)) := by
  have res := inputClose.map_lipschitz (f := realClamp lo hi) (lip := 1) (roundErr := 0)
    (by decide) (by decide)
    (fun u v => by rw [ofRat_one, one_mul]; exact realClamp_lipschitz_one lo hi u v)
    (fun index => RealClose.refl _)
  simpa only [Rat.zero_add, Rat.one_mul] using res

/-- Elementwise `logistic` with per-entry rounding slack `roundErr` contracts `L∞` error by `1 / 4`. -/
@[trust_claim] theorem TensorInfClose.logistic_rounded {shape : Shape}
    {inputErr roundErr : Rat} {a x out : Shape.Index shape → DomainReal}
    (roundNonneg : 0 ≤ roundErr)
    (inputClose : TensorInfClose shape inputErr a x)
    (rounded : ∀ index, RealClose roundErr (out index) (realLogistic (a index))) :
    TensorInfClose shape (roundErr + (1 / 4) * inputErr) out
      (fun index => realLogistic (x index)) :=
  inputClose.map_lipschitz (by decide +kernel) roundNonneg realLogistic_lipschitz_quarter rounded

/-! ### Higham depth-`d` binary reduction trees (`O(1)` proof size) -/

/-- Nonempty binary reduction tree of depth `d` summing signed reals where each
internal addition satisfies the IEEE-754 / `OpErrorModel` bound
`|out - (left + right)| ≤ u * |left + right| + η`. -/
inductive SignedSumTree (u η : Rat) : Nat → List DomainReal → DomainReal → Prop where
  | leaf (x : DomainReal) : SignedSumTree u η 0 [x] x
  | add {d1 d2 : Nat} {leftTerms rightTerms : List DomainReal}
      {leftVal rightVal outVal : DomainReal} :
    SignedSumTree u η d1 leftTerms leftVal →
    SignedSumTree u η d2 rightTerms rightVal →
    le (abs (Dedekind.sub outVal (Dedekind.add leftVal rightVal)))
      (Dedekind.add (Dedekind.mul (selection.ofRat u) (abs (Dedekind.add leftVal rightVal)))
        (selection.ofRat η)) →
    SignedSumTree u η (max d1 d2 + 1) (leftTerms ++ rightTerms) outVal

/-- Lift an `OpBinaryRoundLaw ops .add` rounding witness directly into the `SignedSumTree`
step condition. -/
@[trust_claim] theorem SignedSumTree.add_of_opLaw {ops : OpULPSpec}
    {d1 d2 : Nat} {leftTerms rightTerms : List DomainReal}
    {leftVal rightVal : DomainReal} {out : Rat}
    (left : SignedSumTree ((ops.binary .add).relError ops.format)
      ((ops.binary .add).absError ops.format) d1 leftTerms leftVal)
    (right : SignedSumTree ((ops.binary .add).relError ops.format)
      ((ops.binary .add).absError ops.format) d2 rightTerms rightVal)
    (noOverflow : lt (abs (Dedekind.add leftVal rightVal))
      (selection.ofRat ops.format.overflowThreshold))
    (law : OpBinaryRoundLaw ops .add (Dedekind.add leftVal rightVal) out) :
    SignedSumTree ((ops.binary .add).relError ops.format)
      ((ops.binary .add).absError ops.format) (max d1 d2 + 1)
      (leftTerms ++ rightTerms) (selection.ofRat out) :=
  SignedSumTree.add left right (law.relAbs_bound noOverflow)

theorem SignedSumTree.length_pos {u η : Rat} {d : Nat} {terms : List DomainReal}
    {actual : DomainReal} (tree : SignedSumTree u η d terms actual) :
    1 ≤ terms.length := by
  induction tree with
  | leaf _ => exact Nat.le_refl 1
  | add _ _ _ leftIH rightIH =>
      rw [List.length_append]
      omega

private theorem listSum_abs_nonneg : ∀ terms : List DomainReal,
    le zero (additiveLaws.listSum (terms.map abs))
  | [] => by simp only [List.map_nil, additiveLaws.listSum_nil]; exact le_refl zero
  | head :: tail => by
      simp only [List.map_cons, additiveLaws.listSum_cons]
      have h := add_le_add (abs_nonnegative head) (listSum_abs_nonneg tail)
      rwa [add_zero] at h

theorem abs_listSum_le_listSum_abs : ∀ terms : List DomainReal,
    le (abs (additiveLaws.listSum terms)) (additiveLaws.listSum (terms.map abs))
  | [] => by simp only [List.map_nil, additiveLaws.listSum_nil, abs_zero]; exact le_refl zero
  | head :: tail => by
      simp only [List.map_cons, additiveLaws.listSum_cons]
      exact le_trans (abs_add_le head (additiveLaws.listSum tail))
        (add_le_add (le_refl (abs head)) (abs_listSum_le_listSum_abs tail))

/-- Exact exponential Higham tree-summation bound for any binary reduction tree of depth `d`:
`|actual - ∑ terms| ≤ ((1 + u)^d - 1) * ∑ |terms| + (1 + u)^d * (len - 1) * η`. -/
@[trust_claim] theorem SignedSumTree.forward_error_pow {u η : Rat} {d : Nat}
    {terms : List DomainReal} {actual : DomainReal}
    (uNonneg : 0 ≤ u) (etaNonneg : 0 ≤ η)
    (tree : SignedSumTree u η d terms actual) :
    le (abs (Dedekind.sub actual (additiveLaws.listSum terms)))
      (Dedekind.add
        (Dedekind.mul (selection.ofRat ((1 + u) ^ d - 1))
          (additiveLaws.listSum (terms.map abs)))
        (selection.ofRat ((1 + u) ^ d * (((terms.length - 1 : Nat) : Rat) * η)))) := by
  induction tree with
  | leaf x =>
      simp only [List.length_singleton, Nat.sub_self, List.map_cons, List.map_nil,
        additiveLaws.listSum_cons, additiveLaws.listSum_nil, add_zero, sub_self, abs_zero,
        Rat.pow_zero, show (1 : Rat) - 1 = 0 by decide +kernel,
        show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.mul_zero, ofRat_zero, zero_mul]
      exact le_refl zero
  | @add d1 d2 lTerms rTerms lVal rVal outVal lTree rTree step lIH rIH =>
      let d := max d1 d2
      have lLenPos := lTree.length_pos
      have rLenPos := rTree.length_pos
      have pow1Le : (1 + u) ^ d1 ≤ (1 + u) ^ d :=
        rat_pow_monotone_of_one_le (by grind) (Nat.le_max_left d1 d2)
      have pow2Le : (1 + u) ^ d2 ≤ (1 + u) ^ d :=
        rat_pow_monotone_of_one_le (by grind) (Nat.le_max_right d1 d2)
      have lAbsNonneg := listSum_abs_nonneg lTerms
      have rAbsNonneg := listSum_abs_nonneg rTerms
      have lCoeffLe : le (selection.ofRat ((1 + u) ^ d1 - 1)) (selection.ofRat ((1 + u) ^ d - 1)) :=
        (ofRat_le_iff _ _).mpr (by grind)
      have rCoeffLe : le (selection.ofRat ((1 + u) ^ d2 - 1)) (selection.ofRat ((1 + u) ^ d - 1)) :=
        (ofRat_le_iff _ _).mpr (by grind)
      have lEtaLe : le (selection.ofRat ((1 + u) ^ d1 * (((lTerms.length - 1 : Nat) : Rat) * η)))
          (selection.ofRat ((1 + u) ^ d * (((lTerms.length - 1 : Nat) : Rat) * η))) :=
        (ofRat_le_iff _ _).mpr (Rat.mul_le_mul_of_nonneg_right pow1Le
          (Rat.mul_nonneg Rat.natCast_nonneg etaNonneg))
      have rEtaLe : le (selection.ofRat ((1 + u) ^ d2 * (((rTerms.length - 1 : Nat) : Rat) * η)))
          (selection.ofRat ((1 + u) ^ d * (((rTerms.length - 1 : Nat) : Rat) * η))) :=
        (ofRat_le_iff _ _).mpr (Rat.mul_le_mul_of_nonneg_right pow2Le
          (Rat.mul_nonneg Rat.natCast_nonneg etaNonneg))
      have lBound : le (abs (Dedekind.sub lVal (additiveLaws.listSum lTerms)))
          (Dedekind.add
            (Dedekind.mul (selection.ofRat ((1 + u) ^ d - 1))
              (additiveLaws.listSum (lTerms.map abs)))
            (selection.ofRat ((1 + u) ^ d * (((lTerms.length - 1 : Nat) : Rat) * η)))) :=
        le_trans lIH (add_le_add (mul_le_mul_nonnegative_right lCoeffLe lAbsNonneg) lEtaLe)
      have rBound : le (abs (Dedekind.sub rVal (additiveLaws.listSum rTerms)))
          (Dedekind.add
            (Dedekind.mul (selection.ofRat ((1 + u) ^ d - 1))
              (additiveLaws.listSum (rTerms.map abs)))
            (selection.ofRat ((1 + u) ^ d * (((rTerms.length - 1 : Nat) : Rat) * η)))) :=
        le_trans rIH (add_le_add (mul_le_mul_nonnegative_right rCoeffLe rAbsNonneg) rEtaLe)
      have errSum : le (abs (Dedekind.sub (Dedekind.add lVal rVal)
            (additiveLaws.listSum (lTerms ++ rTerms))))
          (Dedekind.add
            (Dedekind.mul (selection.ofRat ((1 + u) ^ d - 1))
              (additiveLaws.listSum ((lTerms ++ rTerms).map abs)))
            (selection.ofRat ((1 + u) ^ d *
              ((((lTerms.length - 1 : Nat) : Rat) + ((rTerms.length - 1 : Nat) : Rat)) * η)))) := by
        rw [additiveLaws.listSum_append, add_sub_add_comm, List.map_append,
          additiveLaws.listSum_append]
        have combined := le_trans (abs_add_le _ _) (add_le_add lBound rBound)
        have rhsEq : Dedekind.add
            (Dedekind.add
              (Dedekind.mul (selection.ofRat ((1 + u) ^ d - 1))
                (additiveLaws.listSum (lTerms.map abs)))
              (selection.ofRat ((1 + u) ^ d * (((lTerms.length - 1 : Nat) : Rat) * η))))
            (Dedekind.add
              (Dedekind.mul (selection.ofRat ((1 + u) ^ d - 1))
                (additiveLaws.listSum (rTerms.map abs)))
              (selection.ofRat ((1 + u) ^ d * (((rTerms.length - 1 : Nat) : Rat) * η)))) =
            Dedekind.add
              (Dedekind.mul (selection.ofRat ((1 + u) ^ d - 1))
                (Dedekind.add (additiveLaws.listSum (lTerms.map abs))
                  (additiveLaws.listSum (rTerms.map abs))))
              (selection.ofRat ((1 + u) ^ d *
                ((((lTerms.length - 1 : Nat) : Rat) + ((rTerms.length - 1 : Nat) : Rat)) * η))) := by
          have ratEq : (1 + u) ^ d * (((lTerms.length - 1 : Nat) : Rat) * η) +
              (1 + u) ^ d * (((rTerms.length - 1 : Nat) : Rat) * η) =
              (1 + u) ^ d *
                ((((lTerms.length - 1 : Nat) : Rat) + ((rTerms.length - 1 : Nat) : Rat)) * η) := by
            grind
          rw [← ratEq, ofRat_add, mul_add]
          real_grind
        rwa [rhsEq] at combined
      have idealAbs : le (abs (additiveLaws.listSum (lTerms ++ rTerms)))
          (additiveLaws.listSum ((lTerms ++ rTerms).map abs)) :=
        abs_listSum_le_listSum_abs (lTerms ++ rTerms)
      have actualAbs : le (abs (Dedekind.add lVal rVal))
          (Dedekind.add (abs (Dedekind.sub (Dedekind.add lVal rVal)
              (additiveLaws.listSum (lTerms ++ rTerms))))
            (abs (additiveLaws.listSum (lTerms ++ rTerms)))) := by
        have h := abs_add_le
          (Dedekind.sub (Dedekind.add lVal rVal) (additiveLaws.listSum (lTerms ++ rTerms)))
          (additiveLaws.listSum (lTerms ++ rTerms))
        rwa [sub_add_cancel] at h
      have uNonnegReal : le zero (selection.ofRat u) := by
        rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr uNonneg
      have onePlusUNonnegReal : le zero (selection.ofRat (1 + u)) := by
        rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr (by grind)
      have triStep : le (abs (Dedekind.sub outVal (additiveLaws.listSum (lTerms ++ rTerms))))
          (Dedekind.add (abs (Dedekind.sub outVal (Dedekind.add lVal rVal)))
            (abs (Dedekind.sub (Dedekind.add lVal rVal)
              (additiveLaws.listSum (lTerms ++ rTerms))))) := by
        have h := abs_add_le (Dedekind.sub outVal (Dedekind.add lVal rVal))
          (Dedekind.sub (Dedekind.add lVal rVal) (additiveLaws.listSum (lTerms ++ rTerms)))
        rwa [sub_add_sub] at h
      have stepBound := le_trans triStep (add_le_add step (le_refl _))
      have expandActual := le_trans stepBound (add_le_add
        (add_le_add (mul_le_mul_nonnegative_left actualAbs uNonnegReal) (le_refl _)) (le_refl _))
      have collectStep : Dedekind.add
          (Dedekind.add
            (Dedekind.mul (selection.ofRat u)
              (Dedekind.add
                (abs (Dedekind.sub (Dedekind.add lVal rVal)
                  (additiveLaws.listSum (lTerms ++ rTerms))))
                (abs (additiveLaws.listSum (lTerms ++ rTerms)))))
            (selection.ofRat η))
          (abs (Dedekind.sub (Dedekind.add lVal rVal)
            (additiveLaws.listSum (lTerms ++ rTerms)))) =
          Dedekind.add
            (Dedekind.add
              (Dedekind.mul (selection.ofRat u) (abs (additiveLaws.listSum (lTerms ++ rTerms))))
              (Dedekind.mul (selection.ofRat (1 + u))
                (abs (Dedekind.sub (Dedekind.add lVal rVal)
                  (additiveLaws.listSum (lTerms ++ rTerms))))))
            (selection.ofRat η) := by
        rw [ofRat_add, ofRat_one]
        real_grind
      rw [collectStep] at expandActual
      have plugged := le_trans expandActual
        (add_le_add (add_le_add (mul_le_mul_nonnegative_left idealAbs uNonnegReal)
          (mul_le_mul_nonnegative_left errSum onePlusUNonnegReal)) (le_refl _))
      have lenNatEq : (lTerms.length - 1) + (rTerms.length - 1) + 1 =
          (lTerms ++ rTerms).length - 1 := by
        rw [List.length_append]; omega
      have lenRatEq : (((lTerms.length - 1 : Nat) : Rat) + ((rTerms.length - 1 : Nat) : Rat)) + 1 =
          (((lTerms ++ rTerms).length - 1 : Nat) : Rat) := by
        exact_mod_cast lenNatEq
      have coeffA : u + (1 + u) * ((1 + u) ^ d - 1) = (1 + u) ^ (d + 1) - 1 := by
        rw [Rat.pow_succ]; grind
      have coeffEta : (1 + u) * ((1 + u) ^ d *
          ((((lTerms.length - 1 : Nat) : Rat) + ((rTerms.length - 1 : Nat) : Rat)) * η)) + η ≤
          (1 + u) ^ (d + 1) * ((((lTerms ++ rTerms).length - 1 : Nat) : Rat) * η) := by
        have powGeOne : 1 ≤ (1 + u) ^ (d + 1) := rat_add_nonneg_pow_ge_one uNonneg (d + 1)
        have etaBump : η ≤ (1 + u) ^ (d + 1) * η := by
          have h := Rat.mul_le_mul_of_nonneg_right powGeOne etaNonneg
          rwa [Rat.one_mul] at h
        have powStep : (1 + u) * (1 + u) ^ d = (1 + u) ^ (d + 1) := by
          rw [Rat.pow_succ]; grind
        rw [← lenRatEq]
        have lhsEq : (1 + u) * ((1 + u) ^ d *
            ((((lTerms.length - 1 : Nat) : Rat) + ((rTerms.length - 1 : Nat) : Rat)) * η)) + η =
            (1 + u) ^ (d + 1) *
              ((((lTerms.length - 1 : Nat) : Rat) + ((rTerms.length - 1 : Nat) : Rat)) * η) + η := by
          rw [← powStep]; grind
        have rhsEq : (1 + u) ^ (d + 1) *
            (((((lTerms.length - 1 : Nat) : Rat) + ((rTerms.length - 1 : Nat) : Rat)) + 1) * η) =
            (1 + u) ^ (d + 1) *
              ((((lTerms.length - 1 : Nat) : Rat) + ((rTerms.length - 1 : Nat) : Rat)) * η) +
              (1 + u) ^ (d + 1) * η := by
          grind
        rw [lhsEq, rhsEq]
        grind
      have finalCollapse : Dedekind.add
          (Dedekind.add
            (Dedekind.mul (selection.ofRat u) (additiveLaws.listSum ((lTerms ++ rTerms).map abs)))
            (Dedekind.mul (selection.ofRat (1 + u))
              (Dedekind.add
                (Dedekind.mul (selection.ofRat ((1 + u) ^ d - 1))
                  (additiveLaws.listSum ((lTerms ++ rTerms).map abs)))
                (selection.ofRat ((1 + u) ^ d *
                  ((((lTerms.length - 1 : Nat) : Rat) + ((rTerms.length - 1 : Nat) : Rat)) * η))))))
          (selection.ofRat η) =
          Dedekind.add
            (Dedekind.mul (selection.ofRat ((1 + u) ^ (d + 1) - 1))
              (additiveLaws.listSum ((lTerms ++ rTerms).map abs)))
            (selection.ofRat ((1 + u) * ((1 + u) ^ d *
              ((((lTerms.length - 1 : Nat) : Rat) + ((rTerms.length - 1 : Nat) : Rat)) * η)) + η)) := by
        rw [← coeffA]
        simp only [ofRat_add, ofRat_mul]
        real_grind
      rw [finalCollapse] at plugged
      exact le_trans plugged (add_le_add (le_refl _) ((ofRat_le_iff _ _).mpr coeffEta))

/-- Higham `γ_d` corollary for `SignedSumTree` when `d * u < 1`. -/
@[trust_claim] theorem SignedSumTree.higham_bound {u η : Rat} {d : Nat}
    {terms : List DomainReal} {actual : DomainReal}
    (uNonneg : 0 ≤ u) (etaNonneg : 0 ≤ η) (small : (d : Rat) * u < 1)
    (tree : SignedSumTree u η d terms actual) :
    le (abs (Dedekind.sub actual (additiveLaws.listSum terms)))
      (Dedekind.add
        (Dedekind.mul (selection.ofRat (highamGamma d u))
          (additiveLaws.listSum (terms.map abs)))
        (selection.ofRat ((1 + highamGamma d u) * (((terms.length - 1 : Nat) : Rat) * η)))) := by
  have powLe := pow_add_le_one_add_highamGamma uNonneg small
  have base := tree.forward_error_pow uNonneg etaNonneg
  have coeffLe : le (selection.ofRat ((1 + u) ^ d - 1)) (selection.ofRat (highamGamma d u)) :=
    (ofRat_le_iff _ _).mpr (by grind)
  have etaLe : le (selection.ofRat ((1 + u) ^ d * (((terms.length - 1 : Nat) : Rat) * η)))
      (selection.ofRat ((1 + highamGamma d u) * (((terms.length - 1 : Nat) : Rat) * η))) :=
    (ofRat_le_iff _ _).mpr (Rat.mul_le_mul_of_nonneg_right powLe
      (Rat.mul_nonneg Rat.natCast_nonneg etaNonneg))
  exact le_trans base (add_le_add
    (mul_le_mul_nonnegative_right coeffLe (listSum_abs_nonneg terms)) etaLe)

/-- Uniform `L1` norm bound for any list whose elements satisfy `|t_i| ≤ M`. -/
@[trust_claim] theorem listSum_abs_le_uniform {α : Type} (entries : List α)
    (f : α → DomainReal) {bound : Rat} (_boundNonneg : 0 ≤ bound)
    (each : ∀ a ∈ entries, le (abs (f a)) (selection.ofRat bound)) :
    le (additiveLaws.listSum ((entries.map f).map abs))
      (selection.ofRat ((entries.length : Rat) * bound)) := by
  induction entries with
  | nil =>
      simp only [List.map_nil, additiveLaws.listSum_nil, List.length_nil,
        show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, ofRat_zero]
      exact le_refl zero
  | cons head tail ih =>
      simp only [List.map_cons, additiveLaws.listSum_cons, List.length_cons]
      have headBound := each head (List.Mem.head tail)
      have tailBound := ih fun a mem => each a (List.Mem.tail head mem)
      have sumStep := add_le_add headBound tailBound
      have ratEq : bound + (tail.length : Rat) * bound = ((tail.length + 1 : Nat) : Rat) * bound := by
        rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
        grind
      rw [← ofRat_add, ratEq] at sumStep
      exact sumStep

/-- Uniform additive perturbation bound across `listSum` of mapped lists. -/
@[trust_claim] theorem listSum_realClose_uniform {α : Type} (entries : List α)
    (actual ideal : α → DomainReal) {radius : Rat} (_nonneg : 0 ≤ radius)
    (each : ∀ a ∈ entries, RealClose radius (actual a) (ideal a)) :
    RealClose ((entries.length : Rat) * radius)
      (additiveLaws.listSum (entries.map actual))
      (additiveLaws.listSum (entries.map ideal)) := by
  induction entries with
  | nil =>
      simp only [List.map_nil, additiveLaws.listSum_nil, List.length_nil,
        show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul]
      exact RealClose.refl zero
  | cons head tail ih =>
      simp only [List.map_cons, additiveLaws.listSum_cons, List.length_cons]
      have headClose := each head (List.Mem.head tail)
      have tailClose := ih fun a mem => each a (List.Mem.tail head mem)
      have sumClose := headClose.add tailClose
      have ratEq : radius + (tail.length : Rat) * radius =
          ((tail.length + 1 : Nat) : Rat) * radius := by
        rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
        grind
      rwa [ratEq] at sumClose

/-- Closed-form Higham forward error radius for a depth-`d` tree `reduce .sum` over `K` entries. -/
def reduceSumError (u η : Rat) (depth size : Nat) (inputErr idealBound : Rat) : Rat :=
  highamGamma depth u * ((size : Rat) * (inputErr + idealBound)) +
    (1 + highamGamma depth u) * (((size - 1 : Nat) : Rat) * η) +
    (size : Rat) * inputErr

/-- `O(1)`-proof-size Higham forward error bound for tree-structured tensor `reduce .sum`
of depth `d` (such as `shapeDepth shape = ⌈log2 K⌉`) over any tensor shape `shape`. -/
@[trust_claim] theorem tensorReduceSum_higham_bound {shape : Shape} {u η inputErr idealBound : Rat}
    {depth : Nat} {actual ideal : Shape.Index shape → DomainReal} {sumOut : DomainReal}
    (uNonneg : 0 ≤ u) (etaNonneg : 0 ≤ η) (small : (depth : Rat) * u < 1)
    (inputClose : TensorInfClose shape inputErr actual ideal)
    (idealNorm : TensorInfBound shape idealBound ideal)
    (tree : SignedSumTree u η depth ((Shape.enumerate shape).map actual) sumOut) :
    RealClose (reduceSumError u η depth (shapeSize shape) inputErr idealBound)
      sumOut (Shape.fold Dedekind.add zero ideal) := by
  have actNorm := inputClose.actual_infBound idealNorm
  have lenEq : ((Shape.enumerate shape).map actual).length = shapeSize shape := by
    rw [List.length_map, ← shapeSize_eq_length_enumerate]
  have gNonneg : 0 ≤ highamGamma depth u := by
    unfold highamGamma
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg uNonneg)
      (Rat.le_of_lt (Rat.inv_pos.mpr (by grind)))
  have treeBound := tree.higham_bound uNonneg etaNonneg small
  rw [lenEq] at treeBound
  have l1Bound := listSum_abs_le_uniform (Shape.enumerate shape) actual actNorm.1
    fun index _ => actNorm.2 index
  rw [← shapeSize_eq_length_enumerate] at l1Bound
  have treeClose : RealClose
      (highamGamma depth u * ((shapeSize shape : Rat) * (inputErr + idealBound)) +
        (1 + highamGamma depth u) * (((shapeSize shape - 1 : Nat) : Rat) * η))
      sumOut (additiveLaws.listSum ((Shape.enumerate shape).map actual)) := by
    refine ⟨Rat.add_nonneg
        (Rat.mul_nonneg gNonneg (Rat.mul_nonneg Rat.natCast_nonneg actNorm.1))
        (Rat.mul_nonneg (by grind) (Rat.mul_nonneg Rat.natCast_nonneg etaNonneg)),
      ?_⟩
    rw [ofRat_add, ofRat_mul]
    exact le_trans treeBound
      (add_le_add (mul_le_mul_nonnegative_left l1Bound
        (by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr gNonneg)) (le_refl _))
  have idealDiff := listSum_realClose_uniform (Shape.enumerate shape) actual ideal inputClose.1
    fun index _ => inputClose.2 index
  rw [← shapeSize_eq_length_enumerate] at idealDiff
  have total := treeClose.trans idealDiff
  rw [Shape.fold_eq_listSum additiveLaws ideal]
  exact total

/-! ### Nonnegative depth-`d` log-ratio and ratio reduction trees -/

/-- Binary reduction tree of depth `d` summing nonnegative reals with per-add log-ratio
rounding slack `rAdd`. -/
inductive NonnegLogSumTree (rAdd : Rat) : Nat → List DomainReal → DomainReal → Prop where
  | leaf {x : DomainReal} (nonneg : le zero x) : NonnegLogSumTree rAdd 0 [x] x
  | add {d1 d2 : Nat} {leftTerms rightTerms : List DomainReal}
      {leftVal rightVal outVal : DomainReal} :
    NonnegLogSumTree rAdd d1 leftTerms leftVal →
    NonnegLogSumTree rAdd d2 rightTerms rightVal →
    LogClose rAdd outVal (Dedekind.add leftVal rightVal) →
    NonnegLogSumTree rAdd (max d1 d2 + 1) (leftTerms ++ rightTerms) outVal

/-- Scale-invariant depth-`d` log-ratio theorem for nonnegative tree reductions:
leaf log-error `leafEps` increases only by `d * rAdd`. -/
@[trust_claim] theorem NonnegLogSumTree.refines {rAdd leafEps : Rat} {d : Nat}
    {actualTerms idealTerms : List DomainReal} {actualOut : DomainReal}
    (rAddNonneg : 0 ≤ rAdd) (_leafNonneg : 0 ≤ leafEps)
    (tree : NonnegLogSumTree rAdd d actualTerms actualOut)
    (sameLen : actualTerms.length = idealTerms.length)
    (leaves : ∀ i (hi : i < actualTerms.length),
      LogClose leafEps (actualTerms[i]'hi) (idealTerms[i]'(sameLen ▸ hi))) :
    LogClose ((d : Rat) * rAdd + leafEps) actualOut (additiveLaws.listSum idealTerms) := by
  induction tree generalizing idealTerms with
  | leaf nonneg =>
      cases idealTerms with
      | nil => simp at sameLen
      | cons y ys =>
          cases ys with
          | cons _ _ => simp at sameLen
          | nil =>
              have h0 := leaves 0 Nat.zero_lt_one
              simp only [List.getElem_cons_zero] at h0
              simpa only [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.zero_add,
                additiveLaws.listSum_cons, additiveLaws.listSum_nil, add_zero] using h0
  | @add d1 d2 lTerms rTerms lVal rVal outVal lTree rTree roundStep lIH rIH =>
      let idealLeft := idealTerms.take lTerms.length
      let idealRight := idealTerms.drop lTerms.length
      have splitIdeal : idealTerms = idealLeft ++ idealRight := (List.take_append_drop _ _).symm
      have lLenEq : lTerms.length = idealLeft.length := by
        simp only [idealLeft, List.length_take]
        rw [List.length_append] at sameLen
        omega
      have rLenEq : rTerms.length = idealRight.length := by
        simp only [idealRight, List.length_drop]
        rw [List.length_append] at sameLen
        omega
      have lLeaves : ∀ i (hi : i < lTerms.length),
          LogClose leafEps (lTerms[i]'hi) (idealLeft[i]'(lLenEq ▸ hi)) := by
        intro i hi
        have hiFull : i < (lTerms ++ rTerms).length := by rw [List.length_append]; omega
        have h := leaves i hiFull
        rw [List.getElem_append_left hi] at h
        simpa only [idealLeft, List.getElem_take] using h
      have rLeaves : ∀ i (hi : i < rTerms.length),
          LogClose leafEps (rTerms[i]'hi) (idealRight[i]'(rLenEq ▸ hi)) := by
        intro i hi
        have hiFull : lTerms.length + i < (lTerms ++ rTerms).length := by
          rw [List.length_append]; omega
        have h := leaves (lTerms.length + i) hiFull
        have geLen : lTerms.length ≤ lTerms.length + i := Nat.le_add_right _ _
        rw [List.getElem_append_right geLen] at h
        have idxEq : lTerms.length + i - lTerms.length = i := Nat.add_sub_cancel_left _ _
        simpa only [idealRight, List.getElem_drop, idxEq] using h
      have lClose := lIH lLenEq lLeaves
      have rClose := rIH rLenEq rLeaves
      let dm := max d1 d2
      have lWide := lClose.mono (larger := (dm : Rat) * rAdd + leafEps) (by
        have h : (d1 : Rat) ≤ (dm : Rat) := by exact_mod_cast Nat.le_max_left d1 d2
        have s := Rat.mul_le_mul_of_nonneg_right h rAddNonneg
        grind)
      have rWide := rClose.mono (larger := (dm : Rat) * rAdd + leafEps) (by
        have h : (d2 : Rat) ≤ (dm : Rat) := by exact_mod_cast Nat.le_max_right d1 d2
        have s := Rat.mul_le_mul_of_nonneg_right h rAddNonneg
        grind)
      have sumClose := lWide.add rWide
      have maxSelf : max ((dm : Rat) * rAdd + leafEps) ((dm : Rat) * rAdd + leafEps) =
          (dm : Rat) * rAdd + leafEps := by
        show (if (dm : Rat) * rAdd + leafEps ≤ (dm : Rat) * rAdd + leafEps then _ else _) = _
        split <;> rfl
      rw [maxSelf] at sumClose
      have composed := roundStep.trans sumClose
      have radiusEq : rAdd + ((dm : Rat) * rAdd + leafEps) =
          (((dm + 1 : Nat) : Rat) * rAdd + leafEps) := by
        rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
        grind
      rw [radiusEq] at composed
      rw [splitIdeal, additiveLaws.listSum_append]
      exact composed

/-- `O(1)`-proof-size tensor reduction wrapper for `NonnegLogSumTree` over any shape `shape`. -/
@[trust_claim] theorem tensorReduceSum_log_bound {shape : Shape} {rAdd leafEps : Rat}
    {depth : Nat} {actual ideal : Shape.Index shape → DomainReal} {sumOut : DomainReal}
    (rAddNonneg : 0 ≤ rAdd)
    (inputClose : TensorLogClose shape leafEps actual ideal)
    (tree : NonnegLogSumTree rAdd depth ((Shape.enumerate shape).map actual) sumOut) :
    LogClose ((depth : Rat) * rAdd + leafEps) sumOut (Shape.fold Dedekind.add zero ideal) := by
  have sameLen : ((Shape.enumerate shape).map actual).length =
      ((Shape.enumerate shape).map ideal).length := by
    simp only [List.length_map]
  have res := tree.refines rAddNonneg inputClose.1 sameLen (fun i hi => by
    simp only [List.getElem_map]
    exact inputClose.2 _)
  rwa [← Shape.fold_eq_listSum additiveLaws ideal] at res

/-! ### Batched tensor contraction (`dotGeneral`) and 2D `matmul` Higham bounds -/

/-- Exact batched tensor contraction over batch shape `B`, left free shape `L`, right free
shape `R`, and contracting shape `C`:
`out[b, i, j] = ∑_{k ∈ C} A[b, i, k] * B[b, k, j]`. -/
noncomputable def dotGeneralIdeal {B L R C : Shape}
    (left : Shape.Index B → Shape.Index L → Shape.Index C → DomainReal)
    (right : Shape.Index B → Shape.Index C → Shape.Index R → DomainReal)
    (b : Shape.Index B) (i : Shape.Index L) (j : Shape.Index R) : DomainReal :=
  Shape.fold Dedekind.add zero fun k => Dedekind.mul (left b i k) (right b k j)

/-- Floating-point execution witness for batched `dotGeneral` under `OpULPSpec` with
reduction tree depth `depth` (typically `shapeDepth C = ⌈log2 (shapeSize C)⌉`). -/
def DotGeneralExecution (ops : OpULPSpec) (depth : Nat) {B L R C : Shape}
    (actualLeft : Shape.Index B → Shape.Index L → Shape.Index C → DomainReal)
    (actualRight : Shape.Index B → Shape.Index C → Shape.Index R → DomainReal)
    (actualOut : Shape.Index B → Shape.Index L → Shape.Index R → DomainReal) : Prop :=
  ∀ (b : Shape.Index B) (i : Shape.Index L) (j : Shape.Index R),
    ∃ products : Shape.Index C → Rat,
      (∀ k : Shape.Index C,
        OpBinaryRoundLaw ops .mul (Dedekind.mul (actualLeft b i k) (actualRight b k j))
          (products k)) ∧
      SignedSumTree ((ops.binary .add).relError ops.format)
        ((ops.binary .add).absError ops.format) depth
        ((Shape.enumerate C).map fun k => selection.ofRat (products k))
        (actualOut b i j)

/-- Closed-form Higham forward error bound for `dotGeneral` with contracting size `K` and
tree reduction depth `d`: combines input errors `epsA`, `epsB`, `L∞` bounds `mA`, `mB`,
product rounding (`ops.binary .mul`), and depth-`d` tree addition rounding (`γ_d` and `η_add`). -/
def dotGeneralError (ops : OpULPSpec) (depth contractingSize : Nat)
    (mA mB epsA epsB : Rat) : Rat :=
  let uMul := (ops.binary .mul).relError ops.format
  let etaMul := (ops.binary .mul).absError ops.format
  let uAdd := (ops.binary .add).relError ops.format
  let etaAdd := (ops.binary .add).absError ops.format
  let prodBound := (epsA + mA) * (epsB + mB)
  let mulErr := uMul * prodBound + etaMul + (epsA * (epsB + mB) + mA * epsB)
  let roundedProdBound := (1 + uMul) * prodBound + etaMul
  highamGamma depth uAdd * ((contractingSize : Rat) * roundedProdBound) +
    (1 + highamGamma depth uAdd) * (((contractingSize - 1 : Nat) : Rat) * etaAdd) +
    (contractingSize : Rat) * mulErr

/-- `O(1)`-proof-size Higham forward error theorem for batched `dotGeneral` contractions,
uniform across all batch and output coordinates `(b, i, j)` and independent of matrix sizes. -/
@[trust_claim] theorem dotGeneral_higham_bound {ops : OpULPSpec} {depth : Nat} {B L R C : Shape}
    {mA mB epsA epsB : Rat}
    {actualLeft idealLeft : Shape.Index B → Shape.Index L → Shape.Index C → DomainReal}
    {actualRight idealRight : Shape.Index B → Shape.Index C → Shape.Index R → DomainReal}
    {actualOut : Shape.Index B → Shape.Index L → Shape.Index R → DomainReal}
    (_mANonneg : 0 ≤ mA) (_mBNonneg : 0 ≤ mB) (_epsANonneg : 0 ≤ epsA) (_epsBNonneg : 0 ≤ epsB)
    (boundLeft : ∀ b i, TensorInfBound C mA (idealLeft b i))
    (boundRight : ∀ b j, TensorInfBound C mB (fun k => idealRight b k j))
    (closeLeft : ∀ b i, TensorInfClose C epsA (actualLeft b i) (idealLeft b i))
    (closeRight : ∀ b j, TensorInfClose C epsB (fun k => actualRight b k j)
      (fun k => idealRight b k j))
    (smallDepth : (depth : Rat) * (ops.binary .add).relError ops.format < 1)
    (noProdOverflow : (epsA + mA) * (epsB + mB) < ops.format.overflowThreshold)
    (exec : DotGeneralExecution ops depth actualLeft actualRight actualOut) :
    ∀ (b : Shape.Index B) (i : Shape.Index L) (j : Shape.Index R),
      RealClose (dotGeneralError ops depth (shapeSize C) mA mB epsA epsB)
        (actualOut b i j) (dotGeneralIdeal idealLeft idealRight b i j) := by
  intro b i j
  obtain ⟨products, mulLaws, sumTree⟩ := exec b i j
  have uMulNonneg := (ops.binary .mul).relError_nonneg ops.format
  have etaMulNonneg := (ops.binary .mul).absError_nonneg ops.format
  have uAddNonneg := (ops.binary .add).relError_nonneg ops.format
  have etaAddNonneg := (ops.binary .add).absError_nonneg ops.format
  have actBoundA := (closeLeft b i).actual_infBound (boundLeft b i)
  have actBoundB := (closeRight b j).actual_infBound (boundRight b j)
  have prodClose := TensorInfClose.mul_op (closeLeft b i) (closeRight b j)
    (boundLeft b i) (boundRight b j) noProdOverflow mulLaws
  have prodBoundNonneg : 0 ≤ (epsA + mA) * (epsB + mB) := Rat.mul_nonneg actBoundA.1 actBoundB.1
  have roundedProdBoundNonneg : 0 ≤ (1 + (ops.binary .mul).relError ops.format) *
      ((epsA + mA) * (epsB + mB)) + (ops.binary .mul).absError ops.format :=
    Rat.add_nonneg (Rat.mul_nonneg (by grind) prodBoundNonneg) etaMulNonneg
  have eachRoundedBound : ∀ k ∈ Shape.enumerate C,
      le (abs (selection.ofRat (products k)))
        (selection.ofRat ((1 + (ops.binary .mul).relError ops.format) *
          ((epsA + mA) * (epsB + mB)) + (ops.binary .mul).absError ops.format)) := by
    intro k _
    have rawBound : le (abs (Dedekind.mul (actualLeft b i k) (actualRight b k j)))
        (selection.ofRat ((epsA + mA) * (epsB + mB))) := by
      rw [ofRat_mul]
      exact abs_mul_le_of_le (actBoundA.2 k) (actBoundB.2 k)
    have relAbs := (mulLaws k).relAbs_bound
      (lt_of_le_of_lt rawBound ((ofRat_lt_iff _ _).mpr noProdOverflow))
    have tri := abs_add_le
      (Dedekind.sub (selection.ofRat (products k))
        (Dedekind.mul (actualLeft b i k) (actualRight b k j)))
      (Dedekind.mul (actualLeft b i k) (actualRight b k j))
    rw [sub_add_cancel] at tri
    have combined := le_trans tri (add_le_add relAbs (le_refl _))
    have collect : Dedekind.add
        (Dedekind.add
          (Dedekind.mul (selection.ofRat ((ops.binary .mul).relError ops.format))
            (abs (Dedekind.mul (actualLeft b i k) (actualRight b k j))))
          (selection.ofRat ((ops.binary .mul).absError ops.format)))
        (abs (Dedekind.mul (actualLeft b i k) (actualRight b k j))) =
        Dedekind.add
          (Dedekind.mul (selection.ofRat (1 + (ops.binary .mul).relError ops.format))
            (abs (Dedekind.mul (actualLeft b i k) (actualRight b k j))))
          (selection.ofRat ((ops.binary .mul).absError ops.format)) := by
      rw [ofRat_add, ofRat_one]
      real_grind
    rw [collect] at combined
    rw [ofRat_add, ofRat_mul]
    exact le_trans combined (add_le_add
      (mul_le_mul_nonnegative_left rawBound
        (by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr (by grind)))
      (le_refl _))
  have gNonneg : 0 ≤ highamGamma depth ((ops.binary .add).relError ops.format) := by
    unfold highamGamma
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg uAddNonneg)
      (Rat.le_of_lt (Rat.inv_pos.mpr (by grind)))
  have lenEq : ((Shape.enumerate C).map fun k => selection.ofRat (products k)).length =
      shapeSize C := by
    rw [List.length_map, ← shapeSize_eq_length_enumerate]
  have treeBound := sumTree.higham_bound uAddNonneg etaAddNonneg smallDepth
  rw [lenEq] at treeBound
  have l1Bound := listSum_abs_le_uniform (Shape.enumerate C)
    (fun k => selection.ofRat (products k)) roundedProdBoundNonneg eachRoundedBound
  rw [← shapeSize_eq_length_enumerate] at l1Bound
  have treeClose : RealClose
      (highamGamma depth ((ops.binary .add).relError ops.format) *
        ((shapeSize C : Rat) *
          ((1 + (ops.binary .mul).relError ops.format) * ((epsA + mA) * (epsB + mB)) +
            (ops.binary .mul).absError ops.format)) +
        (1 + highamGamma depth ((ops.binary .add).relError ops.format)) *
          (((shapeSize C - 1 : Nat) : Rat) * (ops.binary .add).absError ops.format))
      (actualOut b i j)
      (additiveLaws.listSum ((Shape.enumerate C).map fun k => selection.ofRat (products k))) := by
    refine ⟨Rat.add_nonneg
        (Rat.mul_nonneg gNonneg (Rat.mul_nonneg Rat.natCast_nonneg roundedProdBoundNonneg))
        (Rat.mul_nonneg (by grind) (Rat.mul_nonneg Rat.natCast_nonneg etaAddNonneg)),
      ?_⟩
    rw [ofRat_add, ofRat_mul]
    exact le_trans treeBound
      (add_le_add (mul_le_mul_nonnegative_left l1Bound
        (by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr gNonneg)) (le_refl _))
  have idealDiff := listSum_realClose_uniform (Shape.enumerate C)
    (fun k => selection.ofRat (products k))
    (fun k => Dedekind.mul (idealLeft b i k) (idealRight b k j))
    prodClose.1 (fun k _ => prodClose.2 k)
  rw [← shapeSize_eq_length_enumerate] at idealDiff
  have total := treeClose.trans idealDiff
  unfold dotGeneralIdeal dotGeneralError
  rw [Shape.fold_eq_listSum additiveLaws]
  exact total

/-- Exact 2D matrix multiplication `(m × k) · (k × n) → (m × n)` over `Shape.Index`. -/
noncomputable def matmulIdeal {m k n : Nat}
    (left : Shape.Index [m, k] → DomainReal)
    (right : Shape.Index [k, n] → DomainReal)
    (index : Shape.Index [m, n]) : DomainReal :=
  dotGeneralIdeal (B := []) (L := [m]) (R := [n]) (C := [k])
    (fun _ i c => left (i.1, (c.1, ())))
    (fun _ c j => right (c.1, (j.1, ())))
    () (index.1, ()) (index.2.1, ())

/-- `O(1)`-proof-size 2D matrix multiplication Higham forward error theorem returning a
uniform `TensorInfClose [m, n]` bound (at any dimensions, e.g., `[1024, 4096]`). -/
@[trust_claim] theorem matmul_higham_bound {ops : OpULPSpec} {depth m k n : Nat}
    {mA mB epsA epsB : Rat}
    {actualLeft idealLeft : Shape.Index [m, k] → DomainReal}
    {actualRight idealRight : Shape.Index [k, n] → DomainReal}
    {actualOut : Shape.Index [m, n] → DomainReal}
    (boundLeft : TensorInfBound [m, k] mA idealLeft)
    (boundRight : TensorInfBound [k, n] mB idealRight)
    (closeLeft : TensorInfClose [m, k] epsA actualLeft idealLeft)
    (closeRight : TensorInfClose [k, n] epsB actualRight idealRight)
    (smallDepth : (depth : Rat) * (ops.binary .add).relError ops.format < 1)
    (noProdOverflow : (epsA + mA) * (epsB + mB) < ops.format.overflowThreshold)
    (exec : DotGeneralExecution ops depth (B := []) (L := [m]) (R := [n]) (C := [k])
      (fun _ i c => actualLeft (i.1, (c.1, ())))
      (fun _ c j => actualRight (c.1, (j.1, ())))
      (fun _ i j => actualOut (i.1, (j.1, ())))) :
    TensorInfClose [m, n] (dotGeneralError ops depth k mA mB epsA epsB)
      actualOut (matmulIdeal idealLeft idealRight) := by
  have core := dotGeneral_higham_bound (ops := ops) (depth := depth)
    (B := []) (L := [m]) (R := [n]) (C := [k])
    boundLeft.1 boundRight.1 closeLeft.1 closeRight.1
    (fun _ i => ⟨boundLeft.1, fun c => boundLeft.2 (i.1, (c.1, ()))⟩)
    (fun _ j => ⟨boundRight.1, fun c => boundRight.2 (c.1, (j.1, ()))⟩)
    (fun _ i => ⟨closeLeft.1, fun c => closeLeft.2 (i.1, (c.1, ()))⟩)
    (fun _ j => ⟨closeRight.1, fun c => closeRight.2 (c.1, (j.1, ()))⟩)
    smallDepth noProdOverflow exec
  have sizeEq : shapeSize [k] = k := Nat.mul_one k
  rw [sizeEq] at core
  have nonnegErr : 0 ≤ dotGeneralError ops depth k mA mB epsA epsB := by
    unfold dotGeneralError
    have uMulN := (ops.binary .mul).relError_nonneg ops.format
    have etaMulN := (ops.binary .mul).absError_nonneg ops.format
    have uAddN := (ops.binary .add).relError_nonneg ops.format
    have etaAddN := (ops.binary .add).absError_nonneg ops.format
    have gN : 0 ≤ highamGamma depth ((ops.binary .add).relError ops.format) := by
      unfold highamGamma
      rw [Rat.div_def]
      exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg uAddN)
        (Rat.le_of_lt (Rat.inv_pos.mpr (by grind)))
    have pB : 0 ≤ (epsA + mA) * (epsB + mB) :=
      Rat.mul_nonneg (Rat.add_nonneg closeLeft.1 boundLeft.1)
        (Rat.add_nonneg closeRight.1 boundRight.1)
    have mulE : 0 ≤ (ops.binary .mul).relError ops.format * ((epsA + mA) * (epsB + mB)) +
        (ops.binary .mul).absError ops.format + (epsA * (epsB + mB) + mA * epsB) :=
      Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg uMulN pB) etaMulN)
        (Rat.add_nonneg (Rat.mul_nonneg closeLeft.1 (Rat.add_nonneg closeRight.1 boundRight.1))
          (Rat.mul_nonneg boundLeft.1 closeRight.1))
    have rPB : 0 ≤ (1 + (ops.binary .mul).relError ops.format) * ((epsA + mA) * (epsB + mB)) +
        (ops.binary .mul).absError ops.format :=
      Rat.add_nonneg (Rat.mul_nonneg (by grind) pB) etaMulN
    exact Rat.add_nonneg
      (Rat.add_nonneg (Rat.mul_nonneg gN (Rat.mul_nonneg Rat.natCast_nonneg rPB))
        (Rat.mul_nonneg (by grind) (Rat.mul_nonneg Rat.natCast_nonneg etaAddN)))
      (Rat.mul_nonneg Rat.natCast_nonneg mulE)
  refine ⟨nonnegErr, fun index => ?_⟩
  rcases index with ⟨row, col, ⟨⟩⟩
  exact core () (row, ()) (col, ())

/-- Lift a decoded 2D matrix multiplication Higham bound directly to `ValueRel` with
`ErrorBudget.uniformTensor [m, n]` in `O(1)` proof size. -/
@[trust_claim] theorem matmul_valueRel (profile : Identity.ProfileKey)
    {ops : OpULPSpec} {depth m k n : Nat} {mA mB epsA epsB : Rat}
    {actualLeft idealLeft : Shape.Index [m, k] → DomainReal}
    {actualRight idealRight : Shape.Index [k, n] → DomainReal}
    {actualOutWords : ProfileValue profile (.tensor [m, n] (.real .all))}
    {decodedOut : Shape.Index [m, n] → Rat}
    (represented : ∀ index, (actualOutWords index).meaning = .finite (decodedOut index))
    (boundLeft : TensorInfBound [m, k] mA idealLeft)
    (boundRight : TensorInfBound [k, n] mB idealRight)
    (closeLeft : TensorInfClose [m, k] epsA actualLeft idealLeft)
    (closeRight : TensorInfClose [k, n] epsB actualRight idealRight)
    (smallDepth : (depth : Rat) * (ops.binary .add).relError ops.format < 1)
    (noProdOverflow : (epsA + mA) * (epsB + mB) < ops.format.overflowThreshold)
    (exec : DotGeneralExecution ops depth (B := []) (L := [m]) (R := [n]) (C := [k])
      (fun _ i c => actualLeft (i.1, (c.1, ())))
      (fun _ c j => actualRight (c.1, (j.1, ())))
      (fun _ i j => selection.ofRat (decodedOut (i.1, (j.1, ()))))) :
    ValueRel profile (ty := .tensor [m, n] (.real .all))
      (.bounded (.uniformTensor [m, n] (.real .all (dotGeneralError ops depth k mA mB epsA epsB))))
      actualOutWords (fun index => ⟨matmulIdeal idealLeft idealRight index, trivial⟩) :=
  (matmul_higham_bound boundLeft boundRight closeLeft closeRight smallDepth noProdOverflow
    exec).toValueRel_all profile represented

end RePPL.Execution.Error.TensorBounds
