module

public import Probability.Analysis.Logarithm.Coordinate

/-!
# Finite and online sums in log coordinates

A finite sum of coordinates is `additiveLaws.listSum`, and `decode` carries it
to the sum of the decoded values. Shifting every term by a scale shifts the
sum, sums are monotone in the coordinate order, and they are nonexpansive in
the log metric on finite coordinates.

Summing at a scale `m` leaves the shifted total `S = ∑ exp (ℓᵢ - m)`, and the
sum is `exp m * S`. At the maximum the shifted total is at least one, and at
any finite entry taken as a pivot it is one plus the shifted total of the
others, which gives the anchored evidence `m + log (1 + S_other)` with no
maximality premise.

The online state `(m, s)` with `s ≥ 1` stands for `exp m * s`. `merge` combines
two states at the larger scale, and `push` merges in one coordinate. The merge
is commutative and associative on the states themselves, not only on their
masses, so folding `push` over a concatenation is the merge of the two folds.
The fold's evidence `m + log s` is the sum, and its scale is the maximum.

The normalized coordinate `(ℓ - m) - log s` keeps the scale and the shifted
total apart. It decodes to the term over the represented mass, the decoded
normalized terms of a fold sum to one, and it does not depend on which scale
represents the mass.
-/

set_option autoImplicit false

namespace Probability.Analysis.Logarithm

open Probability.Real (NNReal ENNReal)
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open Probability.Measure Probability.Measure.Real

noncomputable section

namespace Coordinate

/-- Finite sum, `additiveLaws.listSum`; the empty sum is exact zero. -/
@[expose] public def sum (values : List Coordinate) : Coordinate := additiveLaws.listSum values

/-- Finite product, `multiplicativeLaws.listProduct`; the empty product is one. -/
@[expose] public def product (values : List Coordinate) : Coordinate :=
  multiplicativeLaws.listProduct values

/-- The largest finite coordinate, or zero when every entry is zero. -/
@[expose] public def maximum (values : List Coordinate) : Coordinate :=
  values.foldr (fun value best => match value, best with
    | .inl _, best => best
    | .inr value, .inl _ => .inr value
    | .inr value, .inr best => .inr (Probability.Measure.Real.maximum value best)) zero

/-- Two coordinates within `bound` of each other in log, with the same zero support. -/
@[expose] public def Near (bound : Carrier) : Coordinate → Coordinate → Prop
  | .inl _, .inl _ => True
  | .inr left, .inr right =>
      Dedekind.le (Probability.Analysis.Real.abs (Dedekind.sub left right)) bound
  | _, _ => False

end Coordinate

private theorem toReal_decode_finite (value : Carrier) :
    (decode (.inr value)).toReal = Probability.Analysis.exp value := by
  rw [toReal_decode]
  rfl

private theorem decode_injective {left right : Coordinate} (equal : decode left = decode right) :
    left = right := by
  rw [← encode_decode left, equal, encode_decode]

/-- A coordinate decoding to a positive real is the finite logarithm of it. -/
private theorem eq_finite_of_decode {coordinate : Coordinate} {value : Carrier}
    (decoded : (decode coordinate).toReal = value) (positive : lt zero value) :
    coordinate = .inr (logIntegral value) := by
  rcases coordinate with _ | coordinate
  · have vanishing : zero = value := decoded
    rw [← vanishing] at positive
    exact (lt_irrefl zero positive).elim
  · rw [toReal_decode_finite] at decoded
    rw [← decoded, Probability.Analysis.log_exp]

private theorem toReal_exp_toNonnegative (value : Carrier) :
    (Positive.exp value).toNonnegative.toReal = Probability.Analysis.exp value := by
  rw [Positive.toNonnegative_toReal, Positive.exp_val]

private theorem exp_mul_exp_neg (value : Carrier) :
    NNReal.mul (Positive.exp value).toNonnegative (Positive.exp (neg value)).toNonnegative =
      NNReal.one := by
  apply NNReal.ext
  rw [NNReal.toReal_mul, toReal_exp_toNonnegative, toReal_exp_toNonnegative,
    ← Probability.Analysis.exp_add, add_neg, Probability.Analysis.exp_zero]
  rfl

private theorem sub_sub_eq (value first second : Carrier) :
    sub (sub value first) second = sub value (add first second) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, Dedekind.add_assoc, ← neg_add, ← sub_eq_add_neg]

/-- The maximum's fold step. -/
private def join : Coordinate → Coordinate → Coordinate
  | .inl _, best => best
  | .inr value, .inl _ => .inr value
  | .inr value, .inr best => .inr (Probability.Measure.Real.maximum value best)

private theorem maximum_cons (value : Coordinate) (values : List Coordinate) :
    Coordinate.maximum (value :: values) = join value (Coordinate.maximum values) := by
  unfold Coordinate.maximum
  rw [List.foldr_cons]
  generalize List.foldr _ _ values = best
  rcases value with _ | value <;> rcases best with _ | best <;> rfl

private theorem sum_cons (value : Coordinate) (values : List Coordinate) :
    Coordinate.sum (value :: values) = Coordinate.add value (Coordinate.sum values) :=
  rfl

/-- `decode` carries the coordinate sum to the nonnegative sum. -/
public theorem decode_sum (values : List Coordinate) :
    decode (Coordinate.sum values) = NNReal.additiveLaws.listSum (values.map decode) :=
  Probability.Algebra.AdditiveCommutativeMonoidLaws.listSum_hom Coordinate.additiveLaws
    NNReal.additiveLaws decode decode_zero decode_add values

public theorem decode_product (values : List Coordinate) :
    decode (Coordinate.product values) =
      NNReal.multiplicativeLaws.listProduct (values.map decode) :=
  Probability.Algebra.AdditiveCommutativeMonoidLaws.listSum_hom
    Coordinate.multiplicativeLaws.toAdditive NNReal.multiplicativeLaws.toAdditive decode
    decode_one decode_mul values

private theorem add_eq_zero_iff (left right : Coordinate) :
    Coordinate.add left right = Coordinate.zero ↔
      left = Coordinate.zero ∧ right = Coordinate.zero := by
  rcases left with _ | left <;> rcases right with _ | right
  · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  · exact ⟨fun equal => (by cases equal), fun both => (by cases both.2)⟩
  · exact ⟨fun equal => (by cases equal), fun both => (by cases both.1)⟩
  · exact ⟨fun equal => (by cases equal), fun both => (by cases both.1)⟩

public theorem sum_eq_zero_iff (values : List Coordinate) :
    Coordinate.sum values = Coordinate.zero ↔ ∀ value ∈ values, value = Coordinate.zero := by
  induction values with
  | nil => exact ⟨fun _ _ member => (nomatch member), fun _ => rfl⟩
  | cons value values induction =>
      rw [sum_cons, add_eq_zero_iff, induction]
      constructor
      · rintro ⟨head, tail⟩ entry member
        cases member with
        | head => exact head
        | tail _ member => exact tail entry member
      · intro every
        exact ⟨every value (List.Mem.head _),
          fun entry member => every entry (List.Mem.tail _ member)⟩

private theorem shift_add (amount : Carrier) (left right : Coordinate) :
    Coordinate.shift amount (Coordinate.add left right) =
      Coordinate.add (Coordinate.shift amount left) (Coordinate.shift amount right) := by
  rcases left with _ | left <;> rcases right with _ | right
  · rfl
  · rfl
  · rfl
  · exact congrArg Sum.inr (logSumExp_translate left right amount).symm

/-- Translation equivariance: shifting every term shifts the sum. -/
public theorem sum_shift (amount : Carrier) (values : List Coordinate) :
    Coordinate.sum (values.map (Coordinate.shift amount)) =
      Coordinate.shift amount (Coordinate.sum values) := by
  induction values with
  | nil => rfl
  | cons value values induction =>
      rw [List.map_cons, sum_cons, sum_cons, induction, shift_add]

private theorem add_monotone {left left' right right' : Coordinate}
    (leftLe : Coordinate.le left left') (rightLe : Coordinate.le right right') :
    Coordinate.le (Coordinate.add left right) (Coordinate.add left' right') := by
  rw [le_iff_decode] at leftLe rightLe ⊢
  rw [decode_add, decode_add]
  exact NNReal.add_le_add leftLe rightLe

public theorem sum_monotone (pairs : List (Coordinate × Coordinate))
    (ordered : ∀ pair ∈ pairs, Coordinate.le pair.1 pair.2) :
    Coordinate.le (Coordinate.sum (pairs.map Prod.fst)) (Coordinate.sum (pairs.map Prod.snd)) := by
  induction pairs with
  | nil => exact True.intro
  | cons pair pairs induction =>
      rw [List.map_cons, List.map_cons, sum_cons, sum_cons]
      exact add_monotone (ordered pair (List.Mem.head _))
        (induction fun entry member => ordered entry (List.Mem.tail _ member))

public theorem add_near (bound : Carrier) (left right left' right' : Coordinate)
    (nearLeft : Coordinate.Near bound left left') (nearRight : Coordinate.Near bound right right') :
    Coordinate.Near bound (Coordinate.add left right) (Coordinate.add left' right') := by
  rcases left with _ | left <;> rcases left' with _ | left' <;>
    rcases right with _ | right <;> rcases right' with _ | right'
  all_goals first
    | exact True.intro
    | exact (nearLeft : False).elim
    | exact (nearRight : False).elim
    | exact nearLeft
    | exact nearRight
    | exact le_trans (logSumExp_nonexpansive left right left' right')
        (maximum_le_iff.mpr ⟨nearLeft, nearRight⟩)

public theorem sum_near (bound : Carrier) (pairs : List (Coordinate × Coordinate))
    (near : ∀ pair ∈ pairs, Coordinate.Near bound pair.1 pair.2) :
    Coordinate.Near bound (Coordinate.sum (pairs.map Prod.fst))
      (Coordinate.sum (pairs.map Prod.snd)) := by
  induction pairs with
  | nil => exact True.intro
  | cons pair pairs induction =>
      rw [List.map_cons, List.map_cons, sum_cons, sum_cons]
      exact add_near bound _ _ _ _ (near pair (List.Mem.head _))
        (induction fun entry member => near entry (List.Mem.tail _ member))

/-- The total of the terms shifted down by `scale`: `∑ exp (ℓᵢ - scale)`. -/
@[expose] public def shiftedTotal (scale : Carrier) (values : List Coordinate) : NNReal :=
  NNReal.additiveLaws.listSum
    (values.map (fun value => decode (Coordinate.shift (neg scale) value)))

private theorem shiftedTotal_eq (scale : Carrier) (values : List Coordinate) :
    shiftedTotal scale values =
      decode (Coordinate.shift (neg scale) (Coordinate.sum values)) := by
  rw [← sum_shift, decode_sum, List.map_map]
  rfl

/-- At any scale the sum is `exp scale` times the shifted total. -/
public theorem decode_sum_scaled (scale : Carrier) (values : List Coordinate) :
    decode (Coordinate.sum values) =
      NNReal.mul (Positive.exp scale).toNonnegative (shiftedTotal scale values) := by
  rw [shiftedTotal_eq, decode_shift, ← NNReal.mul_assoc, exp_mul_exp_neg, NNReal.one_mul]

public theorem shiftedTotal_pivot (pivot : Carrier) (before after : List Coordinate) :
    shiftedTotal pivot (before ++ .inr pivot :: after) =
      NNReal.add NNReal.one (shiftedTotal pivot (before ++ after)) := by
  have own : decode (Coordinate.shift (neg pivot) (.inr pivot)) = NNReal.one := by
    rw [show Coordinate.shift (neg pivot) (.inr pivot) = Coordinate.one from
      congrArg Sum.inr (add_neg pivot)]
    exact decode_one
  unfold shiftedTotal
  rw [List.map_append, List.map_append, List.map_cons,
    Probability.Algebra.AdditiveCommutativeMonoidLaws.listSum_append,
    Probability.Algebra.AdditiveCommutativeMonoidLaws.listSum_append,
    Probability.Algebra.AdditiveCommutativeMonoidLaws.listSum_cons, own]
  change NNReal.add _ (NNReal.add NNReal.one _) = NNReal.add NNReal.one (NNReal.add _ _)
  rw [← NNReal.add_assoc, NNReal.add_comm _ NNReal.one, NNReal.add_assoc]

private theorem exists_pivot {scale : Carrier} :
    ∀ values : List Coordinate, Coordinate.maximum values = .inr scale →
      ∃ before after, values = before ++ .inr scale :: after
  | [], equal => by cases equal
  | value :: values, equal => by
      rw [maximum_cons] at equal
      rcases value with _ | value
      · rcases exists_pivot values equal with ⟨before, after, split⟩
        exact ⟨.inl () :: before, after, by rw [split]; rfl⟩
      · rcases rest : Coordinate.maximum values with _ | best
        · rw [rest] at equal
          have same : value = scale := Sum.inr.inj equal
          exact ⟨[], values, by rw [same]; rfl⟩
        · rw [rest] at equal
          have joined : Probability.Measure.Real.maximum value best = scale := Sum.inr.inj equal
          classical
          by_cases ordered : le value best
          · rw [maximum_of_le ordered] at joined
            rw [joined] at rest
            rcases exists_pivot values rest with ⟨before, after, split⟩
            exact ⟨.inr value :: before, after, by rw [split]; rfl⟩
          · rw [maximum_of_ge (not_le_iff_lt.mp ordered).left] at joined
            exact ⟨[], values, by rw [joined]; rfl⟩

private theorem one_le_add (value : NNReal) : NNReal.le NNReal.one (NNReal.add NNReal.one value) := by
  have raised := NNReal.add_le_add (NNReal.le_refl NNReal.one) (NNReal.zero_le value)
  rwa [NNReal.add_zero] at raised

/-- At the maximum the shifted total is at least one: the maximum's own term. -/
public theorem one_le_shiftedTotal (scale : Carrier) (values : List Coordinate)
    (maximal : Coordinate.maximum values = .inr scale) :
    NNReal.le NNReal.one (shiftedTotal scale values) := by
  rcases exists_pivot values maximal with ⟨before, after, rfl⟩
  rw [shiftedTotal_pivot]
  exact one_le_add _

private theorem positive_of_one_le {value : NNReal} (bounded : NNReal.le NNReal.one value) :
    lt zero value.toReal :=
  lt_of_lt_of_le one_positive bounded

/-- A sum at a finite scale is that scale plus the log of its shifted total. -/
private theorem sum_eq_scaled (scale : Carrier) (values : List Coordinate)
    (positive : lt zero (shiftedTotal scale values).toReal) :
    Coordinate.sum values =
      .inr (add scale (logIntegral (shiftedTotal scale values).toReal)) := by
  have decoded : (decode (Coordinate.sum values)).toReal =
      mul (Probability.Analysis.exp scale) (shiftedTotal scale values).toReal := by
    rw [decode_sum_scaled, NNReal.toReal_mul, toReal_exp_toNonnegative]
  rw [eq_finite_of_decode decoded (mul_positive (Probability.Analysis.exp_positive scale) positive),
    log_mul _ _ (Probability.Analysis.exp_positive scale) positive, Probability.Analysis.log_exp]

public theorem sum_eq_maximum_add (scale : Carrier) (values : List Coordinate)
    (maximal : Coordinate.maximum values = .inr scale) :
    Coordinate.sum values = .inr (add scale (logIntegral (shiftedTotal scale values).toReal)) :=
  sum_eq_scaled scale values (positive_of_one_le (one_le_shiftedTotal scale values maximal))

/-- Q3.2's anchored evidence `m + log1p S_other`: the pivot's own shifted term
is one at any split, so no maximality premise is needed. -/
public theorem sum_eq_pivot (pivot : Carrier) (before after : List Coordinate) :
    Coordinate.sum (before ++ .inr pivot :: after) =
      .inr (add pivot (logIntegral (add one (shiftedTotal pivot (before ++ after)).toReal))) := by
  have total := shiftedTotal_pivot pivot before after
  rw [sum_eq_scaled pivot _ (by rw [total]; exact positive_of_one_le (one_le_add _)), total,
    NNReal.toReal_add, NNReal.toReal_one]

/-- Q3.3's online state `(m, s)`, `s ≥ 1`, standing for `exp m * s`. -/
public structure Scaled where
  scale : Carrier
  total : Carrier
  one_le : Dedekind.le Dedekind.one total

/-- Empty, or a running scale and shifted total. -/
public abbrev Summary : Type := Option Scaled

private theorem scaled_ext {left right : Scaled} (scale : left.scale = right.scale)
    (total : left.total = right.total) : left = right := by
  rcases left with ⟨leftScale, leftTotal, _⟩
  rcases right with ⟨rightScale, rightTotal, _⟩
  cases scale
  cases total
  rfl

private theorem total_positive (state : Scaled) : lt zero state.total :=
  lt_of_lt_of_le one_positive state.one_le

/-- A shifted total, moved from `scale` to `top`. -/
private theorem shifted_positive (state : Scaled) (top : Carrier) :
    lt zero (mul state.total (Probability.Analysis.exp (sub state.scale top))) :=
  mul_positive (total_positive state) (Probability.Analysis.exp_positive _)

private theorem shifted_self (state : Scaled) :
    mul state.total (Probability.Analysis.exp (sub state.scale state.scale)) = state.total := by
  rw [sub_self, Probability.Analysis.exp_zero, mul_one]

private theorem one_le_combined (left right : Scaled) :
    le one (add
      (mul left.total (Probability.Analysis.exp
        (sub left.scale (Probability.Measure.Real.maximum left.scale right.scale))))
      (mul right.total (Probability.Analysis.exp
        (sub right.scale (Probability.Measure.Real.maximum left.scale right.scale))))) := by
  classical
  by_cases ordered : le left.scale right.scale
  · rw [maximum_of_le ordered, shifted_self]
    have raised := add_le_add (le_of_lt (shifted_positive left right.scale)) right.one_le
    rwa [zero_add] at raised
  · rw [maximum_of_ge (not_le_iff_lt.mp ordered).left, shifted_self]
    have raised := add_le_add left.one_le (le_of_lt (shifted_positive right left.scale))
    rwa [add_zero] at raised

/-- Two states at the larger scale. -/
private def combine (left right : Scaled) : Scaled where
  scale := Probability.Measure.Real.maximum left.scale right.scale
  total := add
    (mul left.total (Probability.Analysis.exp
      (sub left.scale (Probability.Measure.Real.maximum left.scale right.scale))))
    (mul right.total (Probability.Analysis.exp
      (sub right.scale (Probability.Measure.Real.maximum left.scale right.scale))))
  one_le := one_le_combined left right

private theorem combine_scale (left right : Scaled) :
    (combine left right).scale = Probability.Measure.Real.maximum left.scale right.scale :=
  rfl

private theorem combine_total (left right : Scaled) :
    (combine left right).total = add
      (mul left.total (Probability.Analysis.exp
        (sub left.scale (Probability.Measure.Real.maximum left.scale right.scale))))
      (mul right.total (Probability.Analysis.exp
        (sub right.scale (Probability.Measure.Real.maximum left.scale right.scale)))) :=
  rfl

namespace Summary

/-- The running-scale merge at the larger scale. -/
public def merge : Summary → Summary → Summary
  | none, right => right
  | some left, none => some left
  | some left, some right => some (combine left right)

/-- One coordinate as a state: zero is empty, and a finite coordinate is its
own scale with shifted total one. -/
private def single : Coordinate → Summary
  | .inl _ => none
  | .inr value => some ⟨value, one, le_refl one⟩

/-- Q3.3's update: merge in one coordinate, so the running scale moves up when
a larger coordinate arrives. -/
public def push (state : Summary) (value : Coordinate) : Summary :=
  merge state (single value)

/-- The represented sum `exp m * s`, and zero when empty. -/
@[expose] public def mass : Summary → NNReal
  | none => NNReal.zero
  | some state => NNReal.mul (Positive.exp state.scale).toNonnegative
      (NNReal.ofReal state.total)

/-- The evidence coordinate `m + log s`, an observation of the state. -/
@[expose] public def evidence : Summary → Coordinate
  | none => .inl ()
  | some state => .inr (add state.scale (logIntegral state.total))

end Summary

open Summary (merge push mass evidence)

private theorem merge_some (left right : Scaled) :
    merge (some left) (some right) = some (combine left right) :=
  rfl

private theorem push_eq_merge (state : Summary) (value : Coordinate) :
    push state value = merge state (Summary.single value) :=
  rfl

private theorem toReal_mass_some (state : Scaled) :
    (mass (some state)).toReal = mul (Probability.Analysis.exp state.scale) state.total := by
  show (NNReal.mul (Positive.exp state.scale).toNonnegative (NNReal.ofReal state.total)).toReal = _
  rw [NNReal.toReal_mul, toReal_exp_toNonnegative,
    NNReal.toReal_ofReal (le_of_lt (total_positive state))]

public theorem merge_scale (left right : Scaled) :
    (merge (some left) (some right)).map Scaled.scale =
      some (Probability.Measure.Real.maximum left.scale right.scale) := by
  rw [merge_some]
  rfl

public theorem merge_total (left right : Scaled) :
    (merge (some left) (some right)).map Scaled.total =
      some (add
        (mul left.total (Probability.Analysis.exp
          (sub left.scale (Probability.Measure.Real.maximum left.scale right.scale))))
        (mul right.total (Probability.Analysis.exp
          (sub right.scale (Probability.Measure.Real.maximum left.scale right.scale))))) := by
  rw [merge_some]
  rfl

public theorem merge_none (state : Summary) : merge none state = state ∧ merge state none = state := by
  rcases state with _ | state
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

public theorem merge_comm (left right : Summary) : merge left right = merge right left := by
  rcases left with _ | left <;> rcases right with _ | right
  · rfl
  · rfl
  · rfl
  · rw [merge_some, merge_some]
    apply congrArg some
    apply scaled_ext
    · rw [combine_scale, combine_scale, maximum_comm]
    · rw [combine_total, combine_total, maximum_comm right.scale, Dedekind.add_comm]

/-- A shifted total moved twice is moved once. -/
private theorem shifted_shifted (total scale middle top : Carrier) :
    mul (mul total (Probability.Analysis.exp (sub scale middle)))
        (Probability.Analysis.exp (sub middle top)) =
      mul total (Probability.Analysis.exp (sub scale top)) := by
  rw [Dedekind.mul_assoc, ← Probability.Analysis.exp_add, sub_add_sub]

public theorem merge_assoc (first second third : Summary) :
    merge (merge first second) third = merge first (merge second third) := by
  rcases first with _ | first <;> rcases second with _ | second <;>
    rcases third with _ | third
  all_goals try rfl
  rw [merge_some, merge_some, merge_some, merge_some]
  apply congrArg some
  apply scaled_ext
  · rw [combine_scale, combine_scale, combine_scale, combine_scale, maximum_assoc]
  · rw [combine_total, combine_total, combine_total, combine_total, combine_scale,
      combine_scale, Dedekind.add_mul, Dedekind.add_mul, shifted_shifted, shifted_shifted,
      shifted_shifted, shifted_shifted, maximum_assoc, Dedekind.add_assoc]

/-- Merging a fold continues the fold from the merge. -/
private theorem merge_foldl (state : Summary) (values : List Coordinate) :
    ∀ start : Summary,
      merge state (values.foldl push start) = values.foldl push (merge state start) := by
  induction values with
  | nil => intro start; rfl
  | cons value values induction =>
      intro start
      rw [List.foldl_cons, List.foldl_cons, induction, push_eq_merge, push_eq_merge, merge_assoc]

public theorem merge_fold (left right : List Coordinate) :
    merge (left.foldl push none) (right.foldl push none) = (left ++ right).foldl push none := by
  rw [merge_foldl, (merge_none _).2, List.foldl_append]

private theorem fold_cons (value : Coordinate) (values : List Coordinate) :
    (value :: values).foldl push none =
      merge (Summary.single value) (values.foldl push none) := by
  rw [merge_foldl, (merge_none _).2]
  rfl

public theorem push_none (value : Carrier) :
    push none (.inr value) = some ⟨value, one, le_refl one⟩ := by
  rw [push_eq_merge]
  rfl

public theorem push_zero (state : Summary) : push state (.inl ()) = state :=
  (merge_none state).2

public theorem push_below (state : Scaled) (value : Carrier) (below : le value state.scale) :
    (push (some state) (.inr value)).map Scaled.scale = some state.scale ∧
      (push (some state) (.inr value)).map Scaled.total =
        some (add state.total (Probability.Analysis.exp (sub value state.scale))) := by
  rw [push_eq_merge]
  refine ⟨?_, ?_⟩
  · rw [show Summary.single (.inr value) = some ⟨value, one, le_refl one⟩ from rfl, merge_scale,
      maximum_of_ge below]
  · rw [show Summary.single (.inr value) = some ⟨value, one, le_refl one⟩ from rfl, merge_total,
      maximum_of_ge below, shifted_self]
    exact congrArg some (congrArg (add state.total) (one_mul _))

public theorem push_above (state : Scaled) (value : Carrier) (above : lt state.scale value) :
    (push (some state) (.inr value)).map Scaled.scale = some value ∧
      (push (some state) (.inr value)).map Scaled.total =
        some (add (mul state.total (Probability.Analysis.exp (sub state.scale value))) one) := by
  rw [push_eq_merge]
  refine ⟨?_, ?_⟩
  · rw [show Summary.single (.inr value) = some ⟨value, one, le_refl one⟩ from rfl, merge_scale,
      maximum_of_le (le_of_lt above)]
  · rw [show Summary.single (.inr value) = some ⟨value, one, le_refl one⟩ from rfl, merge_total,
      maximum_of_le (le_of_lt above), sub_self, Probability.Analysis.exp_zero, mul_one]

/-- The mass of a merge is the sum of the masses. -/
public theorem mass_merge (left right : Summary) :
    mass (merge left right) = NNReal.add (mass left) (mass right) := by
  rcases left with _ | left
  · exact (NNReal.zero_add _).symm
  rcases right with _ | right
  · exact (NNReal.add_zero _).symm
  apply NNReal.ext
  have moved : ∀ (state : Scaled) (top : Carrier),
      mul (Probability.Analysis.exp top)
          (mul state.total (Probability.Analysis.exp (sub state.scale top))) =
        mul (Probability.Analysis.exp state.scale) state.total := by
    intro state top
    rw [Dedekind.mul_comm state.total, ← Dedekind.mul_assoc, ← Probability.Analysis.exp_add,
      add_sub_cancel]
  rw [merge_some, toReal_mass_some, NNReal.toReal_add, toReal_mass_some, toReal_mass_some,
    combine_scale, combine_total, Dedekind.mul_add, moved, moved]

private theorem mass_single (value : Coordinate) : mass (Summary.single value) = decode value := by
  rcases value with _ | value
  · rfl
  apply NNReal.ext
  rw [show Summary.single (.inr value) = some ⟨value, one, le_refl one⟩ from rfl,
    toReal_mass_some, toReal_decode_finite, mul_one]

public theorem mass_push (state : Summary) (value : Coordinate) :
    mass (push state value) = NNReal.add (mass state) (decode value) := by
  rw [push_eq_merge, mass_merge, mass_single]

public theorem mass_eq_zero_iff (state : Summary) : mass state = NNReal.zero ↔ state = none := by
  rcases state with _ | state
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  constructor
  · intro vanishing
    have reread := congrArg NNReal.toReal vanishing
    rw [toReal_mass_some, NNReal.toReal_zero] at reread
    rcases mul_eq_zero_iff.mp reread with expZero | totalZero
    · exact (nonzero_of_positive (Probability.Analysis.exp_positive state.scale) expZero).elim
    · exact (nonzero_of_positive (total_positive state) totalZero).elim
  · intro impossible
    cases impossible

/-- The evidence decodes to the mass. -/
public theorem decode_evidence (state : Summary) : decode (evidence state) = mass state := by
  rcases state with _ | state
  · rfl
  apply NNReal.ext
  rw [toReal_mass_some]
  show (decode (.inr (add state.scale (logIntegral state.total)))).toReal = _
  rw [toReal_decode_finite, Probability.Analysis.exp_add,
    Probability.Analysis.exp_log _ (total_positive state)]

public theorem evidence_merge (left right : Summary) :
    evidence (merge left right) = Coordinate.add (evidence left) (evidence right) := by
  apply decode_injective
  rw [decode_evidence, mass_merge, decode_add, decode_evidence, decode_evidence]

private theorem evidence_single (value : Coordinate) : evidence (Summary.single value) = value := by
  rcases value with _ | value
  · rfl
  · show Sum.inr (add value (logIntegral one)) = _
    rw [log_one, add_zero]

/-- The fold's evidence is the sum. -/
public theorem evidence_fold (values : List Coordinate) :
    evidence (values.foldl push none) = Coordinate.sum values := by
  induction values with
  | nil => rfl
  | cons value values induction =>
      rw [fold_cons, evidence_merge, evidence_single, induction]
      rfl

/-- The fold's scale is the maximum. -/
public theorem scale_fold (values : List Coordinate) :
    ((values.foldl push none).map Scaled.scale).elim Coordinate.zero Sum.inr =
      Coordinate.maximum values := by
  induction values with
  | nil => rfl
  | cons value values induction =>
      rw [fold_cons, maximum_cons, ← induction]
      rcases value with _ | value
      · rfl
      · cases values.foldl push none <;> rfl

public theorem maximum_eq_zero_iff (values : List Coordinate) :
    Coordinate.maximum values = Coordinate.zero ↔ Coordinate.sum values = Coordinate.zero := by
  rw [← scale_fold, ← evidence_fold]
  cases values.foldl push none with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some state => exact ⟨fun equal => (by cases equal), fun equal => (by cases equal)⟩

/-- Q3.4: the normalized log coordinate `(ℓ - m) - log s`, with the scale and
the shifted total kept apart. Zero stays zero. -/
@[expose] public def normalizedLog (state : Scaled) : Coordinate → Coordinate
  | .inl _ => .inl ()
  | .inr value => .inr (sub (sub value state.scale) (logIntegral state.total))

/-- Q3.4's first formula, `p_i = e^{ℓ_i - m} / A`, from the retained pair. -/
public theorem decode_normalizedLog_shifted (state : Scaled) (value : Coordinate) :
    decode (normalizedLog state value) =
      NNReal.div (decode (Coordinate.shift (neg state.scale) value))
        (NNReal.ofReal state.total) := by
  rcases value with _ | value
  · exact (NNReal.zero_div _).symm
  apply NNReal.ext
  show (decode (.inr (sub (sub value state.scale) (logIntegral state.total)))).toReal =
    (NNReal.div (decode (.inr (add value (neg state.scale)))) (NNReal.ofReal state.total)).toReal
  rw [toReal_decode_finite, NNReal.toReal_div, toReal_decode_finite,
    NNReal.toReal_ofReal (le_of_lt (total_positive state)), ← sub_eq_add_neg value,
    sub_eq_add_neg (sub value state.scale), Probability.Analysis.exp_add, Probability.Analysis.exp_neg,
    Probability.Analysis.exp_log _ (total_positive state), div_eq_mul_inverse]

public theorem decode_normalizedLog (state : Scaled) (value : Coordinate) :
    decode (normalizedLog state value) = NNReal.div (decode value) (mass (some state)) := by
  rcases value with _ | value
  · exact (NNReal.zero_div _).symm
  apply NNReal.ext
  show (decode (.inr (sub (sub value state.scale) (logIntegral state.total)))).toReal = _
  rw [toReal_decode_finite, NNReal.toReal_div, toReal_decode_finite, toReal_mass_some,
    sub_sub_eq, sub_eq_add_neg, Probability.Analysis.exp_add, Probability.Analysis.exp_neg,
    Probability.Analysis.exp_add, Probability.Analysis.exp_log _ (total_positive state),
    div_eq_mul_inverse]

private theorem add_div_nonnegative (left right divisor : NNReal) :
    NNReal.div (NNReal.add left right) divisor =
      NNReal.add (NNReal.div left divisor) (NNReal.div right divisor) := by
  apply NNReal.ext
  rw [NNReal.toReal_div, NNReal.toReal_add, NNReal.toReal_add, NNReal.toReal_div,
    NNReal.toReal_div, add_div]

public theorem normalizedLog_total (state : Scaled) (values : List Coordinate)
    (folded : values.foldl push none = some state) :
    NNReal.additiveLaws.listSum (values.map (fun value => decode (normalizedLog state value))) =
      NNReal.one := by
  have divided := Probability.Algebra.AdditiveCommutativeMonoidLaws.listSum_hom NNReal.additiveLaws
    NNReal.additiveLaws (fun total => NNReal.div total (mass (some state)))
    (NNReal.zero_div _) (fun left right => add_div_nonnegative left right _) (values.map decode)
  rw [List.map_map] at divided
  have terms : (fun value => decode (normalizedLog state value)) =
      (fun total => NNReal.div total (mass (some state))) ∘ decode := by
    funext value
    exact decode_normalizedLog state value
  have nonzero : mass (some state) ≠ NNReal.zero := fun vanishing =>
    by cases (mass_eq_zero_iff _).mp vanishing
  rw [terms, ← divided, ← decode_sum, ← evidence_fold, folded, decode_evidence,
    NNReal.div_self nonzero]

public theorem normalizedLog_ratio (state : Scaled) (left right : Coordinate) :
    NNReal.mul (decode (normalizedLog state left)) (decode right) =
      NNReal.mul (decode left) (decode (normalizedLog state right)) := by
  rw [decode_normalizedLog, decode_normalizedLog]
  apply NNReal.ext
  rw [NNReal.toReal_mul, NNReal.toReal_mul, NNReal.toReal_div, NNReal.toReal_div,
    ← div_mul_right, mul_div_assoc]

/-- Q3.4's `log Z = m + log A`, about the inputs. -/
public theorem sum_eq_of_fold (state : Scaled) (values : List Coordinate)
    (folded : values.foldl push none = some state) :
    Coordinate.sum values = .inr (add state.scale (logIntegral state.total)) := by
  rw [← evidence_fold, folded]
  rfl

/-- The normalized coordinates do not depend on the representing scale. -/
public theorem normalizedLog_congr (left right : Scaled) (value : Coordinate)
    (equal : mass (some left) = mass (some right)) :
    normalizedLog left value = normalizedLog right value := by
  have evidenced : evidence (some left) = evidence (some right) := by
    apply decode_injective
    rw [decode_evidence, decode_evidence, equal]
  have anchored : add left.scale (logIntegral left.total) =
      add right.scale (logIntegral right.total) := Sum.inr.inj evidenced
  rcases value with _ | value
  · rfl
  · show Sum.inr (sub (sub value left.scale) (logIntegral left.total)) =
      Sum.inr (sub (sub value right.scale) (logIntegral right.total))
    rw [sub_sub_eq, sub_sub_eq, anchored]

end

end Probability.Analysis.Logarithm
