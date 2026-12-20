module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Ch.Syntax.Shape
public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Carrier.PAP.Analytic
public import RePPL.Ch.Carrier.Uniform
public import Probability.Analysis.Exponential
public import Probability.Real.Grind.Basic
import Probability.Real.Grind
public import RePPL.Ch.Carrier.Stock.Real
public import RePPL.Ch.Carrier.Reduce
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # log Σ exp, shifted by the maximum

`logSumExp count vector` returns `log (Σᵢ exp vᵢ)` as a point mass. It binds
the vector, then its maximum `m` (a `reduce .max`), and returns the value form
`logSumExpAt`, `m + log s` with `s = Σᵢ exp (vᵢ − m)` (a `reduce .sum` over
ℝ≥0). Every term of `s` is at most one when `m` is the maximum, so a floating
sum cannot overflow, and the entry at the maximum contributes `exp 0 = 1`, so
`s ≥ 1` (`shiftedSum_one_le`).

The value form reads `s` as a positive through the classifier `classify
.positive` and takes `log` on that side. The sum is positive at every center, so
the other side, which answers `0`, is never taken, and the value reads
`log Σᵢ exp vᵢ` at every center (`logSumExpAt_eval`): `m + log (Σ exp
(vᵢ − m)) = log Σ exp vᵢ` holds at every real `m` (`shift_cancel`), so the
contract names no property of the maximum reduction. A caller can read the
value form inside a value, such as a score's weight, or bind `logSumExp`.

The code is first order at a pure vector (`logSumExp_interpretation`), and its
kernel there is the Dirac law at `log Σᵢ exp vᵢ` of the vector's raw
evaluation (`logSumExp_kernel`).
-/

set_option autoImplicit false

namespace RePPL.Distributions.Functions.LogSumExp

open Probability.Measure Probability.Measure.Real Probability.Real Probability.Real.Construction
open Probability.Real.Construction.Dedekind (add mul neg sub zero one lt le)
open Probability.Analysis (exp exp_positive exp_add exp_zero log_exp)
open Probability.Analysis.Logarithm (logIntegral log_mul)
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Reduce RePPL.Ch.Carrier.Space

variable {count : Nat}

/-! ### The code -/

/-- The vector's maximum, the newest variable's. -/
def shift {context : Ctx} : Val (.tensor [count] (.real .all) :: context) (.real .all) :=
  ch% vector ⊢ maximum vector

/-- `Σᵢ exp (vᵢ − m)` read as a real, with `m` the newest variable and the
vector beneath it. Each term is positive, so the sum is taken over ℝ≥0. -/
def shiftedSum {context : Ctx} :
    Val (.real .all :: .tensor [count] (.real .all) :: context) (.real .all) :=
  ch% vector, center ⊢
    toReal (sum (tabulate fun (index : Fin [count]) =>
      toNNReal (exp (tensorIndex vector index - center) : ℝ>0)))

/-! ### The value -/

/-- `log Σᵢ exp vᵢ`. -/
@[trust_claim] noncomputable def logSumExpValue (vector : Shape.Index [count] → Carrier) :
    Carrier :=
  logIntegral (Shape.fold add zero fun index => exp (vector index))

/-- The terms of the shifted sum, as the code reads them. -/
noncomputable def shiftedTerm (vector : Shape.Index [count] → Carrier) (center : Carrier)
    (index : Shape.Index [count]) : base.Refined .nonneg :=
  ⟨exp (sub (vector index) center), (exp_positive _).left⟩

/-- The shifted sum, as the code reads it. -/
noncomputable def shiftedSumValue (vector : Shape.Index [count] → Carrier) (center : Carrier) :
    Carrier :=
  (base.reduceAt .sum .nonneg rfl (shiftedTerm vector center)).val

/-! ### Sums over a list -/

section Sums

variable {ι : Type}

/-- A real sum over a list, in `Shape.fold`'s order. -/
noncomputable def listSum (terms : ι → Carrier) (indices : List ι) : Carrier :=
  indices.foldr (fun index total => add (terms index) total) zero

theorem listSum_scale (factor : Carrier) (terms : ι → Carrier) :
    ∀ indices : List ι,
      listSum (fun index => mul factor (terms index)) indices = mul factor (listSum terms indices)
  | [] => by
      show zero = mul factor zero
      real_grind
  | index :: rest => by
      show add _ (listSum _ rest) = mul factor (add _ (listSum _ rest))
      rw [listSum_scale factor terms rest]
      real_grind

theorem listSum_nonnegative (terms : ι → Carrier) (nonnegative : ∀ index, le zero (terms index)) :
    ∀ indices : List ι, le zero (listSum terms indices)
  | [] => Dedekind.le_refl zero
  | index :: rest => by
      have head := nonnegative index
      have tail := listSum_nonnegative terms nonnegative rest
      show le zero (add (terms index) (listSum terms rest))
      real_grind

/-- A sum of nonnegative terms is at least each of its terms. -/
theorem le_listSum (terms : ι → Carrier) (nonnegative : ∀ index, le zero (terms index))
    {member : ι} :
    ∀ {indices : List ι}, member ∈ indices → le (terms member) (listSum terms indices)
  | _ :: rest, .head _ => by
      have tail := listSum_nonnegative terms nonnegative rest
      show le (terms member) (add (terms member) (listSum terms rest))
      real_grind
  | index :: rest, .tail _ inside => by
      have head := nonnegative index
      have tail := le_listSum terms nonnegative inside
      show le (terms member) (add (terms index) (listSum terms rest))
      real_grind

end Sums

theorem shiftedSumValue_listSum (vector : Shape.Index [count] → Carrier) (center : Carrier) :
    shiftedSumValue vector center =
      listSum (fun index => (shiftedTerm vector center index).val) (Shape.enumerate [count]) := by
  unfold shiftedSumValue
  rw [reduceAt_sum_eq_listSum, ← Shape.fold_eq_listSum Dedekind.additiveLaws]
  rfl

/-! ### The shift cancels -/

theorem shiftedTerm_toReal (vector : Shape.Index [count] → Carrier) (center : Carrier)
    (index : Shape.Index [count]) :
    (shiftedTerm vector center index).val = mul (exp (neg center)) (exp (vector index)) := by
  show exp (sub (vector index) center) = _
  rw [Dedekind.sub_eq_add_neg, exp_add, Dedekind.mul_comm]

/-- The shifted sum is `exp (−m)` times the unshifted one. -/
theorem shiftedSumValue_eq (vector : Shape.Index [count] → Carrier) (center : Carrier) :
    shiftedSumValue vector center =
      mul (exp (neg center))
        (listSum (fun index => exp (vector index)) (Shape.enumerate [count])) := by
  rw [shiftedSumValue_listSum, ← listSum_scale]
  exact congrArg (listSum · _) (funext (shiftedTerm_toReal vector center))

/-- A nonempty shape's sum of exponentials is positive. -/
theorem listSum_exp_positive [NeZero count] (vector : Shape.Index [count] → Carrier) :
    lt zero (listSum (fun index => exp (vector index)) (Shape.enumerate [count])) := by
  let first : Shape.Index [count] := (⟨0, Nat.pos_of_neZero count⟩, ())
  have bound := le_listSum (fun index => exp (vector index)) (fun index => (exp_positive _).left)
    (Shape.mem_enumerate [count] first)
  exact Dedekind.lt_of_lt_of_le (exp_positive (vector first)) bound

/-- At every center `m`, `m + log (Σ exp (vᵢ − m)) = log Σ exp vᵢ`. -/
@[trust_claim] theorem shift_cancel [NeZero count] (vector : Shape.Index [count] → Carrier)
    (center : Carrier) :
    add center (logIntegral (shiftedSumValue vector center)) = logSumExpValue vector := by
  have positive := listSum_exp_positive vector
  show add center (logIntegral _) = logIntegral (listSum _ _)
  rw [shiftedSumValue_eq, log_mul _ _ (exp_positive _) positive, log_exp]
  real_grind

/-- The maximum reduction returns one of the entries of a nonempty vector. -/
theorem maximum_attained [NeZero count] (vector : Shape.Index [count] → base.Refined .all) :
    ∃ index, base.reduceAt .max .all rfl vector = vector index := by
  let step := fun left right : base.Refined .all =>
    bif base.lt left.val right.val then right else left
  have chosen : ∀ (rest : List (Shape.Index [count])) (start : Shape.Index [count]),
      ∃ index,
        rest.foldr (fun index total => step (vector index) total) (vector start) =
          vector index := by
    intro rest start
    induction rest with
    | nil => exact ⟨start, rfl⟩
    | cons head rest held =>
        obtain ⟨index, equal⟩ := held
        show ∃ found, step (vector head) (rest.foldr _ _) = vector found
        rw [equal]
        show ∃ found,
          (bif base.lt (vector head).val (vector index).val then vector index
            else vector head) = vector found
        cases base.lt (vector head).val (vector index).val
        · exact ⟨head, rfl⟩
        · exact ⟨index, rfl⟩
  show ∃ index, Shape.foldFirst step _ vector = vector index
  unfold Shape.foldFirst
  split
  · rename_i empty
    have member := Shape.mem_enumerate [count] (⟨0, Nat.pos_of_neZero count⟩, ())
    rw [empty] at member
    exact absurd member List.not_mem_nil
  · exact chosen _ _

/-- At the shift the code takes, the shifted sum is at least one, so the
logarithm reads a positive argument. -/
@[trust_claim] theorem shiftedSum_one_le [NeZero count]
    (vector : Shape.Index [count] → base.Refined .all) :
    le one
      (shiftedSumValue (fun index => (vector index).val)
        (base.reduceAt .max .all rfl vector).val) := by
  obtain ⟨top, equal⟩ := maximum_attained vector
  rw [equal]
  rw [shiftedSumValue_listSum]
  have bound := le_listSum
    (fun index => (shiftedTerm (fun index => (vector index).val) (vector top).val index).val)
    (fun index => (exp_positive _).left) (Shape.mem_enumerate [count] top)
  have at_top : (shiftedTerm (fun index => (vector index).val) (vector top).val top).val = one := by
    show exp (sub (vector top).val (vector top).val) = one
    rw [Dedekind.sub_self, exp_zero]
  rw [at_top] at bound
  exact bound

/-! ### The value form -/

/-- `m + log Σᵢ exp (vᵢ − m)` as a value, with `m` the newest variable and the
vector beneath it. `classify .positive` reads the shifted sum as a positive, which it
is at every `m`, so the left arm, which answers `0`, is never taken. A caller
binds the vector and its `shift`, then reads this value, for instance as a
score's weight. -/
def logSumExpAt {context : Ctx} :
    Val (.real .all :: .tensor [count] (.real .all) :: context) (.real .all) :=
  ch% vector, center ⊢
    match toPositive? shiftedSum with
    | inl outside => 0
    | inr positive => center + log positive

/-- The shifted sum is positive at every center: it is at least its first term. -/
theorem shiftedSumValue_positive [NeZero count] (vector : Shape.Index [count] → Carrier)
    (center : Carrier) : lt zero (shiftedSumValue vector center) := by
  let first : Shape.Index [count] := (⟨0, Nat.pos_of_neZero count⟩, ())
  rw [shiftedSumValue_listSum]
  exact Dedekind.lt_of_lt_of_le (exp_positive _)
    (le_listSum (fun index => (shiftedTerm vector center index).val)
      (fun index => (exp_positive _).left) (Shape.mem_enumerate [count] first))

/-- The value form reads `log Σᵢ exp vᵢ` at every center. -/
@[trust_claim] theorem logSumExpAt_eval [NeZero count] {context : Ctx}
    (pure : Pure (logSumExpAt (count := count) (context := context))) (center : base.Refined .all)
    (vector : Shape.Index [count] → base.Refined .all) (rest : Env base context) :
    (logSumExpAt.eval base pure (center, vector, rest)).val =
      logSumExpValue (fun index => (vector index).val) := by
  have guard : ∀ evidence,
      (Val.classify .positive (shiftedSum (count := count) (context := context))).eval base evidence
          (center, vector, rest) =
        .inr ⟨shiftedSumValue (fun index => (vector index).val) center.val,
          shiftedSumValue_positive (fun index => (vector index).val) center.val⟩ := by
    intro _
    simp only [shiftedSum, phrase_eval, Var.get, UnaryOp.eval]
    exact classify_of_holds _
  refine congrArg Subtype.val
      (Val.eval_sumCases base (.classify .positive shiftedSum) (.rat .all ⟨0, rfl⟩)
        (.add rfl (.var (.tail .head)) (.log (.var .head))) pure (center, vector, rest)) |>.trans
    ?_
  rw [guard]
  simp only [Sum.elim_inr, phrase_eval, Var.get, UnaryOp.eval, BinaryOp.eval]
  exact shift_cancel _ center.val

/-! ### The program -/

/-- `log Σᵢ exp vᵢ` as a point mass: bind the vector, then its maximum `m`, and
return the value form `m + log Σᵢ exp (vᵢ − m)`. -/
def logSumExp {context : Ctx} (count : Nat) (vector : Val context (.tensor [count] (.real .all))) :
    Code context .prob (.real .all) :=
  ch% do
    let values := vector
    let center := maximum values
    return logSumExpAt

/-! ### The law -/

/-- The code is first order wherever its vector is a pure, kept value. -/
@[trust_claim] theorem logSumExp_interpretation {context : Ctx}
    {environment : FirstOrderContext context} {vector : Val context (.tensor [count] (.real .all))}
    (pure : Pure vector) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.real .all)
      (logSumExp count vector) :=
  .bind (a := FirstOrder.tensor [count] (.real .all)) (.ret pure)
    (.bind (a := FirstOrder.real .all) (.ret (o := FirstOrder.real .all) rfl) (.ret rfl))

/-- The kernel of the code at a pure vector is the point mass at
`log Σᵢ exp vᵢ` of the vector's raw evaluation, lifted onto the real line's
carrier. -/
@[trust_claim] theorem logSumExp_kernel [NeZero count] {context : Ctx}
    {environment : FirstOrderContext context} {vector : Val context (.tensor [count] (.real .all))}
    (pure : Pure vector)
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.real .all)
      (logSumExp count vector))
    (input : Env base context) :
    interpretation.kernel input =
      Measure.dirac (FirstOrder.real .all).space
        (Carrier.Stock.Real.realLift
          (logSumExpValue (fun index => (vector.eval base pure input index).val))) := by
  let tensor := FirstOrder.tensor [count] (.real .all)
  let below := FirstOrderContext.cons tensor environment
  let atShift : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons (.real .all) below) (.real .all)
      (.ret (logSumExpAt (count := count) (context := context))) := .ret rfl
  let body : Meaning.Safe.FirstOrder.FirstOrderInterpretation below (.real .all)
      (.bind (.ret (shift (count := count) (context := context))) (.ret logSumExpAt)) :=
    .bind (a := FirstOrder.real .all) (.ret (o := FirstOrder.real .all) rfl) atShift
  let read := vector.eval base pure input
  refine (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_bind tensor pure
      interpretation body input).trans
    ?_
  refine (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_bind (.real .all) rfl body
      atShift (read, input)).trans
    ?_
  refine (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_eval rfl atShift _).trans ?_
  exact congrArg (Measure.dirac (FirstOrder.real .all).space)
    (Subtype.ext (logSumExpAt_eval rfl _ read input))

end RePPL.Distributions.Functions.LogSumExp

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
