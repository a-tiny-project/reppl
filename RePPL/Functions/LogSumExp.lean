import RePPL.Ch.HigherOrder.Conservativity
import RePPL.Ch.Shape
import RePPL.Ch.Semantics.Analytic
import RePPL.Ch.Semantics.Uniform
import Problib.Analysis.Exponential
import Problib.Real.Grind
import Trust.Claim

/-! # log Σ exp, shifted by the maximum

`logSumExp count vector` returns `log (Σᵢ exp vᵢ)` as a point mass. It binds
the vector, then its maximum `m` (a `reduce .max`), then the library call
`log` at `s = Σᵢ exp (vᵢ − m)` (a `reduce .sum` over ℝ≥0), and returns
`m + log s`. Every term of `s` is at most one when `m` is the maximum, so a
floating sum cannot overflow, and the entry at the maximum contributes
`exp 0 = 1`, so `s ≥ 1` and the logarithm's zero extension at nonpositive
arguments never applies (`shiftedSum_one_le`).

The law does not depend on which value the shift takes: `m + log (Σ exp
(vᵢ − m)) = log Σ exp vᵢ` holds at every real `m` (`shift_cancel`), so the
contract (`logSumExp_law`) names no property of the maximum reduction. Its
kernel reading at a pure vector is the Dirac law at the vector's raw
evaluation (`logSumExp_kernel`).

`logSumExp` calls `log` as code, and a caller binds the result,
`let l ← logSumExp …`. The value form `logSumExpAt` reads the shifted sum as a
positive through the guard `toPositive?` and takes `logPositive` on that side.
The sum is positive at every center, so the other side, which answers `0`, is
never taken, and the value reads `log Σᵢ exp vᵢ` at every center
(`logSumExpAt_eval`). A caller can read it inside a value, such as a score's
weight.
-/

set_option autoImplicit false

namespace RePPL.Functions

open Problib.Measure Problib.Measure.Real Problib.Real Problib.Real.Construction
open Problib.Real.Construction.Dedekind (add mul neg sub zero one lt le)
open Problib.Analysis (exp exp_positive exp_add exp_zero log_exp)
open Problib.Analysis.Logarithm (logIntegral log_mul)
open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Ch.HigherOrder (interpret Interpretable)

variable {count : Nat}

/-! ### The code -/

/-- The vector's maximum, the newest variable's. -/
def shift {context : Ctx} : Val (.tensor [count] .real :: context) .real :=
  .reduce .max .real (.var .head)

/-- `Σᵢ exp (vᵢ − m)` read as a real, with `m` the newest variable and the
vector beneath it. Each term is positive, so the sum is taken over ℝ≥0. -/
def shiftedSum {context : Ctx} : Val (.real :: .tensor [count] .real :: context) .real :=
  .nnrealToReal (.reduce .sum .nnreal (.tabulate (.positiveToNNReal (.expPositive
    (.realSub (.tensorIndex (.var (.tail (.tail .head))) (.var .head)) (.var (.tail .head)))))))

/-- `log Σᵢ exp vᵢ` as a point mass, computed as `m + log Σᵢ exp (vᵢ − m)` with
`m` the vector's maximum. -/
def logSumExp {context : Ctx} (count : Nat) (vector : Val context (.tensor [count] .real)) :
    Code context .prob .real :=
  .bind (.ret vector) (.bind (.ret shift)
    (.bind (.realFn .log shiftedSum) (.ret (.realAdd (.var (.tail .head)) (.var .head)))))

/-- The code has a meaning when its vector does. -/
theorem logSumExp_interpretable {context : Ctx} {vector : Val context (.tensor [count] .real)}
    (interpretable : Interpretable vector) : Interpretable (logSumExp count vector) :=
  ⟨interpretable, by repeat' (first | exact trivial | constructor)⟩

/-! ### The value -/

/-- `log Σᵢ exp vᵢ`. -/
@[trust_claim] noncomputable def logSumExpValue (vector : Shape.Index [count] → Carrier) :
    Carrier :=
  logIntegral (Shape.fold add zero fun index => exp (vector index))

/-- The terms of the shifted sum, as the code reads them. -/
noncomputable def shiftedTerm (vector : Shape.Index [count] → Carrier) (center : Carrier)
    (index : Shape.Index [count]) : NNReal :=
  base.positiveToNNReal (base.expPositive (sub (vector index) center))

/-- The shifted sum, as the code reads it. -/
noncomputable def shiftedSumValue (vector : Shape.Index [count] → Carrier) (center : Carrier) :
    Carrier :=
  NNReal.toReal (base.nnrealReduce .sum (shiftedTerm vector center))

/-! ### Sums over a list -/

section Sums

variable {ι : Type}

/-- A real sum over a list, in `Shape.fold`'s order. -/
noncomputable def listSum (terms : ι → Carrier) (indices : List ι) : Carrier :=
  indices.foldr (fun index total => add (terms index) total) zero

theorem listSum_toReal (terms : ι → NNReal) :
    ∀ indices : List ι,
      NNReal.toReal (indices.foldr (fun index total => NNReal.add (terms index) total) NNReal.zero) =
        listSum (fun index => NNReal.toReal (terms index)) indices
  | [] => rfl
  | index :: rest => by
      show add _ _ = add _ _
      rw [listSum_toReal terms rest]
      rfl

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
    {member : ι} : ∀ {indices : List ι}, member ∈ indices → le (terms member) (listSum terms indices)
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

/-! ### The shift cancels -/

theorem shiftedTerm_toReal (vector : Shape.Index [count] → Carrier) (center : Carrier)
    (index : Shape.Index [count]) :
    NNReal.toReal (shiftedTerm vector center index) = mul (exp (neg center)) (exp (vector index)) := by
  show exp (sub (vector index) center) = _
  rw [Dedekind.sub_eq_add_neg, exp_add, Dedekind.mul_comm]

/-- The shifted sum is `exp (−m)` times the unshifted one. -/
theorem shiftedSumValue_eq (vector : Shape.Index [count] → Carrier) (center : Carrier) :
    shiftedSumValue vector center =
      mul (exp (neg center)) (listSum (fun index => exp (vector index)) (Shape.enumerate [count])) := by
  show NNReal.toReal ((Shape.enumerate [count]).foldr
    (fun index total => NNReal.add (shiftedTerm vector center index) total) (base.nnrealLiteral 0)) = _
  rw [show base.nnrealLiteral 0 = NNReal.zero from NNReal.ofRat_zero, listSum_toReal,
    ← listSum_scale]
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
    add center (realFunction .log (shiftedSumValue vector center)) = logSumExpValue vector := by
  have positive := listSum_exp_positive vector
  show add center (logIntegral _) = logIntegral (listSum _ _)
  rw [shiftedSumValue_eq, log_mul _ _ (exp_positive _) positive, log_exp]
  real_grind

/-- The maximum reduction returns one of the entries of a nonempty vector. -/
theorem maximum_attained [NeZero count] (vector : Shape.Index [count] → Carrier) :
    ∃ index, base.realReduce .max vector = vector index := by
  let step := fun left right : Carrier => bif base.realLt left right then right else left
  have chosen : ∀ (rest : List (Shape.Index [count])) (start : Shape.Index [count]),
      ∃ index, rest.foldr (fun index total => step (vector index) total) (vector start) =
        vector index := by
    intro rest start
    induction rest with
    | nil => exact ⟨start, rfl⟩
    | cons head rest held =>
        obtain ⟨index, equal⟩ := held
        show ∃ found, step (vector head) (rest.foldr _ _) = vector found
        rw [equal]
        show ∃ found, (bif base.realLt (vector head) (vector index) then vector index
          else vector head) = vector found
        cases base.realLt (vector head) (vector index)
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
@[trust_claim] theorem shiftedSum_one_le [NeZero count] (vector : Shape.Index [count] → Carrier) :
    le one (shiftedSumValue vector (base.realReduce .max vector)) := by
  obtain ⟨top, equal⟩ := maximum_attained vector
  rw [equal]
  show le one (NNReal.toReal ((Shape.enumerate [count]).foldr
    (fun index total => NNReal.add (shiftedTerm vector (vector top) index) total)
    (base.nnrealLiteral 0)))
  rw [show base.nnrealLiteral 0 = NNReal.zero from NNReal.ofRat_zero, listSum_toReal]
  have bound := le_listSum (fun index => NNReal.toReal (shiftedTerm vector (vector top) index))
    (fun index => (exp_positive _).left) (Shape.mem_enumerate [count] top)
  have at_top : NNReal.toReal (shiftedTerm vector (vector top) top) = one := by
    show exp (sub (vector top) (vector top)) = one
    rw [Dedekind.sub_self, exp_zero]
  rw [at_top] at bound
  exact bound

/-! ### The value form -/

/-- `m + log Σᵢ exp (vᵢ − m)` as a value, with `m` the newest variable and the
vector beneath it. `toPositive?` reads the shifted sum as a positive, which it
is at every `m`, so the left arm, which answers `0`, is never taken. A caller
binds the vector and its `shift`, then reads this value, for instance as a
score's weight. -/
def logSumExpAt {context : Ctx} : Val (.real :: .tensor [count] .real :: context) .real :=
  .sumCases (.toPositive shiftedSum) (.real 0)
    (.realAdd (.var (.tail .head)) (.logPositive (.var .head)))

/-- The shifted sum is positive at every center: it is at least its first term. -/
theorem shiftedSumValue_positive [NeZero count] (vector : Shape.Index [count] → Carrier)
    (center : Carrier) : lt zero (shiftedSumValue vector center) := by
  let first : Shape.Index [count] := (⟨0, Nat.pos_of_neZero count⟩, ())
  show lt zero (NNReal.toReal ((Shape.enumerate [count]).foldr
    (fun index total => NNReal.add (shiftedTerm vector center index) total)
    (base.nnrealLiteral 0)))
  rw [show base.nnrealLiteral 0 = NNReal.zero from NNReal.ofRat_zero, listSum_toReal]
  exact Dedekind.lt_of_lt_of_le (exp_positive _)
    (le_listSum (fun index => NNReal.toReal (shiftedTerm vector center index))
      (fun index => (exp_positive _).left) (Shape.mem_enumerate [count] first))

/-- The value form reads `log Σᵢ exp vᵢ` at every center. -/
@[trust_claim] theorem logSumExpAt_eval [NeZero count] {context : Ctx}
    (pure : Pure (logSumExpAt (count := count) (context := context)))
    (center : Carrier) (vector : Shape.Index [count] → Carrier) (rest : Env base context) :
    logSumExpAt.eval base pure (center, vector, rest) = logSumExpValue vector := by
  have guard : ∀ evidence, (Val.toPositive (shiftedSum (count := count) (context := context))).eval
      base evidence (center, vector, rest) =
        .inr ⟨shiftedSumValue vector center, shiftedSumValue_positive vector center⟩ :=
    fun _ => toPositive_of_positive _
  refine (Val.eval_sumCases base (.toPositive shiftedSum) (.real 0)
    (.realAdd (.var (.tail .head)) (.logPositive (.var .head))) pure (center, vector, rest)).trans ?_
  rw [guard]
  exact shift_cancel vector center

/-! ### The law -/

/-- Binding a returned value reads the body at that value. -/
private theorem interpret_ret_bind {context : Ctx} {bound result : Ty} (value : Val context bound)
    (body : Code (bound :: context) .prob result)
    (interpretable : Interpretable (Phrase.bind (Phrase.ret value) body))
    (input : (HigherOrder.environment context).Carrier) :
    interpret (Phrase.bind (Phrase.ret value) body) interpretable input =
      interpret body interpretable.2 (interpret value interpretable.1 input, input) := by
  rw [HigherOrder.interpret_bind_apply]
  exact HigherOrder.Laws.pure_bind .prob _ _

/-- Binding a library call reads the body at the call's value. -/
private theorem interpret_realFn_bind {context : Ctx} {result : Ty} (function : RealFunction)
    (argument : Val context .real) (body : Code (.real :: context) .prob result)
    (interpretable : Interpretable (Phrase.bind (Phrase.realFn function argument) body))
    (input : (HigherOrder.environment context).Carrier) :
    interpret (Phrase.bind (Phrase.realFn function argument) body) interpretable input =
      interpret body interpretable.2
        (realFunction function (interpret argument interpretable.1 input), input) := by
  rw [HigherOrder.interpret_bind_apply]
  exact HigherOrder.Laws.pure_bind .prob _ _

/-- The code's law is the point mass at `log Σᵢ exp vᵢ`, at every nonempty
shape and every vector. -/
@[trust_claim] theorem logSumExp_law [NeZero count] {context : Ctx}
    (vector : Val context (.tensor [count] .real))
    (interpretable : Interpretable (logSumExp count vector))
    (input : (HigherOrder.environment context).Carrier) :
    interpret (logSumExp count vector) interpretable input =
      HigherOrder.Laws.unit .prob (HigherOrder.space .real)
        (logSumExpValue fun index => interpret vector interpretable.1 input index) := by
  let read := interpret vector interpretable.1 input
  refine (interpret_ret_bind vector _ interpretable input).trans ?_
  refine (interpret_ret_bind shift _ interpretable.2 _).trans ?_
  refine (interpret_realFn_bind .log shiftedSum _ interpretable.2.2 _).trans ?_
  exact congrArg (HigherOrder.Laws.unit .prob (HigherOrder.space .real))
    (shift_cancel (fun index => read index) (base.realReduce .max fun index => read index))

/-- The kernel of the code at a pure vector is the point mass at
`log Σᵢ exp vᵢ` of the vector's raw evaluation. -/
@[trust_claim] theorem logSumExp_kernel [NeZero count] {context : Ctx}
    {environment : FirstOrderContext context} {vector : Val context (.tensor [count] .real)}
    (pure : Pure vector)
    (interpretation : HigherOrder.FirstOrderInterpretation environment .real (logSumExp count vector))
    (input : Env base context) :
    interpretation.kernel input =
      Measure.dirac FirstOrder.real.space (logSumExpValue (vector.eval base pure input)) := by
  rw [HigherOrder.FirstOrderInterpretation.kernel_apply, HigherOrder.lawMeasure_eq,
    logSumExp_law, HigherOrder.Laws.embed_unit, Problib.QuasiBorel.SFinite.pure_val,
    Measure.map_dirac]
  have read := HigherOrder.toAtomic_interpret_ofAtomic environment
    (FirstOrder.tensor [count] .real) vector pure interpretation.interpretable.1 input
  exact congrArg (fun tensor => Measure.dirac FirstOrder.real.space (logSumExpValue tensor)) read

end RePPL.Functions
