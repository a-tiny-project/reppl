module

public import RePPL.Inference.SMC.Population.Step
public import RePPL.Inference.SMC.TableFilter
public import RePPL.Inference.Weighted.LogEstimate
public import RePPL.Ch.Surface
import RePPL.Ch.Syntax.EvalSimp
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.SMC.Population.Log

open Ch Ch.Syntax Ch.Syntax.Core Ch.Syntax.Type
open SMC.TableFilter (meanWeight populationMean share)

abbrev Draws (count : Nat) (state : Ty) := ty% (state × LogWeightTy)^[count]
abbrev Scaled (count : Nat) (state : Ty) := ty% ℝ × Draws count state
abbrev Linear (count : Nat) (state : Ty) := ty% (state × ℝ≥0)^[count]

ch def shift over context (w : LogWeightTy) (amount : ℝ) ⊢ LogWeightTy :=
  match w with
  | inl _ => inl ()
  | inr x => inr (x + amount)

ch def times over context (w : LogWeightTy) (factor : ℝ≥0) ⊢ LogWeightTy :=
  match toPositive? (toReal factor) with
  | inl _ => inl ()
  | inr positive => shift w (log positive)

ch def relative over context (w : LogWeightTy) (pivot : ℝ) ⊢ ℝ≥0 :=
  match w with
  | inl _ => 0
  | inr x =>
    let gap := x - pivot
    if gap < -700 then 0 else toNNReal (exp gap : ℝ>0)

def move {context : Ctx} (x : Val context LogWeightTy) (d : Val context (.real .all)) :
    Val context LogWeightTy :=
  ch% (fun (weight : LogWeightTy) (amount : ℝ) => shift weight amount) x d

def rebase {context : Ctx} {count : Nat} {state : Ty} :
    Val (.real .all :: Scaled count state :: context) (Scaled count state) :=
  ch% population, amount ⊢
    (population.1 + amount,
      ⟨i ↦ (population.2[i].1, move population.2[i].2 (-amount))⟩)

ch def pivot over context {count : Nat} [NeZero count] {state : Ty}
    (draws : Draws count state) ⊢ ℝ :=
  let low : ℝ := minimum ⟨(i : Fin [count]) ↦
    match draws[i].2 with
    | inl _ => 0
    | inr x => x⟩
  maximum ⟨(i : Fin [count]) ↦
    match draws[i].2 with
    | inl _ => low
    | inr x => x⟩

ch def increment over context {count : Nat} [NeZero count] {state : Ty}
    (draws : Draws count state) ⊢ ℝ :=
  let p := pivot draws
  let z : ℝ≥0 := mean ⟨(i : Fin [count]) ↦ relative draws[i].2 p⟩
  match toPositive? (toReal z) with
  | inl _ => 0
  | inr positive => p + log positive

ch def normalize over context {count : Nat} [NeZero count] {state : Ty}
    (x : Scaled count state) ⊢ Scaled count state :=
  let amount := increment x.2
  rebase x amount

ch def advance over context {count : Nat} [NeZero count] {state next : Ty}
    (x : Scaled count state) (transitions : Linear count next) ⊢ Scaled count next :=
  let draws : Draws count next := ⟨(i : Fin [count]) ↦
    (transitions[i].1, times x.2[i].2 transitions[i].2)⟩
  normalize (x.1, draws)

ch def linear over context {count : Nat} {state : Ty}
    (x : Scaled count state) ⊢ Linear count state :=
  ⟨(i : Fin [count]) ↦ (x.2[i].1, relative x.2[i].2 0)⟩

ch def forecast over context {count width : Nat} [NeZero count] {state : Ty}
    (x : Scaled count state) (emission : state → ℝ≥0^[width]) ⊢ ℝ≥0^[width] :=
  let rows : (ℝ≥0^[width] × ℝ≥0)^[count] := ⟨(i : Fin [count]) ↦
    (emission x.2[i].1, relative x.2[i].2 0)⟩
  let z := meanWeight rows
  ⟨(y : Fin [width]) ↦ share (populationMean rows (fun (row : ℝ≥0^[width]) => row[y])) z⟩

open Ch.Carrier.Base Weighted.LogEstimate
open Probability.Real.Construction.Dedekind
open Ch.Meaning Ch.Meaning.Space.Types Ch.Meaning.Safe.Meaning
open Probability Probability.QuasiBorel

variable {context : Ctx} {state : Ty} {count : Nat}

@[trust_claim] theorem move_pure {x : Val context LogWeightTy} {d : Val context (.real .all)}
    (px : Pure x) (pd : Pure d) : Pure (move x d) := by
  change (true && x.admitted && d.admitted) = true
  simp [px, pd]

noncomputable def moveValue : LogWeightTy.denote base → selection.Carrier →
    LogWeightTy.denote base
  | .inl (), _ => .inl ()
  | .inr l, d => .inr ⟨add l.val d, trivial⟩

@[trust_claim] theorem move_eval {x : Val context LogWeightTy} {d : Val context (.real .all)}
    (px : Pure x) (pd : Pure d) (input : Env base context) :
    (move x d).eval base (move_pure px pd) input =
      moveValue (x.eval base px input) (d.eval base pd input).val := by
  simp only [move, shift, Phrase.call, Binding.Assignment.substitution,
    Binding.Assignment.get_cons_head, Binding.Assignment.get_cons_tail,
    Binding.Substitution.lift, Phrase.weaken, Binding.Renaming.weaken, phrase_walk, phrase_eval, Var.get, BinaryOp.eval]
  cases x.eval base px input with
  | inl u => cases u; rfl
  | inr l => rfl

@[trust_claim] theorem move_cancel (x : LogWeightTy.denote base) (d : selection.Carrier) :
    moveValue (moveValue x (neg d)) d = x := by
  cases x with
  | inl u => cases u; rfl
  | inr l =>
    apply congrArg Sum.inr
    apply Subtype.ext
    exact sub_add_cancel l.val d

def encodeWith {c : Ctx} (offset : Val (Linear count state :: c) (.real .all)) :
    Val (Linear count state :: c) (Scaled count state) :=
  ch% samples ⊢
    let base := offset
    (base, ⟨i ↦ (samples[i].1, move (Code.logOfNonneg samples[i].2) (-base))⟩)

def decode (population : Val context (Scaled count state)) : Val context (Linear count state) :=
  ch%
    let scaled := population
    ⟨i ↦ (scaled.2[i].1, Code.expOfLog (move scaled.2[i].2 scaled.1))⟩

variable {offset : Val (Linear count state :: context) (.real .all)}

private theorem totalProduct (a b : Ty) :
    (Ty.product a b).total = (a.total && b.total) := rfl

private theorem totalTensor (shape : Shape) (a : Ty) :
    (Ty.tensor shape a).total = a.total := rfl

@[trust_claim] theorem encodeWith_pure (total : state.total = true)
    (pure : Pure offset) : Pure (encodeWith offset) := by
  change (_ && offset.admitted) = true
  simp only [Bool.and_eq_true, pure, and_true]
  simp only [Phrase.admitted, move, Code.logOfNonneg, Linear,
    totalProduct, totalTensor, total, shift]
  rfl

@[trust_claim] theorem decode_pure (total : state.total = true)
    {x : Val context (Scaled count state)} (pure : Pure x) : Pure (decode x) := by
  change (_ && x.admitted) = true
  simp only [Bool.and_eq_true, pure, and_true]
  simp only [Phrase.admitted, move, Code.expOfLog,
    totalProduct, totalTensor, total, shift]
  rfl

@[trust_claim] theorem encodeWith_eval (total : state.total = true)
    (pure : Pure offset) (input : Env base (Linear count state :: context)) :
    (encodeWith offset).eval base (encodeWith_pure total pure) input =
      (offset.eval base pure input, fun i => ((input.1 i).1,
        moveValue (encodeLog (input.1 i).2) (neg (offset.eval base pure input).val))) := by
  simp only [encodeWith, phrase_eval, Var.get, Ty.share]
  refine Prod.ext rfl ?_
  funext i
  refine Prod.ext rfl ?_
  dsimp only
  erw [move_eval, logOfNonneg_eval]
  case weightPure | px =>
    simp only [Core.Pure, Phrase.admitted, Code.logOfNonneg, Linear, totalTensor, totalProduct, total]
    rfl
  case pd => rfl
  simp only [phrase_eval, Var.get, UnaryOp.eval]
  try rfl

@[trust_claim] theorem decode_eval (total : state.total = true)
    {x : Val context (Scaled count state)} (pure : Pure x) (input : Env base context) :
    (decode x).eval base (decode_pure total pure) input =
      fun i => ((x.eval base pure input).2 i |>.1,
        decodeLog (moveValue ((x.eval base pure input).2 i).2 (x.eval base pure input).1.val)) := by
  simp only [decode, phrase_eval, Var.get, Ty.share]
  funext i
  refine Prod.ext rfl ?_
  dsimp only
  erw [expOfLog_eval, move_eval]
  case px | pd | valuePure =>
    simp only [Core.Pure, Phrase.admitted, move, shift, totalTensor, totalProduct, total]
    rfl
  simp only [phrase_eval, Var.get]

@[trust_claim] theorem roundTrip_eval (total : state.total = true)
    (pure : Pure offset) (input : Env base (Linear count state :: context)) :
    (decode (encodeWith offset)).eval base
        (decode_pure total (encodeWith_pure total pure)) input = input.1 := by
  rw [decode_eval total (encodeWith_pure total pure), encodeWith_eval total pure]
  simp only [move_cancel, decodeLog_encodeLog]
  rfl

@[trust_claim] theorem roundTrip_meaning (env : Carrier.Space.FirstOrderContext context)
    (result : FirstOrder state) (pure : Pure offset)
    (safe : Safe (decode (encodeWith offset)) Measure.Set.univ)
    (input : (environment (Linear count state :: context)).Carrier) :
    meaning (decode (encodeWith offset)) safe input = input.1 := by
  let pop : FirstOrder (Linear count state) :=
    .tensor [count] (.product result (.real .nonneg))
  rw [← Space.Comparison.ofAtomic_toAtomic pop (meaning _ safe input),
    Safe.FirstOrder.toAtomic_meaning (.cons pop env) pop _
      (decode_pure result.total (encodeWith_pure result.total pure)) safe,
    roundTrip_eval result.total pure]
  exact Space.Comparison.ofAtomic_toAtomic pop input.1

@[macro_inline, trust_claim] def stepAt [NeZero count]
    {X : Core.Law.QSpace} (encode : Hom X (environment context))
    (env : Carrier.Space.FirstOrderContext context) (result : FirstOrder state)
    (pure : Pure offset) :
    Step.StepAnswer encode count count
      (Phrase.ret (.var .head) : Code (state :: context) .prob state) :=
  let safe := Safe.of_pure (decode_pure result.total (encodeWith_pure result.total pure))
    Measure.Set.univ
  Step.ofSquare (step := .ret (decode (encodeWith offset))) (Safe.ret (Safe.var .head))
    (Safe.ret safe) fun x draws => by
      unfold Ch.Meaning.Square.Commutes
      rw [Step.sectionLaw_stay]
      change _ = SFinite.bind (Space.Monad.Laws.embed .prob _
        (meaning (.ret (decode (encodeWith offset))) (Safe.ret safe) (draws, encode x)))
        (Law.laneEmpirical count state)
      rw [MCMC.Invariant.Bind.ret_law safe, roundTrip_meaning env result pure]
      exact (SFinite.bind_unit _).trans (SFinite.pure_bind _ _).symm

def logMean {count : Nat} [NeZero count] {state : Ty} {context : Ctx} :
    Val (Linear count state :: context) (.real .all) :=
  ch% samples ⊢
    let draws : Draws count Unit := ⟨i ↦ ((), Code.logOfNonneg samples[i].2)⟩
    increment draws

@[trust_claim] theorem logMean_pure [NeZero count] (total : state.total = true) :
    Pure (logMean (count := count) (state := state) (context := context)) := by
  change (true && (true && _)) = true
  simp only [Code.logOfNonneg, Phrase.admitted, Linear, totalTensor, totalProduct, total]
  rfl

@[macro_inline, trust_claim] def normalizedAt (count : Nat) [NeZero count]
    {X : Core.Law.QSpace} (encode : Hom X (environment context))
    (env : Carrier.Space.FirstOrderContext context) (result : FirstOrder state) :
    Step.StepAnswer encode count count
      (Phrase.ret (.var .head) : Code (state :: context) .prob state) :=
  stepAt encode env result (logMean_pure result.total)

@[trust_claim] theorem rebase_pure (total : state.total = true) :
    Pure (rebase (count := count) (state := state) (context := context)) := by
  simp only [Core.Pure, rebase, Phrase.admitted, move, shift, Scaled, Draws, totalTensor,
    totalProduct, total]
  rfl

@[trust_claim] theorem rebase_eval (total : state.total = true)
    (input : Env base (.real .all :: Scaled count state :: context)) :
    (rebase (count := count) (state := state) (context := context)).eval base
        (rebase_pure total) input =
      ((⟨add input.2.1.1.val input.1.val, trivial⟩ : (Ty.real .all).denote base),
        fun i => ((input.2.1.2 i).1,
          moveValue (input.2.1.2 i).2 (neg input.1.val))) := by
  simp only [rebase, phrase_eval, Var.get, BinaryOp.eval]
  refine Prod.ext rfl ?_
  funext i
  refine Prod.ext rfl ?_
  dsimp only
  erw [move_eval]
  case px =>
    simp only [Core.Pure, Phrase.admitted, totalTensor, totalProduct, total]
    rfl
  case pd => rfl
  simp only [phrase_eval, Var.get, UnaryOp.eval]
  try rfl

@[trust_claim] theorem move_rebase (x : LogWeightTy.denote base) (d z : selection.Carrier) :
    moveValue (moveValue x (neg d)) (add z d) = moveValue x z := by
  cases x with
  | inl u => cases u; rfl
  | inr l =>
    apply congrArg Sum.inr
    apply Subtype.ext
    rw [add_comm z d]
    exact add_neg_add_cancel l.val d z

@[trust_claim] theorem decode_rebase (total : state.total = true)
    (input : Env base (.real .all :: Scaled count state :: context)) :
    (decode (rebase (count := count) (state := state) (context := context))).eval base
        (decode_pure total (rebase_pure total)) input =
      fun i => ((input.2.1.2 i).1, decodeLog (moveValue (input.2.1.2 i).2 input.2.1.1.val)) := by
  rw [decode_eval total (rebase_pure total), rebase_eval total]
  simp only [move_rebase]

end RePPL.Inference.SMC.Population.Log
