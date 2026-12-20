module
import RePPL.Ch.Meaning.Safe.TacticAttr
import RePPL.Ch.Syntax.Type.WalkSimp
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Distributions.Categorical.Code
public import RePPL.Ch.Surface.Derived.IndexFoldLaw
public import RePPL.Ch.Meaning.FirstOrder.Values
public import RePPL.Ch.Meaning.Safe.Meaning
public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Ch.Meaning.Safe.Relation
public import RePPL.Ch.Carrier.Uniform
public import Probability.Inference.Resampling.Ancestors
meta import Trust.Claim
meta import RePPL.Ch.Meaning.Safe.TacticAttr

@[expose] public section

/-! # The law of the categorical code

The code's meaning is the categorical primitive's law at its weights
(`code_law`), and each canonical kernel reading observes that law (`code_kernel`).
Lane `i` has probability `laneMass`. The prefix fold computes `pickLane` against
cumulative weights and agrees pointwise with the explicit scan (`counted_scan`).
Dividing by the total makes it the interval pick
`categoricalIndex` (`pickLane_scale`), whose uniform pushforward is the
categorical law (`map_categoricalIndex`).
-/

set_option autoImplicit false

namespace RePPL.Distributions.Categorical.Law

open Probability.Measure Probability.Measure.Real Probability.Real Probability.Real.Construction
open Probability.Analysis Probability.Inference
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Lanes RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space
open Meaning.Space.Primitive (categoricalValue categoricalValue_toGiry
  uniformLaw)

/-! ### The weights the draw reads -/

section Lanes

variable (count : Nat) [NeZero count]

/-- The weights the draw reads: its own at positive total, and one per lane at
total zero. -/
@[trust_claim] noncomputable def laneWeights (weights : Shape.Index [count] → NNReal) :
    Shape.Index [count] → NNReal := by
  classical
  exact if laneTotal count weights = NNReal.zero then fun _ => NNReal.one else weights

/-- The draw is the categorical law of the weights it reads. -/
@[trust_claim] theorem laneDraw_categorical (weights : Shape.Index [count] → NNReal) :
    laneDraw count weights = categorical (indexLanes count).list (laneWeights count weights) := by
  unfold laneWeights
  split
  · exact laneDraw_zero count weights ‹_›
  · exact laneDraw_positive count weights ‹_›

/-- The probability of a lane: its share of the weights the draw reads, which is
`w_i / Σ w` at positive total and `1 / count` at total zero. -/
@[trust_claim] noncomputable def laneMass (weights : Shape.Index [count] → NNReal)
    (lane : Shape.Index [count]) : ENNReal :=
  categoricalShare (indexLanes count).list (laneWeights count weights) lane

/-- The draw's mass at a lane is the draw's measure of that lane. -/
@[trust_claim] theorem laneMass_eq (weights : Shape.Index [count] → NNReal)
    (lane : Shape.Index [count]) :
    laneMass count weights lane = laneDraw count weights (fun other => other = lane) := by
  rw [laneDraw_categorical, categorical_apply_category (indexLanes count).enumeration]
  rfl

/-- The weights the draw reads have positive total. -/
theorem laneWeights_total (weights : Shape.Index [count] → NNReal) :
    laneTotal count (laneWeights count weights) ≠ NNReal.zero := by
  unfold laneWeights
  split
  · show NNReal.additiveLaws.listSum ((indexLanes count).list.map fun _ => NNReal.one) ≠ _
    cases listed : (indexLanes count).list with
    | nil => exact absurd listed (indexLanes count).nonempty
    | cons _ _ =>
        intro total
        exact NNReal.one_ne_zero (NNReal.add_eq_zero_iff.mp total).1
  · assumption

/-- Church's sum of the weights is the lanes' total. -/
@[trust_claim] theorem reduce_laneTotal (weights : Shape.Index [count] → NNReal) :
    base.reduce (shape := [count]) .sum (.real .nonneg (by decide)) weights =
      laneTotal count weights := by
  show Shape.fold NNReal.add ((NNReal.ofRat 0 (by decide))) weights = _
  rw [show (NNReal.ofRat 0 (by decide)) = NNReal.zero from NNReal.ofRat_zero]
  exact Shape.fold_eq_listSum NNReal.additiveLaws weights

/-- The comparison `0 < W` is false at zero total weight. -/
@[trust_claim] theorem laneTotal_test_zero (weights : Shape.Index [count] → NNReal)
    (zero : laneTotal count weights = NNReal.zero) :
    base.lt (base.rat 0) (laneTotal count weights).val = false := by
  show boolIndicator (fun value => Dedekind.lt value (NNReal.toReal (laneTotal count weights)))
      (Dedekind.selection.ofRat 0) = false
  simp only [boolIndicator, decide_eq_false_iff_not]
  rw [zero, NNReal.toReal_zero, Dedekind.ofRat_zero]
  exact Dedekind.lt_irrefl _

/-- The comparison `0 < W` is true at positive total weight. -/
@[trust_claim] theorem laneTotal_test_positive (weights : Shape.Index [count] → NNReal)
    (positive : laneTotal count weights ≠ NNReal.zero) :
    base.lt (base.rat 0) (laneTotal count weights).val = true := by
  show boolIndicator (fun value => Dedekind.lt value (NNReal.toReal (laneTotal count weights)))
      (Dedekind.selection.ofRat 0) = true
  simp only [boolIndicator, decide_eq_true_eq]
  rw [Dedekind.ofRat_zero, ← NNReal.toReal_zero]
  exact (NNReal.zero_lt_iff_ne_zero _).mpr positive

end Lanes

/-! ### The uniform draw through the interval pick -/

/-- Comparing `u * W` with cumulative weights picks the lane that comparing `u`
with cumulative shares `w / W` picks. -/
theorem pickLane_scale {ι : Type} (weights : ι → NNReal) {total : NNReal}
    (positive : total ≠ NNReal.zero) (point : Carrier) (fallback : ι) :
    ∀ (offset : NNReal) (list : List ι),
      pickLane weights NNReal.toReal (Dedekind.mul point (NNReal.toReal total)) offset list
          fallback =
        pickLane (fun lane => NNReal.div (weights lane) total) NNReal.toReal point
          (NNReal.div offset total) list fallback
  | _, [] => rfl
  | _, [_] => rfl
  | offset, lane :: next :: rest => by
      have sum : NNReal.add (NNReal.div offset total) (NNReal.div (weights lane) total) =
          NNReal.div (NNReal.add offset (weights lane)) total := by
        apply NNReal.ext
        rw [NNReal.toReal_add, NNReal.toReal_div, NNReal.toReal_div, NNReal.toReal_div,
          NNReal.toReal_add, Dedekind.add_div]
      have totalPositive : Dedekind.lt Dedekind.zero (NNReal.toReal total) := by
        rw [← NNReal.toReal_zero]
        exact (NNReal.zero_lt_iff_ne_zero _).mpr positive
      have scaled : Dedekind.lt (Dedekind.mul point (NNReal.toReal total))
            (NNReal.toReal (NNReal.add offset (weights lane))) ↔
          Dedekind.lt point
            (NNReal.toReal (NNReal.div (NNReal.add offset (weights lane)) total)) := by
        have reflected := Dedekind.mul_lt_mul_left_iff (left := point)
          (right := Dedekind.div (NNReal.toReal (NNReal.add offset (weights lane)))
            (NNReal.toReal total))
          totalPositive
        rw [Dedekind.mul_div_cancel _ (NNReal.toReal_ne_zero positive),
          Dedekind.mul_comm] at reflected
        rw [NNReal.toReal_div]
        exact reflected
      simp only [pickLane]
      rw [sum]
      by_cases below : Dedekind.lt (Dedekind.mul point (NNReal.toReal total))
          (NNReal.toReal (NNReal.add offset (weights lane)))
      · rw [ite_eq_left below, ite_eq_left (scaled.mp below)]
      · rw [ite_eq_right below, ite_eq_right fun above => below (scaled.mpr above)]
        exact pickLane_scale weights positive point fallback _ (next :: rest)

/-! ### The decoder's meaning -/

variable {count : Nat} [NeZero count]

private theorem realLt_of_lt {left right : Carrier} (below : Dedekind.lt left right) :
    base.lt left right = true := by
  show boolIndicator (fun value => Dedekind.lt value right) left = true
  simp only [boolIndicator, decide_eq_true_eq]
  exact below

private theorem realLt_of_not_lt {left right : Carrier} (above : ¬Dedekind.lt left right) :
    base.lt left right = false := by
  show boolIndicator (fun value => Dedekind.lt value right) left = false
  simp only [boolIndicator, decide_eq_false_iff_not]
  exact above

/-- One turn on the cumulative weight and the selection: the weight is added,
a selection is kept, and a scan with none selects the lane when the threshold
lies below the new cumulative weight. -/
noncomputable def turned {ι : Type} (weights : ι → NNReal) (threshold : Carrier) (lane : ι)
    (scan : NNReal × Bool × ι) : NNReal × Bool × ι :=
  (NNReal.add scan.1 (weights lane), bif scan.2.1 then scan.2 else
    bif base.lt threshold (NNReal.toReal (NNReal.add scan.1 (weights lane))) then
      (true, lane) else scan.2)

/-- Turns after a selection keep it. -/
private theorem turned_kept {ι : Type} (weights : ι → NNReal) (threshold : Carrier) (chosen : ι) :
    ∀ (tested : List ι) (cumulative : NNReal),
      (tested.foldl (fun scan lane => turned weights threshold lane scan)
          (cumulative, true, chosen)).2 = (true, chosen)
  | [], _ => rfl
  | lane :: rest, cumulative =>
      turned_kept weights threshold chosen rest (NNReal.add cumulative (weights lane))

/-- The turns of the tested lanes, in order, answer what `pickLane` picks from
those lanes and the last: the first selected, and the last when none is. -/
private theorem pickLane_turns {ι : Type} (weights : ι → NNReal) (threshold : Carrier)
    (last fallback : ι) :
    ∀ (tested : List ι) (cumulative : NNReal),
      (tested.foldl (fun scan lane => turned weights threshold lane scan)
          (cumulative, false, last)).2.2 =
        pickLane weights NNReal.toReal threshold cumulative (tested ++ [last]) fallback
  | [], _ => rfl
  | lane :: rest, cumulative => by
      obtain ⟨next, more, shape⟩ : ∃ next more, rest ++ [last] = next :: more := by
        cases rest with
        | nil => exact ⟨last, [], rfl⟩
        | cons next more => exact ⟨next, more ++ [last], rfl⟩
      have step : (lane :: rest).foldl (fun scan lane => turned weights threshold lane scan)
            (cumulative, false, last) =
          rest.foldl (fun scan lane => turned weights threshold lane scan)
            (turned weights threshold lane (cumulative, false, last)) := rfl
      rw [step, List.cons_append, shape, pickLane, ← shape]
      by_cases below : Dedekind.lt threshold (NNReal.toReal (NNReal.add cumulative (weights lane)))
      · have selected : turned weights threshold lane (cumulative, false, last) =
            (NNReal.add cumulative (weights lane), true, lane) := by
          simp only [turned, realLt_of_lt below, Bool.cond_true, Bool.cond_false]
        rw [selected, ite_eq_left below, turned_kept]
      · have missed : turned weights threshold lane (cumulative, false, last) =
            (NNReal.add cumulative (weights lane), false, last) := by
          simp only [turned, realLt_of_not_lt below, Bool.cond_false]
        rw [missed, ite_eq_right below]
        exact pickLane_turns weights threshold last fallback rest _

/-! ### The law -/

/-- A probability bind against Dirac laws reads as the pushforward. -/
theorem toGiry_bind_unit {α β : Type} {source : Space α} {target : Space β}
    (first : StandardBorel source) (second : StandardBorel target)
    (law : Probability.QuasiBorel.Probability.Law
      (Probability.QuasiBorel.Space.ofMeasurable borel source))
    (function : Probability.QuasiBorel.Hom (Probability.QuasiBorel.Space.ofMeasurable borel source)
      (Probability.QuasiBorel.Space.ofMeasurable borel target)) :
    Probability.QuasiBorel.Probability.StandardBorel.toGiry second
        (Probability.QuasiBorel.Probability.bind law
          (Probability.QuasiBorel.Hom.comp (Probability.QuasiBorel.Probability.unit _) function)) =
      Giry.map function (Probability.QuasiBorel.Hom.measurable_of_standardBorel_real first function)
        (Probability.QuasiBorel.Probability.StandardBorel.toGiry first law) := by
  rw [Probability.QuasiBorel.Probability.StandardBorel.toGiry_bind first second]
  have pure : ∀ point,
      Probability.QuasiBorel.Probability.StandardBorel.toGiry second
          (Probability.QuasiBorel.Probability.pure _ (function point)) =
        Giry.pure target (function point) := fun point => by
    rw [← Probability.QuasiBorel.Probability.StandardBorel.ofGiry_pure second,
      Probability.QuasiBorel.Probability.StandardBorel.toGiry_ofGiry]
  show Giry.bind _
      (fun point =>
        Probability.QuasiBorel.Probability.StandardBorel.toGiry second
          (Probability.QuasiBorel.Probability.pure _ (function point)))
      _ = _
  simp only [pure]
  exact Giry.bind_pure_comp _ _ _

/-- A pushforward of the uniform law along equal maps is one law. -/
private theorem map_congr {β : Type} {target : Space β} {first second : UnitInterval → β}
    (firstMeasurable : MeasurableMap unitBorel target first)
    (secondMeasurable : MeasurableMap unitBorel target second) (same : first = second) :
    uniform01.map first firstMeasurable = uniform01.map second secondMeasurable := by
  subst same
  rfl

/-- The categorical law gives the categories of weight zero no mass, at any
total. -/
theorem categorical_zero {ι : Type} (categories : List ι) (weights : ι → NNReal) :
    (categorical categories weights).AE fun category => weights category ≠ NNReal.zero := by
  show categorical categories weights _ = ENNReal.zero
  rw [categorical_apply]
  refine ENNReal.additiveLaws.listSum_map_eq_zero categories _ fun category _ => ?_
  by_cases zero : weights category = NNReal.zero
  · show ENNReal.mul (ENNReal.finite (NNReal.div (weights category) _)) _ = ENNReal.zero
    rw [zero, NNReal.zero_div]
    exact ENNReal.zero_mul _
  · show ENNReal.mul _ (Measure.dirac _ category _) = ENNReal.zero
    rw [Measure.dirac_apply_of_not_mem _ category (Space.discrete_measurable _) fun fails =>
      fails zero]
    exact ENNReal.mul_zero _

/-! ### The law on the new core -/

open Meaning (Safe)
open Meaning.Safe.Meaning (meaning)

omit [NeZero count] in
theorem turns_pure {context : Ctx} (last : Shape.Index [count]) :
    ∀ tested : List (Shape.Index [count]), Pure (Code.turns (context := context) last tested)
  | [] => rfl
  | lane :: earlier => by
      show (Phrase.admitted (Phrase.lam (Code.turn (context := context) lane)) &&
          Phrase.admitted (Code.turns (context := context) last earlier)) = true
      rw [turns_pure last earlier]
      rfl

omit [NeZero count] in
theorem scan_pure {context : Ctx} :
    ∀ (lanes : List (Shape.Index [count])) (fallback : Shape.Index [count]),
      Pure (Code.scan (context := context) lanes fallback)
  | [], _ => rfl
  | lane :: rest, _ => by
      show (_ && (_ && (_ && (_ && Phrase.admitted (Code.turns (context := context)
          ((lane :: rest).getLast (List.cons_ne_nil _ _)) (lane :: rest).dropLast.reverse))))) =
        true
      rw [turns_pure]
      rfl

theorem decoder_pure {context : Ctx} :
    Pure (Code.decoder (count := count) (context := context)) := by
  rfl

omit [NeZero count] in
private theorem turns_eval {context : Ctx} (last : Shape.Index [count]) :
    ∀ (tested : List (Shape.Index [count])) (weights : Shape.Index [count] → NNReal)
      (threshold : NNReal) (cumulative : NNReal) (input : Env base context),
      (Code.turns (context := context) last tested).eval base (turns_pure _ _)
          (((weights, threshold), cumulative), input) =
        (((weights, threshold),
            (tested.foldr (turned weights threshold.toReal) (cumulative, false, last)).1),
          (tested.foldr (turned weights threshold.toReal) (cumulative, false, last)).2)
  | [], _, _, _, _ => by simp only [Code.turns, phrase_eval, Var.get] <;> rfl
  | lane :: earlier, weights, threshold, cumulative, input => by
      simp only [Code.turns, phrase_eval]
      rw [turns_eval]
      simp only [Code.turn, Code.turnWith, ↓Val.eval_ite, phrase_eval, Var.get,
        BinaryOp.eval, Ty.share, List.foldr_cons, turned, cond, LiteralForm.denote]
      generalize (List.foldr (turned weights threshold.toReal) (cumulative, false, last) earlier) = previous
      rcases previous with ⟨running, selected, chosen⟩
      cases selected <;> rfl

omit [NeZero count] in
private theorem scan_eval {context : Ctx} :
    ∀ (lanes : List (Shape.Index [count])) (fallback : Shape.Index [count])
      (weights : Shape.Index [count] → NNReal) (threshold : NNReal) (cumulative : NNReal)
      (input : Env base context),
      (Code.scan (context := context) lanes fallback).eval base (scan_pure _ _)
          (((weights, threshold), cumulative), input) =
        pickLane weights NNReal.toReal threshold.toReal cumulative lanes fallback
  | [], _, _, _, _, _ => by simp only [Code.scan, phrase_eval] <;> rfl
  | lane :: rest, fallback, weights, threshold, cumulative, input => by
      simp only [Code.scan, phrase_eval]
      rw [turns_eval, List.foldr_reverse]
      exact (pickLane_turns _ threshold.toReal _ fallback _ cumulative).trans
        (by rw [List.dropLast_concat_getLast])

open Surface.Derived.IndexFold

private theorem before_last :
    indices (count - 1) (Nat.sub_le count 1) ++ [Code.lastLane] = Shape.enumerate [count] := by
  cases count with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n =>
      have order : Shape.enumerate [n + 1] =
          (List.finRange (n + 1)).map fun i => (i, ()) := List.map_eq_flatMap.symm
      rw [order, List.finRange_succ_last, List.map_append, List.map_map]
      rfl

omit [NeZero count] in
private theorem advance_eval {context : Ctx}
    (weights : Shape.Index [count] → NNReal) (threshold : NNReal)
    (input : Env base context) (lane : Shape.Index [count])
    (progress : NNReal × Bool × Shape.Index [count]) :
    (Code.advance (count := count) (context := context)).eval base rfl
        (lane, progress, threshold, weights, input) =
      turned weights threshold.toReal lane progress := by
  rcases progress with ⟨running, selected, chosen⟩
  simp only [Code.advance, ↓Val.eval_ite, phrase_eval, Var.get, BinaryOp.eval, Ty.share,
    turned, cond, LiteralForm.denote]
  cases selected <;> rfl

private theorem counted_eval {context : Ctx}
    (weights : Shape.Index [count] → NNReal) (threshold cumulative : NNReal)
    (input : Env base context) :
    (Code.counted (count := count) (context := context)).eval base rfl
        (((weights, threshold), cumulative), input) =
      pickLane weights NNReal.toReal threshold.toReal cumulative
        (Shape.enumerate [count]) Code.firstLane := by
  simp only [Code.counted, phrase_eval, Var.get, Ty.share]
  rw [Val.eval_foldlPrefix base _ _ (stepPure := rfl) (initialPure := rfl)]
  simp only [advance_eval, Code.initial, phrase_eval, Var.get, LiteralForm.denote]
  exact (pickLane_turns weights threshold.toReal Code.lastLane Code.firstLane _ cumulative).trans
    (by rw [before_last])

@[trust_claim] theorem counted_scan {context : Ctx}
    (weights : Shape.Index [count] → NNReal) (threshold cumulative : NNReal)
    (input : Env base context) :
    (Code.counted (count := count) (context := context)).eval base rfl
        (((weights, threshold), cumulative), input) =
      (Code.scan (context := context) (Shape.enumerate [count]) Code.firstLane).eval base
        (scan_pure _ _) (((weights, threshold), cumulative), input) := by
  exact (counted_eval weights threshold cumulative input).trans
    (scan_eval _ _ weights threshold cumulative input).symm

private theorem effective_eval {context : Ctx} (point : UnitInterval)
    (weights : Shape.Index [count] → NNReal) (input : Env base context)
    (lane : Shape.Index [count]) :
    (Code.effective (.var (.tail .head)) : Val
          ((.real .unitInterval) :: .tensor [count] (.real .nonneg) :: context) _).eval
        base rfl (point, (weights, input)) lane = laneWeights count weights lane := by
  simp only [Code.effective, Code.positiveTotal, phrase_eval, BinaryOp.eval, Var.get, LiteralForm.denote]
  rw [reduce_laneTotal]
  unfold laneWeights
  split
  · rw [laneTotal_test_zero count _ ‹_›]
    exact NNReal.ofRat_one
  · rw [laneTotal_test_positive count _ ‹_›]

private theorem decoder_eval {context : Ctx} (point : UnitInterval)
    (weights : Shape.Index [count] → NNReal) (input : Env base context) :
    (Code.decoder (count := count) (context := context)).eval base decoder_pure
        (point, (weights, input)) =
      categoricalIndex (indexLanes count) (weightDraws count (laneWeights count weights))
        Code.firstLane point := by
  let read :=
    (Code.effective (.var (.tail .head)) : Val
        ((.real .unitInterval) :: .tensor [count] (.real .nonneg) :: context) _).eval
      base rfl (point, (weights, input))
  have reads : read = laneWeights count weights := funext (effective_eval point weights input)
  simp only [Code.decoder, Code.start, phrase_eval, Var.get, Ty.share, counted_eval]
  change pickLane read NNReal.toReal
    (NNReal.toReal (NNReal.mul ⟨point.val, point.property.1⟩
      (base.reduce .sum (.real .nonneg (by decide)) read)))
    (NNReal.ofRat 0 (by decide)) _ _ = _
  rw [reads, reduce_laneTotal, NNReal.toReal_mul,
    show NNReal.toReal ⟨point.val, point.property.1⟩ = point.val from rfl,
    show (NNReal.ofRat 0
        (by decide)) = NNReal.zero from NNReal.ofRat_zero,
    pickLane_scale _ (laneWeights_total count _) point.val Code.firstLane NNReal.zero,
    NNReal.zero_div]
  rfl

private theorem decoder_rename {source target : Ctx} (rename : Renaming source target) :
    (Code.decoder (count := count) (context := source)).rename
        (Renaming.lift (Renaming.lift rename)) =
      Code.decoder (count := count) (context := target) := by
  rw [← Phrase.subst_ofRenaming, ← Substitution.lift_ofRenaming, ← Substitution.lift_ofRenaming]
  exact Code.decoder_subst _

theorem decoder_safeOn {context : Ctx}
    (region : Safe.Region ((.real .unitInterval) :: .tensor [count] (.real .nonneg) :: context)) :
    Safe (Code.decoder (count := count) (context := context)) region :=
  Safe.of_pure decoder_pure region

theorem decoder_safe {context : Ctx} :
    Safe (Code.decoder (count := count) (context := context)) Probability.Measure.Set.univ :=
  decoder_safeOn _

/-- The decoder reads the interval pick of the weights the draw reads. -/
theorem meaning_decoder {context : Ctx}
    (point : (Meaning.Space.Types.space (.real .unitInterval)).Carrier)
    (weights : (Meaning.Space.Types.space (.tensor [count] (.real .nonneg))).Carrier)
    (input : (Meaning.Space.Types.environment context).Carrier) :
    meaning Code.decoder decoder_safe (point, (weights, input)) =
      categoricalIndex (indexLanes count)
        (weightDraws count (laneWeights count fun index => weights index)) Code.firstLane
        point := by
  let empty : Renaming [] context := fun boundVar => nomatch boundVar
  let rename : Renaming [.real .unitInterval, .tensor [count] (.real .nonneg)]
      ((.real .unitInterval) :: .tensor [count] (.real .nonneg) :: context) :=
    Renaming.lift (Renaming.lift empty)
  have renamed :=
    Safe.Meaning.rename_at (Code.decoder (count := count) (context := [])) decoder_safe rename
      (Safe.rename _ rename decoder_safe) (point, (weights, input)) (point, (weights, ())) (by
        intro ty boundVar
        cases boundVar with
        | head => rfl
        | tail boundVar =>
            cases boundVar with
            | head => rfl
            | tail impossible => nomatch impossible)
  have transported :
      ∀ (phrase : Val ((.real .unitInterval) :: .tensor [count] (.real .nonneg) :: context)
        (.index [count]))
          (same : phrase = Code.decoder) (safe : Safe phrase Probability.Measure.Set.univ),
          meaning phrase safe (point, (weights, input)) =
            meaning Code.decoder decoder_safe (point, (weights, input)) := by
    intro phrase same safe
    cases same
    rfl
  have renamedAt := (transported _ (decoder_rename empty) _).symm.trans renamed
  have raw := Safe.Relation.meaningOn_related (Code.decoder (count := count) (context := []))
    decoder_pure _ decoder_safe ⟨(point, (weights, ())), trivial⟩
    (point, ((fun lane => weights lane), ())) ⟨rfl, ⟨(fun _ => rfl), trivial⟩⟩
  exact renamedAt.trans
    (((Safe.Meaning.meaningOn_eq_meaning _ decoder_safe _ _).symm.trans raw).trans
      (decoder_eval (context := []) point (fun lane => weights lane) ()))

theorem uniform_safe {context : Ctx} :
    Safe (Uniform (context := context)) Probability.Measure.Set.univ :=
  Safe.prim .uniform Safe.argsNil

theorem drawn_safe {context : Ctx} :
    Safe (Phrase.bind Uniform (Phrase.ret (Code.decoder (count := count) (context := context))))
      Probability.Measure.Set.univ :=
  Safe.Meaning.bind_safe Uniform (Phrase.ret Code.decoder) uniform_safe
    (Safe.ret (decoder_safeOn _))

/-- The code is safe wherever its weights are: its decoder is pure, and its one
draw is the uniform. -/
@[trust_claim, safe_rule] theorem code_safe {context : Ctx}
    {weights : Val context (.tensor [count] (.real .nonneg))} {region : Safe.Region context}
    (weightsSafe : Safe weights region) : Safe (Code.code count weights) region :=
  Safe.Meaning.bind_safe (Phrase.ret weights) (Phrase.bind Uniform (Phrase.ret Code.decoder))
    (Safe.ret weightsSafe)
    (Safe.Meaning.bind_safe Uniform (Phrase.ret Code.decoder) (Safe.prim .uniform Safe.argsNil)
      (Safe.ret (decoder_safeOn _)))

/-- The code's meaning at its weights is the categorical primitive's law
there: categorical in the weights at positive total, and uniform over the lanes
at total zero.

For the positive lane count `count`, `weights` is a tensor-valued expression
of nonnegative reals and `input` supplies values for its free-variable context.
`weightsSafe` and `safe` require the weights and the constructed categorical
program to have their semantic interpretations at every environment
(`Set.univ`). The latter safety premise can be obtained from the former by
`code_safe`.

`meaning` is the higher-order interpretation in quasi-Borel spaces, which
support probability laws over values including functions. `categoricalValue`
is the categorical probability law on the finite tensor indices at the
interpreted weights: lane weight divided by total when positive, and
`1 / count` when the total is zero. The equality is between these mathematical
laws. It does not establish correspondence with native floating-point
execution or finite pseudorandom uniform draws. -/
@[trust_claim] theorem code_law {context : Ctx}
    (weights : Val context (.tensor [count] (.real .nonneg)))
    (weightsSafe : Safe weights Probability.Measure.Set.univ)
    (safe : Safe (Code.code count weights) Probability.Measure.Set.univ)
    (input : (Meaning.Space.Types.environment context).Carrier) :
    meaning (Code.code count weights) safe input =
      categoricalValue count (meaning weights weightsSafe input) := by
  have outer : meaning (Code.code count weights) safe input =
      Probability.QuasiBorel.Probability.bind uniformLaw
        (Probability.QuasiBorel.Hom.comp (Probability.QuasiBorel.Probability.unit _)
          (Probability.QuasiBorel.Hom.comp (meaning Code.decoder decoder_safe)
            (Probability.QuasiBorel.Space.pair (Probability.QuasiBorel.Hom.identity _)
              (Probability.QuasiBorel.Hom.constant _ _
                (meaning weights weightsSafe input, input))))) := by
    refine (Safe.Meaning.bind_apply_everywhere (Phrase.ret weights)
        (Phrase.bind Uniform (Phrase.ret (Code.decoder (count := count) (context := context)))) safe
        (Safe.ret weightsSafe) drawn_safe input).trans
      ?_
    rw [Meaning.Space.Monad.Laws.sequence_apply, Safe.Rules.ret_everywhere_of weights _ weightsSafe]
    refine (Meaning.Space.Monad.Laws.pure_bind .prob _ _).trans ?_
    refine (Safe.Meaning.bind_apply_everywhere Uniform
        (Phrase.ret (Code.decoder (count := count) (context := context))) drawn_safe uniform_safe
        (Safe.ret decoder_safe) _).trans
      ?_
    have drawn : ∀ point,
        meaning (Uniform (context := .tensor [count] (.real .nonneg) :: context)) uniform_safe
            point = uniformLaw := fun point =>
              Safe.Rules.prim_apply .uniform .argsNil uniform_safe Safe.argsNil point
    have returned : meaning (Phrase.ret (Code.decoder (count := count) (context := context)))
          (Safe.ret decoder_safe) =
        (Probability.QuasiBorel.Probability.unit _).comp (meaning Code.decoder decoder_safe) :=
      Probability.QuasiBorel.Hom.ext fun point =>
        Safe.Rules.ret_everywhere_of _ _ decoder_safe point
    rw [Meaning.Space.Monad.Laws.sequence_apply, drawn, returned]
    rfl
  rw [outer]
  refine (Probability.QuasiBorel.Probability.StandardBorel.ofGiry_toGiry
      (FirstOrder.standardBorel (FirstOrder.index [count])) _).symm.trans
    ((congrArg
        (Probability.QuasiBorel.Probability.StandardBorel.ofGiry
          (FirstOrder.standardBorel (FirstOrder.index [count])))
        ?_).trans
      (Probability.QuasiBorel.Probability.StandardBorel.ofGiry_toGiry
        (FirstOrder.standardBorel (FirstOrder.index [count])) _))
  apply Subtype.ext
  rw [toGiry_bind_unit (FirstOrder.standardBorel (FirstOrder.real .unitInterval)),
    categoricalValue_toGiry]
  show (Probability.QuasiBorel.Probability.StandardBorel.toGiry
        (FirstOrder.standardBorel (FirstOrder.real .unitInterval)) uniformLaw).val.map
      _ _ = _
  rw [Meaning.Space.Primitive.uniformLaw_toGiry]
  have same : (fun point =>
        meaning Code.decoder decoder_safe (point, (meaning weights weightsSafe input, input))) =
      categoricalIndex (indexLanes count)
        (weightDraws count (laneWeights count fun lane => meaning weights weightsSafe input lane))
        Code.firstLane := funext fun point => meaning_decoder point _ input
  have measurable : MeasurableMap unitBorel (Space.discrete (Shape.Index [count]))
      (categoricalIndex (indexLanes count)
        (weightDraws count (laneWeights count fun lane => meaning weights weightsSafe input lane))
        Code.firstLane) :=
    MeasurableMap.comp_pair
      (map := fun draws point => categoricalIndex (indexLanes count) draws Code.firstLane point)
      (categoricalIndex_measurable (indexLanes count) Code.firstLane (space := Space.discrete Unit))
      (MeasurableMap.constant unitBorel _
        (weightDraws count (laneWeights count fun lane => meaning weights weightsSafe input lane)))
      (MeasurableMap.identity unitBorel)
  refine (map_congr _ measurable same).trans ?_
  have positive : totalWeight (indexLanes count)
        (weightDraws count (laneWeights count fun lane => meaning weights weightsSafe input lane)) ≠
      NNReal.zero := laneWeights_total count _
  rw [map_categoricalIndex (indexLanes count) _ Code.firstLane positive]
  exact (laneDraw_categorical count _).symm

/-- At positive total the safe categorical source gives zero-weight lanes no
mass. The zero-total fallback remains uniform. -/
@[trust_claim] theorem code_support {context : Ctx}
    (weights : Val context (.tensor [count] (.real .nonneg)))
    (weightsSafe : Safe weights Probability.Measure.Set.univ)
    (safe : Safe (Code.code count weights) Probability.Measure.Set.univ)
    (input : (Meaning.Space.Types.environment context).Carrier)
    (positive : laneTotal count (fun lane => meaning weights weightsSafe input lane) ≠
      NNReal.zero) :
    Probability.QuasiBorel.SFinite.Concentrated
      (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space (.index [count]))
        (meaning (Code.code count weights) safe input))
      (fun lane => meaning weights weightsSafe input lane ≠ NNReal.zero) := by
  have drawn :
      (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space (.index [count]))
              (meaning (Code.code count weights) safe input)).val.map
            (Meaning.Space.Comparison.toAtomic (FirstOrder.index [count]))
            (Meaning.FirstOrder.Values.toAtomic_measurable (FirstOrder.index [count])) =
          categorical (indexLanes count).list fun lane =>
            meaning weights weightsSafe input lane := by
    rw [code_law weights weightsSafe safe input]
    exact (categoricalValue_toGiry count _).trans (laneDraw_positive count _ positive)
  have almost := categorical_zero (indexLanes count).list fun lane =>
    meaning weights weightsSafe input lane
  rw [← drawn] at almost
  intro _ first second agree
  exact Probability.QuasiBorel.SFinite.concentrated_of_ae _ (Measure.AE.of_map _ _ almost) first
    second agree

/-- A lifted categorical bind is concentrated wherever every supported
continuation is. The weights and continuation supply their own safety. -/
@[trust_claim] theorem lift_support {context : Ctx} {result : Ty}
    (weights : Val context (.tensor [count] (.real .nonneg)))
    (body : Code (.index [count] :: context) .prob result)
    (weightsSafe : Safe weights Probability.Measure.Set.univ)
    (bodySafe : Safe body Probability.Measure.Set.univ)
    (safe : Safe (Phrase.lift (Phrase.bind (Code.code count weights) body))
      Probability.Measure.Set.univ)
    (input : (Meaning.Space.Types.environment context).Carrier) (raw : Shape.Index [count] → NNReal)
    (reads : ∀ lane, meaning weights weightsSafe input lane = raw lane)
    (positive : laneTotal count raw ≠ NNReal.zero)
    {holds : (Meaning.Space.Types.space result).Carrier → Prop}
    (each : ∀ lane,
      raw lane ≠ NNReal.zero →
        Probability.QuasiBorel.SFinite.Concentrated
          (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space result)
            (meaning body bodySafe (lane, input)))
          holds) :
    Probability.QuasiBorel.SFinite.Concentrated
      (meaning (Phrase.lift (Phrase.bind (Code.code count weights) body)) safe input) holds := by
  let drawSafe := code_safe weightsSafe
  let bindSafe := Safe.Meaning.bind_safe _ _ drawSafe bodySafe
  have same : (fun lane => meaning weights weightsSafe input lane) = raw := funext reads
  rw [(Safe.Meaning.meaning_apply _ _ _).trans ((Safe.lift_apply _ _ _).trans (congrArg
    (fun law => Probability.QuasiBorel.SFinite.ofProbability law)
    (Safe.Meaning.meaningOn_eq_meaning _ bindSafe _ _)))]
  change Probability.QuasiBorel.SFinite.Concentrated
    (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space result)
      (meaning (Phrase.bind (Code.code count weights) body) bindSafe input)) holds
  have boundLaw := Safe.Meaning.bind_embed_everywhere (Code.code count weights) body bindSafe
    drawSafe bodySafe input
  change Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space result)
    (meaning (Phrase.bind (Code.code count weights) body) bindSafe input) = _ at boundLaw
  rw [boundLaw]
  apply Probability.QuasiBorel.SFinite.concentrated_bind_on
  intro _ first second agree
  exact code_support weights weightsSafe drawSafe input
    (fun zero => positive ((congrArg (laneTotal count) same).symm.trans zero)) first second
    fun lane supported =>
      agree lane (each lane fun vanishes => supported ((reads lane).trans vanishes))

/-- Every safe first-order reading draws at its actual evaluated weights. -/
@[trust_claim] theorem code_reading {context : Ctx} {environment : FirstOrderContext context}
    {weights : Val context (.tensor [count] (.real .nonneg))} (pure : Pure weights)
    (reading : Safe.FirstOrder.FirstOrderInterpretation environment (FirstOrder.index [count])
      (Code.code count weights))
    (input : Env base context) :
    reading.kernel input = laneDraw count (weights.eval base pure input) := by
  let weightsSafe := Safe.of_pure pure Set.univ
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
    Meaning.FirstOrder.Values.lawMeasure_eq, code_law weights weightsSafe reading.safe]
  refine (categoricalValue_toGiry count _).trans ?_
  exact congrArg (laneDraw count)
    (Safe.FirstOrder.toAtomic_meaning_ofAtomic environment
      (FirstOrder.tensor [count] (FirstOrder.real .nonneg)) weights pure weightsSafe input)

end RePPL.Distributions.Categorical.Law
