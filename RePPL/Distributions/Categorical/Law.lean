import RePPL.Distributions.Categorical.Code
import RePPL.Ch.HigherOrder.Conservativity
import RePPL.Ch.Semantics.Uniform
import Problib.Inference.Resampling.Ancestors
import Trust.Claim

/-! # The law of the categorical code

The code's meaning is the categorical primitive's law at its weights
(`code_law`), and its kernel meaning follows by conservativity (`code_kernel`).
Lane `i` has probability `laneMass`. The decoder is `pickLane` against
cumulative weights; dividing by the total makes it the interval pick
`categoricalIndex` (`pickLane_scale`), whose uniform pushforward is the
categorical law (`map_categoricalIndex`).
-/

set_option autoImplicit false

namespace RePPL.Distributions.Categorical

open Problib.Measure Problib.Measure.Real Problib.Real Problib.Real.Construction
open Problib.Analysis Problib.Inference
open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Ch.HigherOrder (interpret Interpretable categoricalValue categoricalValue_toGiry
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
    base.reduce (shape := [count]) .sum .nnreal weights = laneTotal count weights :=
  Shape.fold_eq_listSum NNReal.additiveLaws weights

/-- The comparison `0 < W` is false at zero total weight. -/
@[trust_claim] theorem laneTotal_test_zero (weights : Shape.Index [count] → NNReal)
    (zero : laneTotal count weights = NNReal.zero) :
    base.realLt (base.realLiteral 0) (base.nnrealToReal (laneTotal count weights)) = false := by
  show boolIndicator (fun value => Dedekind.lt value
    (NNReal.toReal (laneTotal count weights))) (Dedekind.selection.ofRat 0) = false
  simp only [boolIndicator, decide_eq_false_iff_not]
  rw [zero, NNReal.toReal_zero, Dedekind.ofRat_zero]
  exact Dedekind.lt_irrefl _

/-- The comparison `0 < W` is true at positive total weight. -/
@[trust_claim] theorem laneTotal_test_positive (weights : Shape.Index [count] → NNReal)
    (positive : laneTotal count weights ≠ NNReal.zero) :
    base.realLt (base.realLiteral 0) (base.nnrealToReal (laneTotal count weights)) = true := by
  show boolIndicator (fun value => Dedekind.lt value
    (NNReal.toReal (laneTotal count weights))) (Dedekind.selection.ofRat 0) = true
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
          Dedekind.lt point (NNReal.toReal (NNReal.div (NNReal.add offset (weights lane)) total)) := by
        have reflected := Dedekind.mul_lt_mul_left_iff (left := point)
          (right := Dedekind.div (NNReal.toReal (NNReal.add offset (weights lane)))
            (NNReal.toReal total)) totalPositive
        rw [Dedekind.mul_div_cancel _ (NNReal.toReal_ne_zero positive), Dedekind.mul_comm]
          at reflected
        rw [NNReal.toReal_div]
        exact reflected
      simp only [pickLane]
      rw [sum]
      by_cases below : Dedekind.lt (Dedekind.mul point (NNReal.toReal total))
          (NNReal.toReal (NNReal.add offset (weights lane)))
      · rw [if_pos below, if_pos (scaled.mp below)]
      · rw [if_neg below, if_neg fun above => below (scaled.mpr above)]
        exact pickLane_scale weights positive point fallback _ (next :: rest)

/-! ### The decoder's meaning -/

variable {count : Nat} [NeZero count]

private theorem realLt_of_lt {left right : Carrier} (below : Dedekind.lt left right) :
    base.realLt left right = true := by
  show boolIndicator (fun value => Dedekind.lt value right) left = true
  simp only [boolIndicator, decide_eq_true_eq]
  exact below

private theorem realLt_of_not_lt {left right : Carrier} (above : ¬Dedekind.lt left right) :
    base.realLt left right = false := by
  show boolIndicator (fun value => Dedekind.lt value right) left = false
  simp only [boolIndicator, decide_eq_false_iff_not]
  exact above

omit [NeZero count] in
theorem turns_interpretable {context : Ctx} (last : Shape.Index [count]) :
    ∀ tested : List (Shape.Index [count]), Interpretable (turns (context := context) last tested)
  | [] => by repeat' first | exact trivial | apply And.intro
  | _ :: earlier =>
      And.intro (by repeat' first | exact trivial | apply And.intro)
        (turns_interpretable last earlier)

omit [NeZero count] in
theorem scan_interpretable {context : Ctx} : ∀ (lanes : List (Shape.Index [count]))
    (fallback : Shape.Index [count]), Interpretable (scan (context := context) lanes fallback)
  | [], _ => trivial
  | _ :: _, _ => turns_interpretable _ _

theorem decoder_interpretable {context : Ctx} :
    Interpretable (decoder (count := count) (context := context)) :=
  And.intro
    (And.intro (scan_interpretable _ _)
      (And.intro (And.intro trivial (And.intro trivial trivial)) trivial))
    (And.intro (And.intro trivial trivial) (And.intro trivial trivial))

/-- The code has a meaning when its weights do. -/
theorem code_interpretable {context : Ctx} {weights : Val context (.tensor [count] .nnreal)}
    (interpretable : Interpretable weights) : Interpretable (code count weights) :=
  And.intro interpretable (And.intro trivial decoder_interpretable)

/-- One turn on the cumulative weight and the selection: the weight is added,
a selection is kept, and a scan with none selects the lane when the threshold
lies below the new cumulative weight. -/
private noncomputable def turned {ι : Type} (weights : ι → NNReal) (threshold : Carrier) (lane : ι)
    (scan : NNReal × Bool × ι) : NNReal × Bool × ι :=
  (NNReal.add scan.1 (weights lane),
    bif scan.2.1 then scan.2 else
      bif base.realLt threshold (NNReal.toReal (NNReal.add scan.1 (weights lane))) then
        (true, lane) else scan.2)

/-- Turns after a selection keep it. -/
private theorem turned_kept {ι : Type} (weights : ι → NNReal) (threshold : Carrier)
    (chosen : ι) : ∀ (tested : List ι) (cumulative : NNReal),
      (tested.foldl (fun scan lane => turned weights threshold lane scan)
        (cumulative, true, chosen)).2 = (true, chosen)
  | [], _ => rfl
  | lane :: rest, cumulative =>
      turned_kept weights threshold chosen rest (NNReal.add cumulative (weights lane))

/-- The turns of the tested lanes, in order, answer what `pickLane` picks from
those lanes and the last: the first selected, and the last when none is. -/
private theorem pickLane_turns {ι : Type} (weights : ι → NNReal) (threshold : Carrier)
    (last fallback : ι) : ∀ (tested : List ι) (cumulative : NNReal),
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

omit [NeZero count] in
/-- The turns leave the weights and the threshold, and take the cumulative
weight and the selection through each turn, the earliest first. -/
theorem turns_interpret {context : Ctx} (last : Shape.Index [count]) :
    ∀ (tested : List (Shape.Index [count]))
    (interpretable : Interpretable (turns (context := context) last tested))
    (weights : (HigherOrder.space (.tensor [count] .nnreal)).Carrier) (threshold : Carrier)
    (cumulative : NNReal) (input : (HigherOrder.environment context).Carrier),
    interpret (turns last tested) interpretable (((weights, threshold), cumulative), input) =
      (((weights, threshold),
          (tested.foldr (turned (fun lane => weights lane) threshold) (cumulative, false, last)).1),
        (tested.foldr (turned (fun lane => weights lane) threshold) (cumulative, false, last)).2)
  | [], _, _, _, _, _ => rfl
  | lane :: earlier, interpretable, weights, threshold, cumulative, input => by
      have step : interpret (turns last (lane :: earlier)) interpretable
            (((weights, threshold), cumulative), input) =
          interpret (turn lane) interpretable.1
            (interpret (turns last earlier) interpretable.2
              (((weights, threshold), cumulative), input),
              (((weights, threshold), cumulative), input)) := rfl
      rw [step, turns_interpret last earlier interpretable.2 weights threshold cumulative input]
      rfl

omit [NeZero count] in
/-- The scan is `pickLane` over its lanes, from its cumulative weight on. -/
theorem scan_interpret {context : Ctx} : ∀ (lanes : List (Shape.Index [count]))
    (fallback : Shape.Index [count]) (interpretable : Interpretable (scan (context := context) lanes fallback))
    (weights : (HigherOrder.space (.tensor [count] .nnreal)).Carrier) (threshold : Carrier)
    (cumulative : NNReal) (input : (HigherOrder.environment context).Carrier),
    interpret (scan lanes fallback) interpretable (((weights, threshold), cumulative), input) =
      pickLane (fun lane => weights lane) NNReal.toReal threshold cumulative lanes fallback
  | [], _, _, _, _, _, _ => rfl
  | lane :: rest, fallback, interpretable, weights, threshold, cumulative, input => by
      have read := turns_interpret ((lane :: rest).getLast (List.cons_ne_nil _ _))
        (lane :: rest).dropLast.reverse interpretable weights threshold cumulative input
      have whole : interpret (scan (lane :: rest) fallback) interpretable
            (((weights, threshold), cumulative), input) =
          (interpret (turns ((lane :: rest).getLast (List.cons_ne_nil _ _))
            (lane :: rest).dropLast.reverse) interpretable
            (((weights, threshold), cumulative), input)).2.2 := rfl
      rw [whole, read, List.foldr_reverse]
      exact (pickLane_turns _ threshold _ fallback _ cumulative).trans
        (by rw [List.dropLast_concat_getLast])

/-- The weights the decoder reads are the weights the draw reads. -/
theorem effective_interpret {context : Ctx}
    (interpretable : Interpretable (effective (count := count)
      (.var (.tail .head) : Val (.unitInterval :: .tensor [count] .nnreal :: context) _)))
    (point : (HigherOrder.space .unitInterval).Carrier)
    (weights : (HigherOrder.space (.tensor [count] .nnreal)).Carrier)
    (input : (HigherOrder.environment context).Carrier) (lane : Shape.Index [count]) :
    interpret (effective (.var (.tail .head))) interpretable (point, (weights, input)) lane =
      laneWeights count (fun index => weights index) lane := by
  have shape : interpret (effective (.var (.tail .head))) interpretable (point, (weights, input)) =
      bif base.realLt (base.realLiteral 0)
        (base.nnrealToReal (base.nnrealReduce (shape := [count]) .sum fun index => weights index))
      then weights
      else interpret (Phrase.tabulate (Phrase.nnrat 1) :
        Val (.unitInterval :: .tensor [count] .nnreal :: context) (.tensor [count] .nnreal))
        trivial (point, (weights, input)) :=
    rfl
  have total : base.nnrealReduce (shape := [count]) .sum (fun index => weights index) =
      laneTotal count fun index => weights index :=
    reduce_laneTotal count _
  rw [shape, total]
  unfold laneWeights
  split
  · rw [laneTotal_test_zero count _ ‹_›]
    exact NNReal.ofRat_one
  · rw [laneTotal_test_positive count _ ‹_›]
    rfl

/-- The decoder is the interval pick of the weights the draw reads. -/
theorem decoder_interpret {context : Ctx}
    (interpretable : Interpretable (decoder (count := count) (context := context)))
    (point : (HigherOrder.space .unitInterval).Carrier)
    (weights : (HigherOrder.space (.tensor [count] .nnreal)).Carrier)
    (input : (HigherOrder.environment context).Carrier) :
    interpret decoder interpretable (point, (weights, input)) =
      categoricalIndex (indexLanes count)
        (weightDraws count (laneWeights count fun index => weights index)) firstLane point := by
  let read := interpret (effective (.var (.tail .head))) interpretable.2 (point, (weights, input))
  have reads : (fun lane => read lane) = laneWeights count fun index => weights index :=
    funext (effective_interpret interpretable.2 point weights input)
  have unfolded : interpret decoder interpretable (point, (weights, input)) =
      interpret (scan (Shape.enumerate [count]) firstLane) interpretable.1.1
        (((read, Dedekind.mul point.val
            (NNReal.toReal (base.nnrealReduce .sum fun lane => read lane))),
          base.nnrealLiteral 0), (read, (point, (weights, input)))) :=
    rfl
  have total : base.nnrealReduce (shape := [count]) .sum
      (laneWeights count fun index => weights index) =
      laneTotal count (laneWeights count fun index => weights index) :=
    reduce_laneTotal count _
  have picked : ∀ read : Shape.Index [count] → NNReal,
      read = laneWeights count (fun index => weights index) →
      pickLane read NNReal.toReal
          (Dedekind.mul point.val (NNReal.toReal (base.nnrealReduce .sum read)))
          (base.nnrealLiteral 0) (Shape.enumerate [count]) firstLane =
        categoricalIndex (indexLanes count)
          (weightDraws count (laneWeights count fun index => weights index)) firstLane point := by
    intro read equal
    subst equal
    rw [total, show base.nnrealLiteral 0 = NNReal.zero from NNReal.ofRat_zero,
      pickLane_scale _ (laneWeights_total count _) point.val firstLane NNReal.zero,
      NNReal.zero_div]
    rfl
  rw [unfolded]
  exact (scan_interpret _ _ _ read _ _ _).trans (picked _ reads)

/-! ### The law -/

/-- A probability bind against Dirac laws reads as the pushforward. -/
theorem toGiry_bind_unit {α β : Type} {source : Space α} {target : Space β}
    (first : StandardBorel source) (second : StandardBorel target)
    (law : Problib.QuasiBorel.Probability.Law (Problib.QuasiBorel.Space.ofMeasurable borel source))
    (function : Problib.QuasiBorel.Hom (Problib.QuasiBorel.Space.ofMeasurable borel source)
      (Problib.QuasiBorel.Space.ofMeasurable borel target)) :
    Problib.QuasiBorel.Probability.StandardBorel.toGiry second
        (Problib.QuasiBorel.Probability.bind law
          (Problib.QuasiBorel.Hom.comp (Problib.QuasiBorel.Probability.unit _) function)) =
      Giry.map function (Problib.QuasiBorel.Hom.measurable_of_standardBorel_real first function)
        (Problib.QuasiBorel.Probability.StandardBorel.toGiry first law) := by
  rw [Problib.QuasiBorel.Probability.StandardBorel.toGiry_bind first second]
  have pure : ∀ point, Problib.QuasiBorel.Probability.StandardBorel.toGiry second
      (Problib.QuasiBorel.Probability.pure _ (function point)) = Giry.pure target (function point) :=
    fun point => by
      rw [← Problib.QuasiBorel.Probability.StandardBorel.ofGiry_pure second,
        Problib.QuasiBorel.Probability.StandardBorel.toGiry_ofGiry]
  show Giry.bind _ (fun point => Problib.QuasiBorel.Probability.StandardBorel.toGiry second
    (Problib.QuasiBorel.Probability.pure _ (function point))) _ = _
  simp only [pure]
  exact Giry.bind_pure_comp _ _ _

/-- Binding a returned value reads the body at that value. The body stays
abstract, so the decoder is never unfolded. -/
theorem interpret_ret_bind {context : Ctx} {bound result : Ty} (value : Val context bound)
    (body : Code (bound :: context) .prob result)
    (interpretable : Interpretable (Phrase.bind (Phrase.ret value) body))
    (input : (HigherOrder.environment context).Carrier) :
    interpret (Phrase.bind (Phrase.ret value) body) interpretable input =
      interpret body interpretable.2 (interpret value interpretable.1 input, input) := by
  rw [HigherOrder.interpret_bind_apply]
  exact HigherOrder.Laws.pure_bind .prob _ _

/-- A probability bind into a return is the source bound against Dirac laws. -/
private theorem interpret_bind_ret_apply {context : Ctx} {first result : Ty}
    (source : Code context .prob first) (value : Val (first :: context) result)
    (interpretable : Interpretable (Phrase.bind source (Phrase.ret value)))
    (input : (HigherOrder.environment context).Carrier) :
    interpret (Phrase.bind source (Phrase.ret value)) interpretable input =
      Problib.QuasiBorel.Probability.bind (interpret source interpretable.1 input)
        (Problib.QuasiBorel.Hom.comp (Problib.QuasiBorel.Probability.unit _)
          (Problib.QuasiBorel.Hom.comp (interpret value interpretable.2)
            (Problib.QuasiBorel.Space.pair (Problib.QuasiBorel.Hom.identity _)
              (Problib.QuasiBorel.Hom.constant _ _ input)))) := by
  rw [HigherOrder.interpret_bind_apply]
  rfl

/-- A pushforward of the uniform law along equal maps is one law. -/
private theorem map_congr {β : Type} {target : Space β} {first second : UnitInterval → β}
    (firstMeasurable : MeasurableMap unitBorel target first)
    (secondMeasurable : MeasurableMap unitBorel target second) (same : first = second) :
    uniform01.map first firstMeasurable = uniform01.map second secondMeasurable := by
  subst same
  rfl

/-- The code's meaning at its weights is the categorical primitive's law
there: categorical in the weights at positive total, and uniform over the lanes
at total zero. -/
@[trust_claim] theorem code_law {context : Ctx} (weights : Val context (.tensor [count] .nnreal))
    (interpretable : Interpretable (code count weights))
    (input : (HigherOrder.environment context).Carrier) :
    interpret (code count weights) interpretable input =
      categoricalValue count (interpret weights interpretable.1 input) := by
  have outer : interpret (code count weights) interpretable input =
      Problib.QuasiBorel.Probability.bind uniformLaw
        (Problib.QuasiBorel.Hom.comp (Problib.QuasiBorel.Probability.unit _)
          (Problib.QuasiBorel.Hom.comp (interpret decoder interpretable.2.2)
            (Problib.QuasiBorel.Space.pair (Problib.QuasiBorel.Hom.identity _)
              (Problib.QuasiBorel.Hom.constant _ _
                (interpret weights interpretable.1 input, input))))) :=
    (interpret_ret_bind weights _ interpretable input).trans
      (interpret_bind_ret_apply Uniform decoder interpretable.2 _)
  rw [outer]
  refine (Problib.QuasiBorel.Probability.StandardBorel.ofGiry_toGiry
      (FirstOrder.standardBorel (FirstOrder.index [count])) _).symm.trans
    ((congrArg (Problib.QuasiBorel.Probability.StandardBorel.ofGiry
      (FirstOrder.standardBorel (FirstOrder.index [count]))) ?_).trans
    (Problib.QuasiBorel.Probability.StandardBorel.ofGiry_toGiry
      (FirstOrder.standardBorel (FirstOrder.index [count])) _))
  apply Subtype.ext
  rw [toGiry_bind_unit (FirstOrder.standardBorel FirstOrder.unitInterval), categoricalValue_toGiry]
  show (Problib.QuasiBorel.Probability.StandardBorel.toGiry
    (FirstOrder.standardBorel FirstOrder.unitInterval) uniformLaw).val.map _ _ = _
  rw [HigherOrder.uniformLaw_toGiry]
  have same : (fun point => interpret decoder interpretable.2.2
        (point, (interpret weights interpretable.1 input, input))) =
      categoricalIndex (indexLanes count) (weightDraws count
        (laneWeights count fun lane => interpret weights interpretable.1 input lane)) firstLane :=
    funext fun point => decoder_interpret interpretable.2.2 point _ input
  have measurable : MeasurableMap unitBorel (Space.discrete (Shape.Index [count]))
      (categoricalIndex (indexLanes count) (weightDraws count
        (laneWeights count fun lane => interpret weights interpretable.1 input lane)) firstLane) :=
    same ▸ (show MeasurableMap unitBorel (Space.discrete (Shape.Index [count])) (fun point =>
        interpret decoder interpretable.2.2 (point, (interpret weights interpretable.1 input, input)))
      from Problib.QuasiBorel.Hom.measurable_of_standardBorel_real
        (FirstOrder.standardBorel FirstOrder.unitInterval)
        (Problib.QuasiBorel.Hom.comp (interpret decoder interpretable.2.2)
          (Problib.QuasiBorel.Space.pair (Problib.QuasiBorel.Hom.identity _)
            (Problib.QuasiBorel.Hom.constant _ _ (interpret weights interpretable.1 input, input)))))
  refine (map_congr _ measurable same).trans ?_
  have positive : totalWeight (indexLanes count) (weightDraws count
      (laneWeights count fun lane => interpret weights interpretable.1 input lane)) ≠
      NNReal.zero :=
    laneWeights_total count _
  rw [map_categoricalIndex (indexLanes count) _ firstLane positive, laneDraw_categorical]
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
    rw [Measure.dirac_apply_of_not_mem _ category (Space.discrete_measurable _)
      fun fails => fails zero]
    exact ENNReal.mul_zero _

/-- At positive total, the code's law is concentrated on the lanes of nonzero
weight. At total zero the draw is uniform, and no lane is excluded. -/
@[trust_claim] theorem code_support {context : Ctx}
    (weights : Val context (.tensor [count] .nnreal))
    (interpretable : Interpretable (code count weights))
    (input : (HigherOrder.environment context).Carrier)
    (positive : laneTotal count (fun lane => interpret weights interpretable.1 input lane) ≠
      NNReal.zero) :
    Problib.QuasiBorel.SFinite.Concentrated
      (HigherOrder.Laws.embed .prob (HigherOrder.space (.index [count]))
        (interpret (code count weights) interpretable input))
      (fun lane => interpret weights interpretable.1 input lane ≠ NNReal.zero) := by
  have drawn : (HigherOrder.Laws.embed .prob (HigherOrder.space (.index [count]))
        (interpret (code count weights) interpretable input)).val.map
        (HigherOrder.toAtomic (FirstOrder.index [count]))
        (HigherOrder.toAtomic_measurable (FirstOrder.index [count])) =
      categorical (indexLanes count).list fun lane => interpret weights interpretable.1 input lane := by
    rw [code_law weights interpretable input]
    exact (categoricalValue_toGiry count _).trans (laneDraw_positive count _ positive)
  have almost := categorical_zero (indexLanes count).list
    fun lane => interpret weights interpretable.1 input lane
  rw [← drawn] at almost
  intro _ first second agree
  exact Problib.QuasiBorel.SFinite.concentrated_of_ae _ (Measure.AE.of_map _ _ almost) first second
    agree

/-- A lifted call followed by a body is concentrated on a predicate when, at
positive total, the body is at every lane of nonzero weight. `raw` names the
weights the call reads. -/
theorem lift_support {context : Ctx} {result : Ty}
    (weights : Val context (.tensor [count] .nnreal))
    (body : Code (.index [count] :: context) .prob result)
    (interpretable : Interpretable (Phrase.lift (Phrase.bind (code count weights) body)))
    (input : (HigherOrder.environment context).Carrier) (raw : Shape.Index [count] → NNReal)
    (reads : ∀ lane, interpret weights interpretable.1.1 input lane = raw lane)
    (positive : laneTotal count raw ≠ NNReal.zero)
    {holds : (HigherOrder.space result).Carrier → Prop}
    (each : ∀ lane, raw lane ≠ NNReal.zero → Problib.QuasiBorel.SFinite.Concentrated
      (HigherOrder.Laws.embed .prob (HigherOrder.space result)
        (interpret body interpretable.2 (lane, input))) holds) :
    Problib.QuasiBorel.SFinite.Concentrated
      (interpret (Phrase.lift (Phrase.bind (code count weights) body)) interpretable input)
      holds := by
  have same : (fun lane => interpret weights interpretable.1.1 input lane) = raw := funext reads
  intro _ first second agree
  refine HigherOrder.concentrated_lift_bind (code count weights) body interpretable input
    (good := fun lane => raw lane ≠ NNReal.zero) ?_ each first second agree
  intro _ first second agree
  exact code_support weights interpretable.1 input
    (fun zero => positive ((congrArg (laneTotal count) same).symm.trans zero)) first second
    fun lane supported => agree lane fun vanishes => supported ((reads lane).trans vanishes)

/-- The kernel semantics reads the code as the categorical draw of its weights,
by conservativity. -/
@[trust_claim] theorem code_kernel {context : Ctx} {environment : FirstOrderContext context}
    {weights : Val context (.tensor [count] .nnreal)}
    (interpretation : Interpretation environment (FirstOrder.index [count]) (code count weights)) :
    ∃ interpretable : Interpretable weights, ∀ input,
      interpretation.meaning.kernel (HigherOrder.toAtomicEnvironment environment input) =
        laneDraw count fun lane => interpret weights interpretable input lane := by
  obtain ⟨interpretable, equal⟩ := HigherOrder.interpret_conservative interpretation
  refine ⟨interpretable.1, fun input => ?_⟩
  rw [← equal input, HigherOrder.lawMeasure_eq, code_law weights interpretable input]
  exact categoricalValue_toGiry count _

end RePPL.Distributions.Categorical
