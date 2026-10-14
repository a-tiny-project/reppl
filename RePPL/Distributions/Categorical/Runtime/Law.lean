import RePPL.Distributions.Categorical.Runtime.Code
import RePPL.Distributions.Categorical.Law
import RePPL.Ch.HigherOrder.Conservativity
import Trust.Claim

/-! # The law of the runtime categorical draw

The decoder's meaning is a scan over the weights (`interpret_decoder`), which
is Problib's interval pick `pickLane` over the positions (`scanValue_pick`). At
a nonempty list the uniform draw pushed through it is the categorical law of the
weights the draw reads (`map_decode`), by `map_categoricalIndex` on the lanes
`Fin n`, and on the empty list it is the Dirac law at zero. So the code's law is
`law` at its weights (`pick_law`).
-/

set_option autoImplicit false

namespace RePPL.Distributions.Categorical.Runtime

open Problib Problib.Measure Problib.Measure.Real Problib.Real Problib.Real.Construction
open Problib.Analysis Problib.Inference
open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Ch.HigherOrder (interpret Interpretable uniformLaw)

/-! ### The code's meaning as a function -/

/-- The weight the scan reads: the weight at a positive total, one otherwise. -/
noncomputable def readWith (positive : Bool) (weight : NNReal) : NNReal :=
  bif positive then weight else base.nnrealLiteral 1

/-- One test of the scan, on its state. -/
noncomputable def stepValue (threshold : Carrier) (positive : Bool) (weight : NNReal)
    (state : (Nat × NNReal) × Nat) : (Nat × NNReal) × Nat :=
  ((state.1.1 + 1, NNReal.add state.1.2 (readWith positive weight)),
    bif base.realLt threshold (NNReal.toReal state.1.2) then state.2
    else bif base.realLt threshold
        (NNReal.toReal (NNReal.add state.1.2 (readWith positive weight))) then state.1.1
      else state.2)

/-- The summary's value: the total weight and the count. -/
noncomputable def summaryValue (weights : List NNReal) : NNReal × Nat :=
  weights.foldr (fun weight sum => (NNReal.add sum.1 weight, sum.2 + 1))
    (base.nnrealLiteral 0, 0)

/-- The total of the weights the scan reads. -/
noncomputable def readTotalValue (positive : Bool) (weights : List NNReal) : NNReal :=
  weights.foldr (fun weight sum => NNReal.add sum (readWith positive weight)) (base.nnrealLiteral 0)

/-- The decoder's value at a draw and a list of weights. -/
noncomputable def decodeValue (weights : List NNReal) (point : UnitInterval) : Nat :=
  let positive := base.realLt (base.realLiteral 0) (NNReal.toReal (summaryValue weights).1)
  let threshold := Dedekind.mul point.val (NNReal.toReal (readTotalValue positive weights))
  (weights.reverse.foldr (stepValue threshold positive)
    ((0, base.nnrealLiteral 0), (summaryValue weights).2 - 1)).2

theorem summary_interpretable : Interpretable summary := by
  repeat' first | exact True.intro | refine And.intro ?_ ?_

theorem decoder_interpretable : Interpretable decoder := by
  repeat' first | exact True.intro | refine And.intro ?_ ?_

theorem pick_interpretable' : Interpretable pick :=
  ⟨summary_interpretable, trivial, decoder_interpretable⟩

theorem interpret_summary (interpretable : Interpretable summary)
    (input : (HigherOrder.environment [Weights]).Carrier) :
    interpret summary interpretable input = summaryValue input.1 := by
  exact (HigherOrder.interpret_listFold _ _ _ interpretable input).trans rfl

theorem interpret_appendLast (interpretable : Interpretable appendLast)
    (rest : List NNReal) (weight : NNReal) (input : (HigherOrder.environment Thresholded).Carrier) :
    interpret appendLast interpretable (rest, (weight, input)) = rest ++ [weight] := by
  refine (HigherOrder.interpret_listFold _ _ _ interpretable (rest, (weight, input))).trans ?_
  show List.foldr (fun item tail => item :: tail) [weight] rest = _
  induction rest with
  | nil => rfl
  | cons item rest previous => exact congrArg (item :: ·) previous

theorem interpret_reversed (interpretable : Interpretable reversed)
    (input : (HigherOrder.environment Thresholded).Carrier) :
    interpret reversed interpretable input = input.2.2.2.2.1.reverse := by
  refine (HigherOrder.interpret_listFold _ _ _ interpretable input).trans ?_
  refine Eq.trans (b := List.foldr (fun weight rest => rest ++ [weight]) [] input.2.2.2.2.1) ?_ ?_
  · exact congrArg (fun step => List.foldr step [] input.2.2.2.2.1) (funext fun weight =>
      funext fun rest => interpret_appendLast interpretable.1 rest weight
        input)
  · clear interpretable
    induction input.2.2.2.2.1 with
    | nil => rfl
    | cons weight rest previous => rw [List.foldr_cons, previous, List.reverse_cons]

/-- Closes `Interpretable` goals whose leaves are `True`. -/
local macro "interp" : tactic =>
  `(tactic| repeat' first | exact True.intro | refine And.intro ?_ ?_)

theorem readTotal_interpretable : Interpretable readTotal := by interp
theorem threshold_interpretable : Interpretable threshold := by interp
theorem scan_interpretable : Interpretable scan := by interp
theorem positive_interpretable : Interpretable positive := by interp
theorem scanFold_interpretable :
    Interpretable (Val.listFold (.lam (.lam scanStep)) scanStart reversed) := by interp

theorem interpret_readTotal (interpretable : Interpretable readTotal)
    (input : (HigherOrder.environment Signed).Carrier) :
    interpret readTotal interpretable input = readTotalValue input.1 input.2.2.2.1 :=
  (HigherOrder.interpret_listFold _ _ _ interpretable input).trans rfl

theorem interpret_threshold (interpretable : Interpretable threshold)
    (input : (HigherOrder.environment Signed).Carrier) :
    interpret threshold interpretable input =
      Dedekind.mul input.2.1.val (NNReal.toReal (readTotalValue input.1 input.2.2.2.1)) := by
  show Dedekind.mul input.2.1.val
    (NNReal.toReal (interpret readTotal readTotal_interpretable input)) = _
  rw [interpret_readTotal]

theorem interpret_scan (interpretable : Interpretable scan)
    (input : (HigherOrder.environment Thresholded).Carrier) :
    interpret scan interpretable input =
      (input.2.2.2.2.1.reverse.foldr (stepValue input.1 input.2.1)
        ((0, base.nnrealLiteral 0), Nat.sub input.2.2.2.1.2 1)).2 := by
  refine (congrArg Prod.snd
    (HigherOrder.interpret_listFold _ _ _ scanFold_interpretable input)).trans ?_
  rw [interpret_reversed]
  rfl

theorem interpret_decoder (interpretable : Interpretable decoder) (point : UnitInterval)
    (weights : List NNReal) :
    interpret decoder interpretable (point, (summaryValue weights, (weights, ()))) =
      decodeValue weights point := by
  let drawn : (HigherOrder.environment Drawn).Carrier := (point, (summaryValue weights, (weights, ())))
  let sign := interpret positive positive_interpretable drawn
  refine (interpret_scan scan_interpretable
    (interpret threshold threshold_interpretable (sign, drawn), (sign, drawn))).trans ?_
  rw [interpret_threshold]
  rfl

/-! ### The scan is the interval pick -/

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

private theorem le_add_self (cumulative weight : NNReal) :
    Dedekind.le (NNReal.toReal cumulative) (NNReal.toReal (NNReal.add cumulative weight)) := by
  have grown := NNReal.add_le_add (NNReal.le_refl cumulative) (NNReal.zero_le weight)
  rwa [NNReal.add_zero] at grown

/-- Once the threshold lies below the cumulative weight, the scan keeps the
position it holds. -/
theorem scan_keeps (threshold : Carrier) (positive : Bool) :
    ∀ (weights : List NNReal) (position : Nat) (cumulative : NNReal) (kept : Nat),
      Dedekind.lt threshold (NNReal.toReal cumulative) →
      (weights.foldl (fun state weight => stepValue threshold positive weight state)
        ((position, cumulative), kept)).2 = kept
  | [], _, _, _, _ => rfl
  | weight :: rest, position, cumulative, kept, below => by
      rw [List.foldl_cons]
      have step : stepValue threshold positive weight ((position, cumulative), kept) =
          ((position + 1, NNReal.add cumulative (readWith positive weight)), kept) := by
        unfold stepValue
        rw [realLt_of_lt below]
        rfl
      rw [step]
      exact scan_keeps threshold positive rest _ _ kept
        (Dedekind.lt_of_lt_of_le below (le_add_self cumulative _))

/-- From a cumulative weight the threshold has not passed, the scan over a list
of lanes numbered consecutively keeps the number of the lane `pickLane` picks,
when the position it starts with is the last lane's. -/
theorem scan_pick {ι : Type} (raw : ι → NNReal) (number : ι → Nat) (threshold : Carrier)
    (positive : Bool) :
    ∀ (lanes : List ι) (position : Nat) (cumulative : NNReal) (fallback : ι),
      lanes ≠ [] → lanes.map number = List.range' position lanes.length →
      number fallback = position + lanes.length - 1 →
      ¬Dedekind.lt threshold (NNReal.toReal cumulative) →
      ((lanes.map raw).foldl (fun state weight => stepValue threshold positive weight state)
          ((position, cumulative), number fallback)).2 =
        number (pickLane (fun lane => readWith positive (raw lane)) NNReal.toReal threshold
          cumulative lanes fallback)
  | [], _, _, _, nonempty, _, _, _ => absurd rfl nonempty
  | [lane], position, cumulative, fallback, _, numbered, last, above => by
      have first : number lane = position := List.cons.inj numbered |>.1
      have fell : number fallback = position := by simpa using last
      show (stepValue threshold positive (raw lane) ((position, cumulative), number fallback)).2 =
        number lane
      unfold stepValue
      rw [realLt_of_not_lt above, first, fell]
      cases base.realLt threshold
        (NNReal.toReal (NNReal.add cumulative (readWith positive (raw lane)))) <;> rfl
  | lane :: next :: rest, position, cumulative, fallback, _, numbered, last, above => by
      have first : number lane = position := (List.cons.inj numbered).1
      have later : (next :: rest).map number = List.range' (position + 1) (next :: rest).length :=
        (List.cons.inj numbered).2
      rw [List.map_cons, List.foldl_cons]
      simp only [pickLane]
      by_cases below : Dedekind.lt threshold
          (NNReal.toReal (NNReal.add cumulative (readWith positive (raw lane))))
      · have step : stepValue threshold positive (raw lane) ((position, cumulative), number fallback) =
            ((position + 1, NNReal.add cumulative (readWith positive (raw lane))), position) := by
          unfold stepValue
          rw [realLt_of_not_lt above, realLt_of_lt below]
          rfl
        rw [step, ite_eq_left below, first]
        exact scan_keeps threshold positive _ _ _ position below
      · have step : stepValue threshold positive (raw lane) ((position, cumulative), number fallback) =
            ((position + 1, NNReal.add cumulative (readWith positive (raw lane))),
              number fallback) := by
          unfold stepValue
          rw [realLt_of_not_lt above, realLt_of_not_lt below]
          rfl
        rw [step, ite_eq_right below]
        exact scan_pick raw number threshold positive (next :: rest) (position + 1) _ fallback
          (List.cons_ne_nil _ _) later (by rw [last]; simp; omega) below

/-! ### The sums the code computes -/

private theorem literal_zero : base.nnrealLiteral 0 = NNReal.zero := NNReal.ofRat_zero

/-- The summary is the total weight and the count. -/
theorem summaryValue_eq (weights : List NNReal) :
    summaryValue weights = (total weights, weights.length) := by
  induction weights with
  | nil => exact Prod.ext literal_zero rfl
  | cons weight rest previous =>
      show (NNReal.add (summaryValue rest).1 weight, (summaryValue rest).2 + 1) = _
      rw [previous]
      exact Prod.ext (NNReal.add_comm _ _) rfl

/-- The total the scan reads is the sum of the weights it reads. -/
theorem readTotalValue_eq (positive : Bool) (weights : List NNReal) :
    readTotalValue positive weights =
      NNReal.additiveLaws.listSum (weights.map (readWith positive)) := by
  induction weights with
  | nil => exact literal_zero
  | cons weight rest previous =>
      show NNReal.add (readTotalValue positive rest) (readWith positive weight) = _
      rw [previous]
      exact NNReal.add_comm _ _

/-- At a positive total the scan reads the weights themselves. -/
theorem readTotalValue_true (weights : List NNReal) :
    readTotalValue true weights = total weights := by
  induction weights with
  | nil => exact literal_zero
  | cons weight rest previous =>
      show NNReal.add (readTotalValue true rest) weight = _
      rw [previous]
      exact NNReal.add_comm _ _

/-- Whether the total of the weights is positive, as the code decides it. -/
noncomputable def signValue (weights : List NNReal) : Bool :=
  base.realLt (base.realLiteral 0) (NNReal.toReal (summaryValue weights).1)

theorem signValue_zero {weights : List NNReal} (zero : total weights = NNReal.zero) :
    signValue weights = false := by
  apply realLt_of_not_lt
  rw [summaryValue_eq]
  show ¬Dedekind.lt (Dedekind.selection.ofRat 0) (NNReal.toReal (total weights))
  rw [zero, NNReal.toReal_zero, Dedekind.ofRat_zero]
  exact Dedekind.lt_irrefl _

theorem signValue_positive {weights : List NNReal} (positive : total weights ≠ NNReal.zero) :
    signValue weights = true := by
  apply realLt_of_lt
  rw [summaryValue_eq]
  show Dedekind.lt (Dedekind.selection.ofRat 0) (NNReal.toReal (total weights))
  rw [Dedekind.ofRat_zero, ← NNReal.toReal_zero]
  exact (NNReal.zero_lt_iff_ne_zero _).mpr positive

/-- The weight the scan reads at a position is the one `law` gives it. -/
theorem readWith_signValue (weights : List NNReal) (index : Fin weights.length) :
    readWith (signValue weights) (weights.get index) = readAt weights index.val := by
  unfold readAt
  by_cases zero : total weights = NNReal.zero
  · rw [signValue_zero zero, ite_eq_left zero]
    exact NNReal.ofRat_one
  · rw [signValue_positive zero, ite_eq_right zero]
    show weights.get index = _
    simp

/-- On a nonempty list the total the scan reads is positive. -/
theorem readTotalValue_ne_zero {weights : List NNReal} (nonempty : weights ≠ []) :
    readTotalValue (signValue weights) weights ≠ NNReal.zero := by
  by_cases zero : total weights = NNReal.zero
  · rw [signValue_zero zero]
    cases weights with
    | nil => exact absurd rfl nonempty
    | cons weight rest =>
        intro sum
        exact NNReal.one_ne_zero (NNReal.ofRat_one.symm.trans (NNReal.add_eq_zero_iff.mp sum).2)
  · rw [signValue_positive zero, readTotalValue_true]
    exact zero

/-! ### The decoder is the interval pick -/

private theorem finRange_map_get (weights : List NNReal) :
    (List.finRange weights.length).map weights.get = weights :=
  List.ext_getElem (by simp) fun _ _ _ => by simp

private theorem finRange_map_val (count : Nat) :
    (List.finRange count).map Fin.val = List.range' 0 count :=
  List.ext_getElem (by simp) fun _ _ _ => by simp

/-- The lanes of a nonempty list of weights, each carrying the weight the draw
reads there. -/
noncomputable def draws (weights : List NNReal) (lane : Fin weights.length) : Unit × NNReal :=
  ((), readAt weights lane.val)

/-- The last lane, the pick's fallback. -/
def lastLane (weights : List NNReal) [NeZero weights.length] : Fin weights.length :=
  ⟨weights.length - 1, Nat.sub_lt (Nat.pos_of_neZero _) Nat.one_pos⟩

theorem draws_total (weights : List NNReal) [NeZero weights.length] :
    totalWeight (Lanes.fin weights.length) (draws weights) =
      readTotalValue (signValue weights) weights := by
  rw [readTotalValue_eq, ← congrArg (List.map (readWith (signValue weights)))
    (finRange_map_get weights), List.map_map]
  show NNReal.additiveLaws.listSum ((List.finRange weights.length).map fun lane =>
    readAt weights lane.val) = _
  congr 1
  exact List.map_congr_left fun lane _ => (readWith_signValue weights lane).symm

/-- On a nonempty list the decoder is the interval pick over its lanes. -/
theorem decodeValue_eq (weights : List NNReal) [NeZero weights.length] (point : UnitInterval) :
    decodeValue weights point =
      (categoricalIndex (Lanes.fin weights.length) (draws weights) (lastLane weights) point).val := by
  have nonempty : weights ≠ [] := List.ne_nil_of_length_pos (Nat.pos_of_neZero _)
  have positive := readTotalValue_ne_zero nonempty
  have start : (summaryValue weights).2 - 1 = (lastLane weights).val := by
    rw [summaryValue_eq]
    rfl
  have above : ¬Dedekind.lt
      (Dedekind.mul point.val (NNReal.toReal (readTotalValue (signValue weights) weights)))
      (NNReal.toReal (base.nnrealLiteral 0)) := by
    rw [literal_zero, NNReal.toReal_zero]
    exact fun below => Dedekind.not_le_of_lt below
      (Dedekind.mul_nonnegative point.property.1 (readTotalValue _ weights).property)
  have scanned := scan_pick weights.get Fin.val _ (signValue weights)
    (List.finRange weights.length) 0 (base.nnrealLiteral 0) (lastLane weights)
    (Lanes.fin weights.length).nonempty
    (by rw [List.length_finRange]; exact finRange_map_val _)
    (by simp [lastLane]) above
  rw [finRange_map_get] at scanned
  show (weights.reverse.foldr (stepValue (Dedekind.mul point.val
      (NNReal.toReal (readTotalValue (signValue weights) weights))) (signValue weights))
    ((0, base.nnrealLiteral 0), (summaryValue weights).2 - 1)).2 = _
  rw [List.foldr_reverse, start, scanned]
  congr 1
  rw [literal_zero, pickLane_scale _ positive point.val (lastLane weights) NNReal.zero,
    NNReal.zero_div, ← draws_total]
  unfold categoricalIndex laneShare
  congr 1
  exact funext fun lane => congrArg (NNReal.div · _) (readWith_signValue weights lane)

/-! ### The law -/

/-- A pushforward of the uniform law along equal maps is one law. -/
private theorem map_congr {β : Type} {target : Space β} {first second : UnitInterval → β}
    (firstMeasurable : MeasurableMap unitBorel target first)
    (secondMeasurable : MeasurableMap unitBorel target second) (same : first = second) :
    uniform01.map first firstMeasurable = uniform01.map second secondMeasurable := by
  subst same
  rfl

private theorem map_listSum {α β : Type} {source : Space α} {target : Space β}
    (function : α → β) (measurable : MeasurableMap source target function) :
    ∀ measures : List (Measure source),
      (Measure.listSum measures).map function measurable =
        Measure.listSum (measures.map fun measure => measure.map function measurable)
  | [] => Measure.map_zero function measurable
  | _ :: rest =>
      (Measure.map_add _ _ function measurable).trans
        (congrArg _ (map_listSum function measurable rest))

/-- Relabelling the categories of a categorical law relabels its weights. -/
theorem categorical_map {ι κ : Type} (categories : List ι) (label : ι → κ)
    (weights : κ → NNReal) :
    (categorical categories fun category => weights (label category)).map label
        (MeasurableMap.from_discrete _ label) =
      categorical (categories.map label) weights := by
  have total : NNReal.additiveLaws.listSum ((categories.map label).map weights) =
      NNReal.additiveLaws.listSum (categories.map fun category => weights (label category)) := by
    rw [List.map_map]
    rfl
  unfold categorical
  rw [map_listSum, List.map_map, List.map_map]
  refine congrArg Measure.listSum (List.map_congr_left fun category _ => ?_)
  show (Measure.smul _ (Measure.dirac _ category)).map label _ =
    Measure.smul _ (Measure.dirac _ (label category))
  rw [Measure.map_smul, Measure.map_dirac]
  unfold categoricalShare
  rw [total]

private theorem map_constant (value : Nat)
    (measurable : MeasurableMap unitBorel (Space.discrete Nat) fun _ => value) :
    uniform01.map (fun _ => value) measurable = Measure.dirac _ value := by
  apply Measure.ext
  intro set setMeasurable
  rw [Measure.map_apply _ _ _ setMeasurable, Measure.dirac_apply _ _ setMeasurable]
  by_cases member : set value
  · rw [ite_eq_left member]
    have whole : Set.preimage (fun _ : UnitInterval => value) set = Set.univ :=
      Set.ext fun _ => ⟨fun _ => True.intro, fun _ => member⟩
    rw [whole, uniform01_univ]
  · rw [ite_eq_right member]
    have none : Set.preimage (fun _ : UnitInterval => value) set = Set.empty :=
      Set.ext fun _ => ⟨fun inside => member inside, fun inside => inside.elim⟩
    rw [none, Measure.empty_apply]

/-- The uniform draw pushed through the decoder is `law`. -/
theorem map_decode (weights : List NNReal)
    (measurable : MeasurableMap unitBorel (Space.discrete Nat) (decodeValue weights)) :
    uniform01.map (decodeValue weights) measurable = law weights := by
  unfold law
  split
  · next empty =>
      subst empty
      exact (map_congr measurable (MeasurableMap.constant _ _ 0) (funext fun _ => rfl)).trans
        (map_constant 0 _)
  · next nonempty =>
      haveI : NeZero weights.length :=
        ⟨fun zero => nonempty (List.eq_nil_of_length_eq_zero zero)⟩
      have index : MeasurableMap unitBorel (Space.discrete (Fin weights.length))
          (categoricalIndex (Lanes.fin weights.length) (draws weights) (lastLane weights)) :=
        MeasurableMap.comp_pair
          (map := fun draws point =>
            categoricalIndex (Lanes.fin weights.length) draws (lastLane weights) point)
          (categoricalIndex_measurable (Lanes.fin weights.length) (lastLane weights)
            (space := Space.discrete Unit))
          (MeasurableMap.constant unitBorel _ (draws weights)) (MeasurableMap.identity unitBorel)
      refine (map_congr measurable
        (MeasurableMap.comp (MeasurableMap.from_discrete (Space.discrete Nat) Fin.val) index)
        (funext (decodeValue_eq weights))).trans ?_
      refine (Measure.map_comp uniform01 _ Fin.val index
        (MeasurableMap.from_discrete _ Fin.val)).symm.trans ?_
      rw [map_categoricalIndex _ _ _ (fun zero => readTotalValue_ne_zero nonempty
        ((draws_total weights).symm.trans zero)) index, List.range_eq_range', ← finRange_map_val]
      exact categorical_map (List.finRange weights.length) Fin.val (readAt weights)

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

/-- The code's law at its weights is `law`. -/
@[trust_claim] theorem pick_law (interpretable : Interpretable pick)
    (input : (HigherOrder.environment [Weights]).Carrier) :
    (Problib.QuasiBorel.Probability.StandardBorel.toGiry (FirstOrder.standardBorel FirstOrder.nat)
      (interpret pick interpretable input)).val = law input.1 := by
  let unfolded : Interpretable
      (Phrase.bind (Phrase.ret summary) (Phrase.bind Uniform (Phrase.ret decoder))) :=
    interpretable
  have outer : interpret pick interpretable input =
      Problib.QuasiBorel.Probability.bind uniformLaw
        (Problib.QuasiBorel.Hom.comp (Problib.QuasiBorel.Probability.unit _)
          (Problib.QuasiBorel.Hom.comp (interpret decoder unfolded.2.2)
            (Problib.QuasiBorel.Space.pair (Problib.QuasiBorel.Hom.identity _)
              (Problib.QuasiBorel.Hom.constant _ _
                (interpret summary unfolded.1 input, input))))) :=
    (Categorical.interpret_ret_bind summary _ unfolded input).trans
      (interpret_bind_ret_apply Uniform decoder unfolded.2 _)
  rw [outer, Categorical.toGiry_bind_unit (FirstOrder.standardBorel FirstOrder.unitInterval)]
  show (Problib.QuasiBorel.Probability.StandardBorel.toGiry
    (FirstOrder.standardBorel FirstOrder.unitInterval) uniformLaw).val.map _ _ = _
  rw [HigherOrder.uniformLaw_toGiry]
  have same : (fun point => interpret decoder unfolded.2.2
      (point, (interpret summary unfolded.1 input, input))) = decodeValue input.1 :=
    funext fun point =>
      (congrArg (fun sum => interpret decoder unfolded.2.2 (point, (sum, input)))
        (interpret_summary unfolded.1 input)).trans (interpret_decoder _ point input.1)
  have measurable : MeasurableMap unitBorel (Space.discrete Nat) (decodeValue input.1) :=
    same ▸ (show MeasurableMap unitBorel (Space.discrete Nat) (fun point =>
        interpret decoder unfolded.2.2 (point, (interpret summary unfolded.1 input, input)))
      from Problib.QuasiBorel.Hom.measurable_of_standardBorel_real
        (FirstOrder.standardBorel FirstOrder.unitInterval)
        (Problib.QuasiBorel.Hom.comp (interpret decoder unfolded.2.2)
          (Problib.QuasiBorel.Space.pair (Problib.QuasiBorel.Hom.identity _)
            (Problib.QuasiBorel.Hom.constant _ _ (interpret summary unfolded.1 input, input)))))
  exact (map_congr _ measurable same).trans (map_decode input.1 measurable)

/-! ### Agreement with the static draw -/

section Static

variable (count : Nat) [NeZero count]

private theorem flatMap_single {extent : Nat} :
    ∀ coordinates : List (Fin extent),
      coordinates.flatMap (fun coordinate => [(coordinate, ())]) =
        coordinates.map fun coordinate => (coordinate, ())
  | [] => rfl
  | coordinate :: rest => congrArg ((coordinate, ()) :: ·) (flatMap_single rest)

omit [NeZero count] in
private theorem enumerate_single :
    Shape.enumerate [count] = (List.finRange count).map fun coordinate => (coordinate, ()) :=
  flatMap_single _

omit [NeZero count] in
private theorem enumerate_labels :
    (Shape.enumerate [count]).map (fun lane => lane.1.val) = List.range count := by
  rw [enumerate_single, List.map_map, List.range_eq_range', ← finRange_map_val]
  rfl

/-- The weights the static draw reads are the ones `law` reads at the list of
its weights in lane order. -/
private theorem laneWeights_readAt (weights : Shape.Index [count] → NNReal)
    (lane : Shape.Index [count]) :
    laneWeights count weights lane =
      readAt ((Shape.enumerate [count]).map weights) lane.1.val := by
  classical
  unfold laneWeights readAt
  show (if laneTotal count weights = NNReal.zero then fun _ => NNReal.one else weights) lane =
    if laneTotal count weights = NNReal.zero then NNReal.one else _
  by_cases zero : laneTotal count weights = NNReal.zero
  · rw [ite_eq_left zero, ite_eq_left zero]
  · rw [ite_eq_right zero, ite_eq_right zero, enumerate_single]
    obtain ⟨coordinate, ⟨⟩⟩ := lane
    simp

/-- At `count` lanes, `law` at the weights in lane order is the static draw's
law with each lane read as its position. -/
@[trust_claim] theorem law_lanes (weights : Shape.Index [count] → NNReal) :
    law ((Shape.enumerate [count]).map weights) =
      (laneDraw count weights).map (fun lane => lane.1.val)
        (MeasurableMap.from_discrete _ _) := by
  have nonempty : (Shape.enumerate [count]).map weights ≠ [] :=
    fun empty => (indexLanes count).nonempty (List.map_eq_nil_iff.mp empty)
  have length : ((Shape.enumerate [count]).map weights).length = count := by
    rw [List.length_map, enumerate_single, List.length_map, List.length_finRange]
  rw [laneDraw_categorical]
  have reads : laneWeights count weights = fun lane =>
      readAt ((Shape.enumerate [count]).map weights) lane.1.val :=
    funext (laneWeights_readAt count weights)
  rw [reads]
  refine Eq.trans ?_ (categorical_map (indexLanes count).list (fun lane => lane.1.val)
    (readAt ((Shape.enumerate [count]).map weights))).symm
  unfold law
  rw [ite_eq_right nonempty, length]
  exact congrArg (categorical · _) (enumerate_labels count).symm

/-- The runtime draw at the weights in lane order has the static code's law,
with each lane read as its position. -/
@[trust_claim] theorem pick_static {context : Ctx}
    (weights : Val context (.tensor [count] .nnreal))
    (interpretable : Interpretable pick) (codeInterpretable : Interpretable (code count weights))
    (input : (HigherOrder.environment context).Carrier) :
    (Problib.QuasiBorel.Probability.StandardBorel.toGiry (FirstOrder.standardBorel FirstOrder.nat)
      (interpret pick interpretable
        ((Shape.enumerate [count]).map (interpret weights codeInterpretable.1 input), ()))).val =
      (Problib.QuasiBorel.Probability.StandardBorel.toGiry
        (FirstOrder.standardBorel (FirstOrder.index [count]))
        (interpret (code count weights) codeInterpretable input)).val.map
        (fun lane => lane.1.val) (MeasurableMap.from_discrete _ _) := by
  rw [pick_law, Categorical.code_law, HigherOrder.categoricalValue_toGiry]
  exact law_lanes count _

end Static

end RePPL.Distributions.Categorical.Runtime
