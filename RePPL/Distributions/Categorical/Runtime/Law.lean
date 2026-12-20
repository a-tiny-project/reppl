module
import RePPL.Ch.Syntax.EvalSimp
import RePPL.Ch.Meaning.Safe.TacticAttr
meta import RePPL.Ch.Meaning.Safe.TacticAttr

public import RePPL.Distributions.Categorical.Runtime.Code
public import RePPL.Ch.Surface.Derived.ListLaw
public import RePPL.Ch.Meaning.FirstOrder.List
public import RePPL.Distributions.Categorical.Law
public import RePPL.Ch.Meaning.Safe.Relation
public import RePPL.Ch.Meaning.Safe.Meaning
public import RePPL.Ch.Meaning.Safe.Build
meta import Trust.Claim

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! # The law of the runtime categorical draw

The decoder's meaning is a scan over the weights (`meaning_decoder`), which
is Probability's interval pick `pickLane` over the positions (`scanValue_pick`). At
a nonempty list the uniform draw pushed through it is the categorical law of the
weights the draw reads (`map_decode`), by `map_categoricalIndex` on the lanes
`Fin n`, and on the empty list it is the Dirac law at zero. So the code's law is
`law` at its weights (`pick_law`).
-/

set_option autoImplicit false

namespace RePPL.Distributions.Categorical.Runtime.Law

open Probability Probability.Measure Probability.Measure.Real Probability.Real Probability.Real.Construction
open Probability.Analysis Probability.Inference
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Lanes RePPL.Ch.Carrier.Base RePPL.Ch.Syntax
open Meaning.Space.Primitive (uniformLaw)

/-! ### The code's meaning as a function -/

/-- The weight the scan reads: the weight at a positive total, one otherwise. -/
noncomputable def readWith (positive : Bool) (weight : NNReal) : NNReal :=
  bif positive then weight else (NNReal.ofRat 1 (by decide))

/-- One test of the scan, on its state. -/
noncomputable def stepValue (threshold : Carrier) (positive : Bool) (weight : NNReal)
    (state : (Nat × NNReal) × Nat) : (Nat × NNReal) × Nat :=
  ((state.1.1 + 1, NNReal.add state.1.2 (readWith positive weight)),
    bif base.lt threshold (NNReal.toReal state.1.2) then state.2
    else bif base.lt threshold
        (NNReal.toReal (NNReal.add state.1.2 (readWith positive weight))) then state.1.1
      else state.2)

/-- The summary's value: the total weight and the count. -/
noncomputable def summaryValue (weights : List NNReal) : NNReal × Nat :=
  weights.foldr (fun weight sum => (NNReal.add sum.1 weight, sum.2 + 1))
    ((NNReal.ofRat 0 (by decide)), 0)

/-- The total of the weights the scan reads. -/
noncomputable def readTotalValue (positive : Bool) (weights : List NNReal) : NNReal :=
  weights.foldr (fun weight sum => NNReal.add sum (readWith positive weight))
    ((NNReal.ofRat 0 (by decide)))

/-- The decoder's value at a draw and a list of weights. -/
noncomputable def decodeValue (weights : List NNReal) (point : UnitInterval) : Nat :=
  let positive := base.lt (base.rat 0) (NNReal.toReal (summaryValue weights).1)
  let threshold := Dedekind.mul point.val (NNReal.toReal (readTotalValue positive weights))
  (weights.reverse.foldr (stepValue threshold positive)
    ((0, (NNReal.ofRat 0 (by decide))), (summaryValue weights).2 - 1)).2

/-! ### The scan is the interval pick -/

theorem realLt_of_lt {left right : Carrier} (below : Dedekind.lt left right) :
    base.lt left right = true := by
  show boolIndicator (fun value => Dedekind.lt value right) left = true
  simp only [boolIndicator, decide_eq_true_eq]
  exact below

theorem realLt_of_not_lt {left right : Carrier} (above : ¬Dedekind.lt left right) :
    base.lt left right = false := by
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
      lanes ≠ [] →
        lanes.map number = List.range' position lanes.length →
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
      cases base.lt threshold
        (NNReal.toReal (NNReal.add cumulative (readWith positive (raw lane)))) <;> rfl
  | lane :: next :: rest, position, cumulative, fallback, _, numbered, last, above => by
      have first : number lane = position := (List.cons.inj numbered).1
      have later : (next :: rest).map number = List.range' (position + 1) (next :: rest).length :=
        (List.cons.inj numbered).2
      rw [List.map_cons, List.foldl_cons]
      simp only [pickLane]
      by_cases below : Dedekind.lt threshold
          (NNReal.toReal (NNReal.add cumulative (readWith positive (raw lane))))
      · have step : stepValue threshold positive (raw lane)
              ((position, cumulative), number fallback) =
            ((position + 1, NNReal.add cumulative (readWith positive (raw lane))), position) := by
          unfold stepValue
          rw [realLt_of_not_lt above, realLt_of_lt below]
          rfl
        rw [step, ite_eq_left below, first]
        exact scan_keeps threshold positive _ _ _ position below
      · have step : stepValue threshold positive (raw lane)
              ((position, cumulative), number fallback) =
            ((position + 1, NNReal.add cumulative (readWith positive (raw lane))),
              number fallback) := by
          unfold stepValue
          rw [realLt_of_not_lt above, realLt_of_not_lt below]
          rfl
        rw [step, ite_eq_right below]
        exact scan_pick raw number threshold positive (next :: rest) (position + 1) _ fallback
          (List.cons_ne_nil _ _) later (by rw [last]; simp; omega) below

/-! ### The sums the code computes -/

private theorem literal_zero : (NNReal.ofRat 0 (by decide)) = NNReal.zero := NNReal.ofRat_zero

/-- The summary is the total weight and the count. -/
theorem summaryValue_eq (weights : List NNReal) :
    summaryValue weights = (Code.total weights, weights.length) := by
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
    readTotalValue true weights = Code.total weights := by
  induction weights with
  | nil => exact literal_zero
  | cons weight rest previous =>
      show NNReal.add (readTotalValue true rest) weight = _
      rw [previous]
      exact NNReal.add_comm _ _

/-- Whether the total of the weights is positive, as the code decides it. -/
noncomputable def signValue (weights : List NNReal) : Bool :=
  base.lt (base.rat 0) (NNReal.toReal (summaryValue weights).1)

theorem signValue_zero {weights : List NNReal} (zero : Code.total weights = NNReal.zero) :
    signValue weights = false := by
  apply realLt_of_not_lt
  rw [summaryValue_eq]
  show ¬Dedekind.lt (Dedekind.selection.ofRat 0) (NNReal.toReal (Code.total weights))
  rw [zero, NNReal.toReal_zero, Dedekind.ofRat_zero]
  exact Dedekind.lt_irrefl _

theorem signValue_positive {weights : List NNReal} (positive : Code.total weights ≠ NNReal.zero) :
    signValue weights = true := by
  apply realLt_of_lt
  rw [summaryValue_eq]
  show Dedekind.lt (Dedekind.selection.ofRat 0) (NNReal.toReal (Code.total weights))
  rw [Dedekind.ofRat_zero, ← NNReal.toReal_zero]
  exact (NNReal.zero_lt_iff_ne_zero _).mpr positive

/-- The weight the scan reads at a position is the one `law` gives it. -/
theorem readWith_signValue (weights : List NNReal) (index : Fin weights.length) :
    readWith (signValue weights) (weights.get index) = Code.readAt weights index.val := by
  unfold Code.readAt
  by_cases zero : Code.total weights = NNReal.zero
  · rw [signValue_zero zero, ite_eq_left zero]
    exact NNReal.ofRat_one
  · rw [signValue_positive zero, ite_eq_right zero]
    show weights.get index = _
    simp

/-- On a nonempty list the total the scan reads is positive. -/
theorem readTotalValue_ne_zero {weights : List NNReal} (nonempty : weights ≠ []) :
    readTotalValue (signValue weights) weights ≠ NNReal.zero := by
  by_cases zero : Code.total weights = NNReal.zero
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
  ((), Code.readAt weights lane.val)

/-- The last lane, the pick's fallback. -/
def lastLane (weights : List NNReal) [NeZero weights.length] : Fin weights.length :=
  ⟨weights.length - 1, Nat.sub_lt (Nat.pos_of_neZero _) Nat.one_pos⟩

theorem draws_total (weights : List NNReal) [NeZero weights.length] :
    totalWeight (Lanes.fin weights.length) (draws weights) =
      readTotalValue (signValue weights) weights := by
  rw [readTotalValue_eq,
    ← congrArg (List.map (readWith (signValue weights))) (finRange_map_get weights), List.map_map]
  show NNReal.additiveLaws.listSum
      ((List.finRange weights.length).map fun lane => Code.readAt weights lane.val) = _
  congr 1
  exact List.map_congr_left fun lane _ => (readWith_signValue weights lane).symm

/-- On a nonempty list the decoder is the interval pick over its lanes. -/
theorem decodeValue_eq (weights : List NNReal) [NeZero weights.length] (point : UnitInterval) :
    decodeValue weights point =
      (categoricalIndex (Lanes.fin weights.length) (draws weights) (lastLane weights)
        point).val := by
  have nonempty : weights ≠ [] := List.ne_nil_of_length_pos (Nat.pos_of_neZero _)
  have positive := readTotalValue_ne_zero nonempty
  have start : (summaryValue weights).2 - 1 = (lastLane weights).val := by
    rw [summaryValue_eq]
    rfl
  have above : ¬Dedekind.lt
      (Dedekind.mul point.val (NNReal.toReal (readTotalValue (signValue weights) weights)))
      (NNReal.toReal ((NNReal.ofRat 0 (by decide)))) := by
    rw [literal_zero, NNReal.toReal_zero]
    exact fun below =>
      Dedekind.not_le_of_lt below
        (Dedekind.mul_nonnegative point.property.1 (readTotalValue _ weights).property)
  have scanned := scan_pick weights.get Fin.val _ (signValue weights) (List.finRange weights.length)
    0 ((NNReal.ofRat 0
      (by decide))) (lastLane weights) (Lanes.fin weights.length).nonempty
    (by rw [List.length_finRange]; exact finRange_map_val _) (by simp [lastLane]) above
  rw [finRange_map_get] at scanned
  show (weights.reverse.foldr
      (stepValue
        (Dedekind.mul point.val (NNReal.toReal (readTotalValue (signValue weights) weights)))
        (signValue weights))
      ((0, (NNReal.ofRat 0 (by decide))), (summaryValue weights).2 - 1)).2 = _
  rw [List.foldr_reverse, start, scanned]
  congr 1
  rw [literal_zero, Law.pickLane_scale _ positive point.val (lastLane weights) NNReal.zero,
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

private theorem map_listSum {α β : Type} {source : Space α} {target : Space β} (function : α → β)
    (measurable : MeasurableMap source target function) :
    ∀ measures : List (Measure source),
      (Measure.listSum measures).map function measurable =
        Measure.listSum (measures.map fun measure => measure.map function measurable)
  | [] => Measure.map_zero function measurable
  | _ :: rest =>
      (Measure.map_add _ _ function measurable).trans
        (congrArg _ (map_listSum function measurable rest))

/-- Relabelling the categories of a categorical law relabels its weights. -/
theorem categorical_map {ι κ : Type} (categories : List ι) (label : ι → κ) (weights : κ → NNReal) :
    (categorical categories fun category => weights (label category)).map label
        (MeasurableMap.from_discrete _ label) = categorical (categories.map label) weights := by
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
    have whole : Set.preimage (fun _ : UnitInterval => value) set = Set.univ := Set.ext fun _ =>
      ⟨fun _ => True.intro, fun _ => member⟩
    rw [whole, uniform01_univ]
  · rw [ite_eq_right member]
    have none : Set.preimage (fun _ : UnitInterval => value) set = Set.empty := Set.ext fun _ =>
      ⟨fun inside => member inside, fun inside => inside.elim⟩
    rw [none, Measure.empty_apply]

/-- The decoder is measurable at every list of weights. -/
theorem decodeValue_measurable (weights : List NNReal) :
    MeasurableMap unitBorel (Space.discrete Nat) (decodeValue weights) := by
  cases weights with
  | nil => exact MeasurableMap.constant _ _ 0
  | cons weight rest =>
      haveI : NeZero (weight :: rest).length := ⟨by simp⟩
      have index : MeasurableMap unitBorel (Space.discrete (Fin (weight :: rest).length))
          (categoricalIndex (Lanes.fin (weight :: rest).length) (draws (weight :: rest))
            (lastLane (weight :: rest))) :=
        MeasurableMap.comp_pair
          (map := fun draws point =>
            categoricalIndex (Lanes.fin (weight :: rest).length) draws (lastLane (weight :: rest))
              point)
          (categoricalIndex_measurable (Lanes.fin (weight :: rest).length)
            (lastLane (weight :: rest)) (space := Space.discrete Unit))
          (MeasurableMap.constant unitBorel _ (draws (weight :: rest)))
          (MeasurableMap.identity unitBorel)
      have result : MeasurableMap unitBorel (Space.discrete Nat) (fun point =>
          (categoricalIndex (Lanes.fin (weight :: rest).length) (draws (weight :: rest))
            (lastLane (weight :: rest)) point).val) :=
        MeasurableMap.comp (MeasurableMap.from_discrete (Space.discrete Nat) Fin.val) index
      have same := funext (decodeValue_eq (weight :: rest))
      intro region measurable
      rw [same]
      exact result measurable

/-- The uniform draw pushed through the decoder is `law`. -/
theorem map_decode (weights : List NNReal)
    (measurable : MeasurableMap unitBorel (Space.discrete Nat) (decodeValue weights)) :
    uniform01.map (decodeValue weights) measurable = Code.law weights := by
  unfold Code.law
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
      exact categorical_map (List.finRange weights.length) Fin.val (Code.readAt weights)

/-! ### The law on the new core -/

open Meaning (Safe)
open Meaning.Safe.Meaning (meaning)

theorem summary_safe : Safe Code.summary Measure.Set.univ := Safe.of_pure rfl _

theorem decoder_safe : Safe Code.decoder Measure.Set.univ := Safe.of_pure rfl _

theorem nnrealList_related (weights : List NNReal) :
    Meaning.Space.Relation.Related Code.Weights
      (Meaning.FirstOrder.List.encode (element := .real .nonneg) weights)
      (Surface.Derived.ListLaw.denoteEncode base (.real .nonneg) weights) := by
  induction weights with
  | nil =>
      erw [Meaning.FirstOrder.List.encode_nil (.real .nonneg)]
      erw [← Surface.Derived.ListLaw.eval_nilValue base (context := []) (element := .real .nonneg) rfl (())]
      simp only [Surface.Derived.List.nilValue, Surface.Derived.Declared.Term.construct,
        Surface.Derived.Declared.Term.inject, phrase_eval]
      apply Tree.Lift.node (signature := List.Schema.signature) (sort := 0) ⟨0, by decide⟩ rfl
      intro index
      exact index.elim0
  | cons weight rest related =>
      erw [Meaning.FirstOrder.List.encode_cons (.real .nonneg)]
      have rawCons := Surface.Derived.ListLaw.eval_consValue base
        (head := Val.var (context := [.real .nonneg, Code.Weights]) .head)
        (tail := Val.var (.tail .head)) rfl
        (weight, Surface.Derived.ListLaw.denoteEncode base (.real .nonneg) rest, ())
      simp only [phrase_eval, Var.get] at rawCons
      erw [Surface.Derived.ListLaw.denoteDecode_encode] at rawCons
      erw [← rawCons]
      simp only [Surface.Derived.List.consValue, Surface.Derived.Declared.Term.construct,
        Surface.Derived.Declared.Term.inject, phrase_eval, Var.get]
      apply Tree.Lift.node (signature := List.Schema.signature) (sort := 0) ⟨1, by decide⟩ rfl
      intro index
      obtain ⟨index, bound⟩ := index
      cases index with
      | zero => exact related
      | succ index => change index + 1 < 1 at bound; omega

private theorem eval_reversed (input : Env base Code.Thresholded) :
    Code.reversed.eval base rfl input =
      Surface.Derived.ListLaw.denoteEncode base (.real .nonneg)
        (Surface.Derived.ListLaw.denoteDecode base (.real .nonneg) input.2.2.2.2.1).reverse := by
  let xs := input.2.2.2.2.1
  simp only [Code.reversed, phrase_eval, Var.get]
  change (Functions.List.reverseFn (α := .real .nonneg)).eval base rfl input xs = _
  have eq := Functions.List.reverseFn_eval input (α := .real .nonneg) rfl
    (Surface.Derived.ListLaw.denoteDecode base (.real .nonneg) xs)
  rw [Surface.Derived.ListLaw.denoteEncode_decode] at eq
  exact eq

private theorem eval_scan (input : Env base Code.Thresholded) :
    Code.scan.eval base rfl input =
      ((Surface.Derived.ListLaw.denoteDecode base (.real .nonneg) input.2.2.2.2.1).reverse.foldr
        (stepValue (NNReal.toReal input.1) input.2.1)
        (((0 : Nat), (NNReal.ofRat 0 (by decide))), Nat.sub input.2.2.2.1.2 1)).2 := by
  have projection : Code.scan.eval base rfl input =
      ((Val.listFold (.lam (.lam Code.scanStep)) Code.scanStart Code.reversed).eval base rfl
        input).2 := by simp only [Code.scan, phrase_eval]
  rw [projection, Surface.Derived.ListLaw.eval_foldValue base rfl rfl rfl, eval_reversed,
    Surface.Derived.ListLaw.denoteDecode_encode]
  simp only [Code.scanStart, phrase_eval, Var.get, Ty.share, LiteralForm.denote, BinaryOp.eval]
  apply congrArg Prod.snd
  apply congrArg (fun step => List.foldr step _ _)
  funext weight state
  rcases state with ⟨⟨index, cumulative⟩, chosen⟩
  rcases input with ⟨threshold, live, point, tally, weights, tail⟩
  cases live <;>
    simp only [Code.scanStep, ↓Val.eval_ite, phrase_eval, Var.get, BinaryOp.eval,
      LiteralForm.denote, stepValue, readWith, cond] <;>
    rfl

private theorem eval_readTotal (input : Env base Code.Signed) :
    Code.readTotal.eval base rfl input =
      readTotalValue input.1
        (Surface.Derived.ListLaw.denoteDecode base (.real .nonneg) input.2.2.2.1) := by
  change (Surface.Derived.List.foldValue _ _ _).eval base _ _ = _
  rw [Surface.Derived.ListLaw.eval_foldValue base rfl rfl rfl]
  simp only [phrase_eval, Var.get]
  apply congrArg (fun step => List.foldr step _ _)
  funext weight sum
  rcases input with ⟨live, point, tally, weights, tail⟩
  cases live <;> simp only [phrase_eval, BinaryOp.eval, LiteralForm.denote, readWith, cond] <;> rfl

private theorem eval_threshold (input : Env base Code.Signed) :
    NNReal.toReal (Code.threshold.eval base rfl input) =
      Dedekind.mul input.2.1.val
        (NNReal.toReal (readTotalValue input.1
          (Surface.Derived.ListLaw.denoteDecode base (.real .nonneg) input.2.2.2.1))) := by
  simp only [Code.threshold, phrase_eval, Var.get, UnaryOp.eval, BinaryOp.eval]
  change Dedekind.mul input.2.1.val (NNReal.toReal (Code.readTotal.eval base rfl input)) = _
  rw [eval_readTotal]

private theorem eval_decoder (point : UnitInterval) (weights : List NNReal) :
    Code.decoder.eval base rfl
        (point,
          (summaryValue weights,
            (Surface.Derived.ListLaw.denoteEncode base (.real .nonneg) weights, ()))) =
      decodeValue weights point := by
  let drawn : Env base Code.Drawn :=
    (point,
      (summaryValue weights,
        (Surface.Derived.ListLaw.denoteEncode base (.real .nonneg) weights, ())))
  let sign := Code.positive.eval base rfl drawn
  have signed : sign = base.lt (base.rat 0) (NNReal.toReal (summaryValue weights).1) := by
    simp only [sign, drawn, Code.positive, phrase_eval, Var.get, BinaryOp.eval] <;>
      rfl
  simp only [Code.decoder, Ty.share, phrase_eval]
  refine (eval_scan (Code.threshold.eval base rfl (sign, drawn), (sign, drawn))).trans ?_
  rw [eval_threshold, signed]
  simp only [drawn]
  erw [Surface.Derived.ListLaw.denoteDecode_encode]
  rfl

/-- The summary reads the weights' total and count. -/
theorem meaning_summary (input : (Meaning.Space.Types.environment [Code.Weights]).Carrier) :
    meaning Code.summary summary_safe input =
      summaryValue (Meaning.FirstOrder.List.decode (element := .real .nonneg) input.1) := by
  rw [Safe.Meaning.meaning_apply]
  have listRelated :=
    nnrealList_related (Meaning.FirstOrder.List.decode (element := .real .nonneg) input.1)
  rw [Meaning.FirstOrder.List.encode_decode] at listRelated
  have related := Safe.Relation.meaningOn_related Code.summary rfl Measure.Set.univ summary_safe
    ⟨input, trivial⟩
    (Surface.Derived.ListLaw.denoteEncode base (.real .nonneg)
        (Meaning.FirstOrder.List.decode (element := .real .nonneg) input.1),
      ())
    ⟨listRelated, trivial⟩
  refine (Prod.ext related.1 related.2).trans ?_
  change (Surface.Derived.List.foldValue _ _ _).eval base _ _ = _
  rw [Surface.Derived.ListLaw.eval_foldValue base rfl rfl rfl]
  simp only [phrase_eval, Var.get, Surface.Derived.ListLaw.denoteDecode_encode base (.real .nonneg)]
  rfl

/-- The decoder reads the scan's position at the draw. -/
theorem meaning_decoder (point : UnitInterval) (weights : List NNReal) :
    meaning Code.decoder decoder_safe
        (point,
          (summaryValue weights,
            (Meaning.FirstOrder.List.encode (element := .real .nonneg) weights, ()))) =
      decodeValue weights point := by
  rw [Safe.Meaning.meaning_apply]
  have related := Safe.Relation.meaningOn_related Code.decoder rfl Measure.Set.univ decoder_safe
    ⟨(point,
        (summaryValue weights,
          (Meaning.FirstOrder.List.encode (element := .real .nonneg) weights, ()))),
      trivial⟩
    (point,
      (summaryValue weights,
        (Surface.Derived.ListLaw.denoteEncode base (.real .nonneg) weights, ())))
    ⟨rfl, ⟨⟨rfl, rfl⟩, ⟨nnrealList_related weights, trivial⟩⟩⟩
  exact related.trans (eval_decoder point weights)

theorem drawn_safe : Safe (Phrase.bind Uniform (Phrase.ret Code.decoder)) Measure.Set.univ :=
  Safe.Meaning.bind_safe Uniform (Phrase.ret Code.decoder) (Safe.prim _ Safe.argsNil)
    (Safe.ret (Safe.of_pure (phrase := Code.decoder) rfl _))

/-- The draw is safe everywhere: its summary and decoder are pure, and its one
draw is the uniform. -/
@[safe_rule, trust_claim] theorem pick_safe : Safe Code.pick Measure.Set.univ :=
  Safe.Meaning.bind_safe (Phrase.ret Code.summary) (Phrase.bind Uniform (Phrase.ret Code.decoder))
    (Safe.ret summary_safe)
    (Safe.Meaning.bind_safe Uniform (Phrase.ret Code.decoder) (Safe.prim _ Safe.argsNil)
      (Safe.ret (Safe.of_pure (phrase := Code.decoder) rfl _)))

/-- The code's law at its weights is `law`. -/
@[trust_claim] theorem pick_law (input : (Meaning.Space.Types.environment [Code.Weights]).Carrier) :
    (Probability.QuasiBorel.Probability.StandardBorel.toGiry
        (FirstOrder.standardBorel FirstOrder.nat) (meaning Code.pick pick_safe input)).val =
      Code.law (Meaning.FirstOrder.List.decode (element := .real .nonneg) input.1) := by
  have outer : meaning Code.pick pick_safe input =
      Probability.QuasiBorel.Probability.bind uniformLaw
        (Probability.QuasiBorel.Hom.comp (Probability.QuasiBorel.Probability.unit _)
          (Probability.QuasiBorel.Hom.comp (meaning Code.decoder decoder_safe)
            (Probability.QuasiBorel.Space.pair (Probability.QuasiBorel.Hom.identity _)
              (Probability.QuasiBorel.Hom.constant _ _
                (meaning Code.summary summary_safe input, input))))) := by
    refine (Safe.Meaning.bind_apply_everywhere (Phrase.ret Code.summary)
        (Phrase.bind Uniform (Phrase.ret Code.decoder)) pick_safe (Safe.ret summary_safe) drawn_safe
        input).trans
      ?_
    rw [Meaning.Space.Monad.Laws.sequence_apply,
      Safe.Rules.ret_everywhere_of Code.summary (Safe.ret summary_safe) summary_safe input]
    refine (Meaning.Space.Monad.Laws.pure_bind .prob _ _).trans ?_
    refine (Safe.Meaning.bind_apply_everywhere Uniform (Phrase.ret Code.decoder) drawn_safe
        (Safe.prim _ Safe.argsNil) (Safe.ret decoder_safe) _).trans
      ?_
    have uniform : ∀ point,
        meaning (Uniform (context := [Code.Summary, Code.Weights])) (Safe.prim _ Safe.argsNil)
            point = uniformLaw := fun point =>
              Safe.Rules.prim_apply .uniform .argsNil _ Safe.argsNil point
    have returned : meaning (Phrase.ret Code.decoder) (Safe.ret decoder_safe) =
        Probability.QuasiBorel.Hom.comp (Meaning.Space.Monad.Laws.unit .prob _)
          (meaning Code.decoder decoder_safe) := Probability.QuasiBorel.Hom.ext fun point =>
      Safe.Rules.ret_everywhere_of Code.decoder _ decoder_safe point
    rw [Meaning.Space.Monad.Laws.sequence_apply, uniform, returned]
    rfl
  rw [outer, Law.toGiry_bind_unit (FirstOrder.standardBorel (FirstOrder.real .unitInterval))]
  show (Probability.QuasiBorel.Probability.StandardBorel.toGiry
        (FirstOrder.standardBorel (FirstOrder.real .unitInterval)) uniformLaw).val.map
      _ _ = _
  rw [Meaning.Space.Primitive.uniformLaw_toGiry]
  have same : (fun point =>
        meaning Code.decoder decoder_safe
          (point, (meaning Code.summary summary_safe input, input))) =
      decodeValue (Meaning.FirstOrder.List.decode (element := .real .nonneg) input.1) :=
    funext fun point =>
      (congrArg (fun sum => meaning Code.decoder decoder_safe (point, (sum, input)))
          (meaning_summary input)).trans
        (by
          cases input with
          | mk weights tail =>
              cases tail
              simpa only [Meaning.FirstOrder.List.encode_decode] using (meaning_decoder point
                (Meaning.FirstOrder.List.decode (element := .real .nonneg) weights)))
  have measurable : MeasurableMap unitBorel (Space.discrete Nat)
      (decodeValue (Meaning.FirstOrder.List.decode (element := .real .nonneg) input.1)) :=
    same ▸ (show MeasurableMap unitBorel (Space.discrete Nat) (fun point =>
        meaning Code.decoder decoder_safe (point, (meaning Code.summary summary_safe input, input)))
      from Probability.QuasiBorel.Hom.measurable_of_standardBorel_real
        (FirstOrder.standardBorel (FirstOrder.real .unitInterval))
        (Probability.QuasiBorel.Hom.comp (meaning Code.decoder decoder_safe)
          (Probability.QuasiBorel.Space.pair (Probability.QuasiBorel.Hom.identity _)
            (Probability.QuasiBorel.Hom.constant _ _ (meaning Code.summary summary_safe input, input)))))
  exact (map_congr _ measurable same).trans
    (map_decode (Meaning.FirstOrder.List.decode (element := .real .nonneg) input.1) measurable)

/-! ### Agreement with the static draw -/

section Static

variable (count : Nat) [NeZero count]

private theorem flatMap_single {extent : Nat} :
    ∀ coordinates : List (Fin extent),
      coordinates.flatMap (fun coordinate => [(coordinate, ())]) = coordinates.map fun coordinate =>
        (coordinate, ())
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
    Law.laneWeights count weights lane =
      Code.readAt ((Shape.enumerate [count]).map weights) lane.1.val := by
  classical
  unfold Law.laneWeights Code.readAt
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
    Code.law ((Shape.enumerate [count]).map weights) =
      (laneDraw count weights).map (fun lane => lane.1.val) (MeasurableMap.from_discrete _ _) := by
  have nonempty : (Shape.enumerate [count]).map weights ≠ [] := fun empty =>
    (indexLanes count).nonempty (List.map_eq_nil_iff.mp empty)
  have length : ((Shape.enumerate [count]).map weights).length = count := by
    rw [List.length_map, enumerate_single, List.length_map, List.length_finRange]
  rw [Law.laneDraw_categorical]
  have reads : Law.laneWeights count weights =
      fun lane => Code.readAt ((Shape.enumerate [count]).map weights) lane.1.val :=
    funext (laneWeights_readAt count weights)
  rw [reads]
  refine Eq.trans ?_
    (categorical_map (indexLanes count).list (fun lane => lane.1.val)
      (Code.readAt ((Shape.enumerate [count]).map weights))).symm
  unfold Code.law
  rw [ite_eq_right nonempty, length]
  exact congrArg (categorical · _) (enumerate_labels count).symm

/-- The runtime draw at weights in lane order has the safe static code's
law, with each lane read as its position. Both programs and the weights carry
their own safety facts. -/
@[trust_claim] theorem pick_static {context : Ctx}
    (weights : Val context (.tensor [count] (.real .nonneg))) (weightsSafe : Safe weights Set.univ)
    (pickSafe : Safe Code.pick Set.univ) (codeSafe : Safe (Code.code count weights) Set.univ)
    (input : (Meaning.Space.Types.environment context).Carrier) :
    (Probability.QuasiBorel.Probability.StandardBorel.toGiry
        (FirstOrder.standardBorel FirstOrder.nat)
        (meaning Code.pick pickSafe
          (Meaning.FirstOrder.List.encode
              ((Shape.enumerate [count]).map (meaning weights weightsSafe input)),
            ()))).val =
      (Probability.QuasiBorel.Probability.StandardBorel.toGiry
          (FirstOrder.standardBorel (FirstOrder.index [count]))
          (meaning (Code.code count weights) codeSafe input)).val.map
        (fun lane => lane.1.val) (MeasurableMap.from_discrete _ _) := by
  rw [pick_law, Law.code_law weights weightsSafe codeSafe,
    Meaning.Space.Primitive.categoricalValue_toGiry]
  rw [Meaning.FirstOrder.List.decode_encode]
  exact law_lanes count _

end Static

end RePPL.Distributions.Categorical.Runtime.Law
