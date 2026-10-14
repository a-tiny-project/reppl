import RePPL.Ch.HigherOrder.MemoChain.Cache
import RePPL.Ch.HigherOrder.Simulate
import RePPL.Ch.HigherOrder.Simulate.Realizes
import RePPL.Examples.PitmanYor.RuntimeSeat
import RePPL.Examples.PitmanYor.Urn
import Trust.Claim

/-! # The runtime seat realizes the Pitman–Yor urn

At a valid seating the seat factors, as runtime weights (`seatFactors`), sum to
one, so the runtime categorical law at them is the Pitman–Yor draw kernel
(`law_seatFactors`). The runtime seat draw at a strength `θ` and a discount `d`
read from the environment therefore realizes the Pitman–Yor urn at their values,
with appending the drawn label as the incorporation and the seating as its own
statistic (`seatDraw_realizes`), so a fold of it from the empty seating has the
Pitman–Yor history law (`pyPartition`).
-/

set_option autoImplicit false

namespace RePPL.Examples.PitmanYor

open RePPL.Ch RePPL.Ch.Semantics RePPL.Ch.HigherOrder
open Problib.Measure Problib.Measure.Exchangeable Problib.Analysis
open Problib.Real Problib.Real.Construction.Dedekind
open RePPL.Distributions.Categorical.Runtime
open scoped Problib.Real.Grind

noncomputable section

/-- The seat factors as runtime weights: one per open table and one for the
next. -/
abbrev seatFactors (θ d : selection.Carrier) (z : List Nat) : List NNReal :=
  (List.range (tables z + 1)).map fun a => NNReal.ofReal (seatFactor θ d z a)

private theorem toReal_partial {θ d : selection.Carrier} (regime : InfinitePY θ d)
    {z : List Nat} (valid : Valid z) : ∀ count,
    NNReal.toReal (NNReal.additiveLaws.listSum ((List.range count).map fun a =>
      NNReal.ofReal (seatFactor θ d z a))) = factorSum θ d z count
  | 0 => Problib.Real.Grind.zero_eq
  | count + 1 => by
      rw [List.range_succ, List.map_append, NNReal.additiveLaws.listSum_append]
      show NNReal.toReal (NNReal.add _ (NNReal.add (NNReal.ofReal (seatFactor θ d z count))
        NNReal.zero)) = factorSum θ d z count + seatFactor θ d z count
      rw [NNReal.toReal_add, NNReal.toReal_add, toReal_partial regime valid count,
        NNReal.toReal_ofReal (seatFactor_nonnegative regime valid count), NNReal.toReal_zero,
        add_zero]
      rfl

/-- Past the next table the partial sums of the seat factors stay at one. -/
theorem factorSum_beyond {θ d : selection.Carrier} (regime : InfinitePY θ d) {z : List Nat}
    (valid : Valid z) : ∀ extra, factorSum θ d z (tables z + 1 + extra) = 1
  | 0 => factorSum_total regime valid
  | extra + 1 => by
      show factorSum θ d z (tables z + 1 + extra) + seatFactor θ d z (tables z + 1 + extra) = 1
      rw [factorSum_beyond regime valid extra, seatFactor_beyond θ d (by omega)]
      grind

/-- At a valid seating, a runtime categorical law whose weights are the seat
factors, at least through the next table, is the Pitman–Yor draw kernel. -/
@[trust_claim] theorem law_of_reads {θ d : selection.Carrier} (regime : InfinitePY θ d)
    {z : List Nat} (valid : Valid z) {w : List NNReal} (long : tables z + 1 ≤ w.length)
    (reads : ∀ a (below : a < w.length), w[a] = NNReal.ofReal (seatFactor θ d z a)) :
    law w = pyKernel θ d z := by
  have listed : w = (List.range w.length).map fun a => NNReal.ofReal (seatFactor θ d z a) :=
    List.ext_getElem (by rw [List.length_map, List.length_range]) fun a below _ => by
      rw [List.getElem_map, List.getElem_range, reads a below]
  have summed : total w = NNReal.one := by
    rw [listed]
    obtain ⟨extra, length⟩ := Nat.exists_eq_add_of_le long
    exact NNReal.ext ((toReal_partial regime valid w.length).trans
      ((length ▸ factorSum_beyond regime valid extra).trans Problib.Real.Grind.one_eq.symm))
  have nonempty : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  have read : ∀ a, a < w.length →
      Distributions.Categorical.Runtime.readAt w a = NNReal.ofReal (seatFactor θ d z a) := by
    intro a below
    unfold Distributions.Categorical.Runtime.readAt
    rw [ite_eq_right (by rw [summed]; exact NNReal.one_ne_zero), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem below, Option.getD_some, reads a below]
  have shareSum : NNReal.additiveLaws.listSum
      ((List.range w.length).map (Distributions.Categorical.Runtime.readAt w)) = NNReal.one := by
    rw [List.map_congr_left fun a member => read a (List.mem_range.mp member), ← listed]
    exact summed
  apply Measure.ext_of_atoms (fun a : Nat => a) (fun _ _ same => same)
    (fun _ => Space.discrete_measurable _)
  intro a
  change _ = (Measure.counting.withDensity fun a => ENNReal.ofReal (seatFactor θ d z a))
    (Set.singleton a)
  rw [Measure.withDensity_apply _ _ (Space.discrete_measurable _),
    ← Problib.Measure.lintegral_indicator _ _ (Space.discrete_measurable _), lintegral_discrete,
    ENNReal.tsum_eq_of_at_most_one_nonzero _ a fun other different => by
      rw [ennrealIndicator_of_not_mem (region := Set.singleton a) different, ENNReal.zero_mul],
    ennrealIndicator_of_mem (show Set.singleton a a from rfl),
    show Measure.counting (Set.singleton a) = ENNReal.one from Measure.counting_singleton a,
    ENNReal.mul_one]
  unfold law
  rw [ite_eq_right nonempty, categorical_apply]
  by_cases below : a < w.length
  · rw [ENNReal.additiveLaws.listSum_map_eq_single _ a List.nodup_range
      (List.mem_range.mpr below) _ fun other _ different => by
        show ENNReal.mul _ (Measure.dirac (Space.discrete Nat) other (Set.singleton a)) =
          ENNReal.zero
        rw [Measure.dirac_apply_of_not_mem (set := Set.singleton a) _ other
          (Space.discrete_measurable _) different, ENNReal.mul_zero],
      Measure.dirac_apply_of_mem (set := Set.singleton a) _ a (Space.discrete_measurable _) rfl,
      ENNReal.mul_one]
    unfold categoricalShare
    rw [shareSum, NNReal.div_one, read a below]
    rfl
  · rw [ENNReal.additiveLaws.listSum_map_eq_zero _ _ fun other member => by
        show ENNReal.mul _ (Measure.dirac (Space.discrete Nat) other (Set.singleton a)) =
          ENNReal.zero
        rw [Measure.dirac_apply_of_not_mem (set := Set.singleton a) _ other
          (Space.discrete_measurable _) (fun same => below (by
            rw [← show other = a from same]; exact List.mem_range.mp member)),
          ENNReal.mul_zero],
      seatFactor_beyond θ d (by omega)]
    exact ENNReal.ofReal_zero.symm

/-- At a valid seating the runtime categorical law at the seat factors is the
Pitman–Yor draw kernel. -/
@[trust_claim] theorem law_seatFactors {θ d : selection.Carrier} (regime : InfinitePY θ d)
    {z : List Nat} (valid : Valid z) : law (seatFactors θ d z) = pyKernel θ d z :=
  law_of_reads regime valid
    (by rw [seatFactors, List.length_map, List.length_range]; exact Nat.le_refl _)
    fun a below => by
      simp only [seatFactors, List.getElem_map, List.getElem_range]

/-! ### The seat draw's realization -/

section Realize

variable {Γ : Ctx}

/-- Append the drawn label to the seating beneath it. -/
def appendLabel : Val (.nat :: .list .nat :: Γ) (.list .nat) :=
  HigherOrder.appendAt (.var (.tail .head)) (.var .head)

theorem appendLabel_pure : Pure (appendLabel (Γ := Γ)) := rfl

theorem appendLabel_eval (label : Nat) (z : List Nat) (environment : Env base Γ) :
    (appendLabel (Γ := Γ)).eval base appendLabel_pure (label, z, environment) = z ++ [label] := by
  show z.foldr (fun head rest => head :: rest) [label] = z ++ [label]
  induction z with
  | nil => rfl
  | cons head rest induction => exact congrArg (head :: ·) induction

/-- At a valid seating the runtime seat draw is the runtime categorical law at
the seat factors, at the strength and discount the environment gives. -/
theorem seatDraw_kernel {e : FirstOrderContext Γ} {θ d : Val Γ .real} (θpure : Pure θ)
    (dpure : Pure d)
    (meaning : FirstOrderInterpretation (FirstOrderContext.cons (FirstOrder.list FirstOrder.nat) e)
      FirstOrder.nat (Distributions.Categorical.Runtime.call (Runtime.seatParameters θ d)))
    {z : List Nat} (valid : Valid z) (ρ : Env base Γ) :
    meaning.kernel (z, ρ) = law ((List.range (tables z + 1)).map fun table =>
      NNReal.ofReal (seatFactor (θ.eval base θpure ρ) (d.eval base dpure ρ) z table)) := by
  have first := call_kernel (Runtime.seatParameters_pure θpure dpure) meaning (z, ρ)
  rw [Runtime.seatParameters_eval θpure dpure z ρ,
    Runtime.seatWeights_valid valid (θ.eval base θpure ρ) (d.eval base dpure ρ)] at first
  exact first

/-- At a valid seating the runtime seat draw is the Pitman–Yor draw kernel at
the strength and discount the environment gives. -/
theorem seatDraw_law {e : FirstOrderContext Γ} {θ d : Val Γ .real} (θpure : Pure θ)
    (dpure : Pure d) (regime : ∀ ρ, InfinitePY (θ.eval base θpure ρ) (d.eval base dpure ρ))
    (ρ : Env base Γ) {z : List Nat} (valid : Valid z) :
    (⟨Runtime.seatCall_interpretable θpure dpure⟩ :
      FirstOrderInterpretation (FirstOrderContext.cons (FirstOrder.list FirstOrder.nat) e)
        FirstOrder.nat
        (Distributions.Categorical.Runtime.call (Runtime.seatParameters θ d))).kernel (z, ρ) =
      pyKernel (θ.eval base θpure ρ) (d.eval base dpure ρ) z :=
  (seatDraw_kernel (e := e) θpure dpure _ valid ρ).trans (law_seatFactors (regime ρ) valid)

/-- The runtime seat draw at a strength `θ` and a discount `d` read from the
environment realizes the Pitman–Yor urn at their values, through the seating
as its own statistic. -/
@[trust_claim] theorem seatDraw_realizes (e : FirstOrderContext Γ) {θ d : Val Γ .real}
    (θpure : Pure θ) (dpure : Pure d)
    (regime : ∀ ρ, InfinitePY (θ.eval base θpure ρ) (d.eval base dpure ρ)) :
    Realizes e (FirstOrder.list .nat) FirstOrder.nat
      (Distributions.Categorical.Runtime.call (Runtime.seatParameters θ d)) appendLabel
      (fun ρ => pyUrn (θ.eval base θpure ρ) (d.eval base dpure ρ))
      (fun ρ => pySampled (regime ρ)) (fun _ z => z) where
  drawI := ⟨Runtime.seatCall_interpretable θpure dpure⟩
  incPure := appendLabel_pure
  rep_measurable _ := MeasurableMap.identity _
  draw_law ρ _ valid := seatDraw_law (e := e) θpure dpure regime ρ valid
  inc_rep _ z label := appendLabel_eval label z _

/-- **The Pitman–Yor partition.** From the empty seating, the seating a fold of
the runtime seat draw builds over a list has the Pitman–Yor history law over the
list's length. -/
@[trust_claim] theorem pyPartition (e : FirstOrderContext Γ) {θ d : Val Γ .real}
    (θpure : Pure θ) (dpure : Pure d)
    (regime : ∀ ρ, InfinitePY (θ.eval base θpure ρ) (d.eval base dpure ρ)) {element : Ty}
    (oe : FirstOrder element) {ys : Val Γ (.list element)} (ysPure : Pure ys)
    (i : FirstOrderInterpretation e (FirstOrder.list FirstOrder.nat)
      (foldM (.ret .listNil)
        (simStep (Distributions.Categorical.Runtime.call (Runtime.seatParameters θ d))
          appendLabel) ys))
    (ρ : Env base Γ) :
    i.kernel ρ =
      ((pyUrn (θ.eval base θpure ρ) (d.eval base dpure ρ)).law (pySampled (regime ρ)) []
        (ys.eval base ysPure ρ).length).map toList
        (toList_measurable (Space.discrete Nat) (ys.eval base ysPure ρ).length) := by
  have initialI : FirstOrderInterpretation e (FirstOrder.list FirstOrder.nat) (.ret .listNil) :=
    ⟨trivial⟩
  have traced := (seatDraw_realizes e θpure dpure regime).foldM_trace_law oe initialI ysPure i ρ
    (fun seating => seating) (MeasurableMap.identity _)
    (fun seating label => appendLabel_eval label seating ρ) (by
      rw [FirstOrderInterpretation.kernel_ret_eval rfl initialI ρ]
      exact Measure.map_dirac _ _ _)
  exact (Measure.map_id _).symm.trans traced

end Realize

/-! ### The runtime seat against the static seat -/

section Static

variable {Γ : Ctx}

private theorem map_eq {α β : Type} {source : Space α} {target : Space β}
    {first second : Measure source} {before after : α → β}
    (beforeMeasurable : MeasurableMap source target before)
    (afterMeasurable : MeasurableMap source target after) (same : first = second)
    (agree : before = after) :
    first.map before beforeMeasurable = second.map after afterMeasurable := by
  subst same
  subst agree
  rfl

/-- Appendix D's seat: strength `1` and discount `1/2`. -/
theorem appendixRegime :
    InfinitePY (selection.ofRat 1) (selection.ofRat (1 / 2)) := by
  have half : selection.ofRat (1 / 2) = (1 : selection.Carrier) / 2 := by
    rw [ofRat_div]
    rfl
  have one : selection.ofRat 1 = (1 : selection.Carrier) := rfl
  unfold InfinitePY
  rw [half, one]
  exact ⟨by grind, by grind, by grind⟩

private theorem flatMap_single {extent : Nat} :
    ∀ coordinates : List (Fin extent),
      coordinates.flatMap (fun coordinate => [(coordinate, ())]) =
        coordinates.map fun coordinate => (coordinate, ())
  | [] => rfl
  | coordinate :: rest => congrArg ((coordinate, ()) :: ·) (flatMap_single rest)

private theorem enumerate_single (count : Nat) :
    Shape.enumerate [count] = (List.finRange count).map fun coordinate => (coordinate, ()) :=
  flatMap_single _

/-- Each static lane's weight is the seat factor at its position, at `θ = 1`,
`d = 1/2`. -/
theorem weightsAt_seatFactor (n : Nat) {z : List Nat} (valid : Valid z) (fits : z.length ≤ n)
    (lane : Lane n) :
    weightsAt n z lane = NNReal.ofReal
      (seatFactor (selection.ofRat 1) (selection.ofRat (1 / 2)) z lane.1.val) := by
  by_cases below : lane.1.val < tables z
  · rw [← Runtime.seatShare_seatFactor below, ← NNReal.ofReal_toReal (weightsAt n z lane),
      seatWeights_occupied valid lane below]
    rfl
  · by_cases next : lane.1.val = tables z
    · rw [next, ← Runtime.newShare_seatFactor, ← NNReal.ofReal_toReal (weightsAt n z lane),
        seatWeights_new valid fits lane next]
      rfl
    · rw [seatWeights_padding valid lane (by omega), seatFactor_beyond _ _ (by omega)]
      exact NNReal.ofReal_zero.symm

/-- A static draw's kernel: the lane draw at its weights. -/
private theorem code_kernel_apply {e : FirstOrderContext Γ} {count : Nat} [NeZero count]
    {weights : Val Γ (.tensor [count] .nnreal)} (pure : Pure weights)
    (i : FirstOrderInterpretation e (FirstOrder.index [count])
      (Distributions.Categorical.code count weights)) (ρ : Env base Γ) :
    i.kernel ρ = laneDraw count (weights.eval base pure ρ) := by
  rw [FirstOrderInterpretation.kernel_apply, lawMeasure_eq, Distributions.Categorical.code_law]
  refine (categoricalValue_toGiry count _).trans ?_
  exact congrArg (laneDraw count)
    (toAtomic_interpret_ofAtomic e (FirstOrder.tensor [count] FirstOrder.nnreal) weights pure
      i.interpretable.1 ρ)

/-- Appendix D's static seat draws the next table from the Pitman–Yor kernel at
`θ = 1`, `d = 1/2`, at every valid seating within its lanes. -/
@[trust_claim] theorem staticSeat_kernel (n : Nat) {e : FirstOrderContext Γ} {z : List Nat}
    (valid : Valid z) (fits : z.length ≤ n)
    (meaning : FirstOrderInterpretation (FirstOrderContext.cons (FirstOrder.list FirstOrder.nat) e)
      (FirstOrder.product FirstOrder.nat FirstOrder.unit) (choose n))
    (ρ : Env base Γ) :
    meaning.kernel (z, ρ) = (pyKernel (selection.ofRat 1) (selection.ofRat (1 / 2)) z).map
      (fun a => (a, ())) (MeasurableMap.from_discrete _ _) := by
  have weightsPure : Pure ((seatWeights n).rename (seatingScope (context := Γ))) :=
    (Phrase.admitted_rename _ _).trans (seatWeights_pure n)
  have read :
      ((seatWeights n).rename (seatingScope (context := Γ))).eval base weightsPure
        (z, ρ) = weightsAt n z := by
    rw [Phrase.eval_rename]
    rfl
  have lanes : law ((Shape.enumerate [n + 1]).map (weightsAt n z)) =
      pyKernel (selection.ofRat 1) (selection.ofRat (1 / 2)) z := by
    refine law_of_reads appendixRegime valid ?_ fun a below => ?_
    · rw [List.length_map, enumerate_single, List.length_map, List.length_finRange]
      have := valid.tables_le_length
      omega
    · rw [List.getElem_map, weightsAt_seatFactor n valid fits]
      congr 2
      simp [enumerate_single, List.getElem_map, List.getElem_finRange]
  have drawn : laneDraw (n + 1)
      (((seatWeights n).rename (seatingScope (context := Γ))).eval base weightsPure
        (z, ρ)) =
        laneDraw (n + 1) (weightsAt n z) := congrArg _ read
  refine (FirstOrderInterpretation.kernel_lift_apply meaning (z, ρ)).trans
    ((FirstOrderInterpretation.kernel_bind_ret (Γ := .list .nat :: Γ)
      (FirstOrder.index [n + 1])
      (value := .pair (.tensorIndex (laneLabels n) (.var .head)) .unit) rfl _ (z, ρ)
      (MeasurableMap.from_discrete _ _)).trans ?_)
  exact (map_eq _ (MeasurableMap.from_discrete _ fun lane : Lane n => (lane.1.val, ()))
    ((code_kernel_apply weightsPure _ ((z, ρ) : Env base (.list .nat :: Γ))).trans drawn)
      rfl).trans
    ((Measure.map_comp (laneDraw (n + 1) (weightsAt n z)) (fun lane : Lane n => lane.1.val)
      (fun a : Nat => (a, ())) (MeasurableMap.from_discrete (Space.discrete Nat) _)
      (MeasurableMap.from_discrete _ _)).symm.trans
      (map_eq _ _ ((law_lanes (n + 1) (weightsAt n z)).symm.trans lanes) rfl))

/-- Interpretations of equal programs have one kernel. -/
private theorem kernel_congr {Δ : Ctx} {g : Grade} {τ : Ty} {e : FirstOrderContext Δ}
    {o : FirstOrder τ} {p p' : Code Δ g τ} (same : p = p') (i : FirstOrderInterpretation e o p)
    (i' : FirstOrderInterpretation e o p') (ρ : Env base Δ) : i.kernel ρ = i'.kernel ρ := by
  subst same
  rfl

/-- A lifted bind into the return of a pure value pushes the source's kernel
forward along the value's raw evaluation. -/
private theorem kernel_lift_bind_ret {Δ : Ctx} {e : FirstOrderContext Δ} {first result : Ty}
    (a : FirstOrder first) {o : FirstOrder result} {source : Code Δ .prob first}
    {value : Phrase (first :: Δ) (.val result)} (pure : Pure value)
    (i : FirstOrderInterpretation e o
      (.lift (Phrase.bind (left := .prob) (right := .prob) source (.ret value))))
    (ρ : Env base Δ)
    (measurable : MeasurableMap a.space o.space (fun point => value.eval base pure (point, ρ))) :
    i.kernel ρ = ((⟨And.left i.interpretable⟩ : FirstOrderInterpretation e a source).kernel ρ).map
      (fun point => value.eval base pure (point, ρ)) measurable :=
  (FirstOrderInterpretation.kernel_lift_apply i ρ).trans
    (FirstOrderInterpretation.kernel_bind_ret a pure _ ρ measurable)

/-- At a valid seating the runtime seat at a strength `θ` and a discount `d`
read from the environment draws the next table from the Pitman–Yor kernel at
their values. -/
@[trust_claim] theorem choose_kernel {e : FirstOrderContext Γ} {θ d : Val Γ .real}
    (θpure : Pure θ) (dpure : Pure d)
    (meaning : FirstOrderInterpretation (FirstOrderContext.cons (FirstOrder.list FirstOrder.nat) e)
      (FirstOrder.product FirstOrder.nat FirstOrder.unit) (Runtime.choose θ d))
    {z : List Nat} (valid : Valid z) (ρ : Env base Γ)
    (regime : InfinitePY (θ.eval base θpure ρ) (d.eval base dpure ρ)) :
    meaning.kernel (z, ρ) = (pyKernel (θ.eval base θpure ρ) (d.eval base dpure ρ) z).map
      (fun a => (a, ())) (MeasurableMap.from_discrete _ _) := by
  have kernel := (seatDraw_kernel (e := e) θpure dpure
    ⟨Runtime.seatCall_interpretable θpure dpure⟩ valid ρ).trans (law_seatFactors regime valid)
  have unfolded := kernel_congr (p := Runtime.choose θ d)
    (p' := .lift (Phrase.bind (left := .prob) (right := .prob)
      (Distributions.Categorical.Runtime.call (Runtime.seatParameters θ d))
      (.ret (.pair (.var .head) .unit))))
    rfl meaning ⟨Runtime.choose_interpretable θpure dpure⟩ (z, ρ)
  have pushed := kernel_lift_bind_ret (Δ := .list .nat :: Γ)
    (e := FirstOrderContext.cons (FirstOrder.list FirstOrder.nat) e)
    (o := FirstOrder.product FirstOrder.nat FirstOrder.unit) FirstOrder.nat
    (source := Distributions.Categorical.Runtime.call (Runtime.seatParameters θ d))
    (value := .pair (.var .head) .unit) rfl ⟨Runtime.choose_interpretable θpure dpure⟩ (z, ρ)
    (MeasurableMap.from_discrete _ _)
  refine unfolded.trans (pushed.trans ?_)
  rw [kernel]
  rfl

/-- The runtime seat at `θ = 1`, `d = 1/2` draws the next table from the
Pitman–Yor kernel there, at every valid seating. -/
@[trust_claim] theorem runtimeSeat_kernel {e : FirstOrderContext Γ} {z : List Nat}
    (valid : Valid z)
    (meaning : FirstOrderInterpretation (FirstOrderContext.cons (FirstOrder.list FirstOrder.nat) e)
      (FirstOrder.product FirstOrder.nat FirstOrder.unit)
      (Runtime.choose (.real 1) (.real (1 / 2))))
    (ρ : Env base Γ) :
    meaning.kernel (z, ρ) = (pyKernel (selection.ofRat 1) (selection.ofRat (1 / 2)) z).map
      (fun a => (a, ())) (MeasurableMap.from_discrete _ _) := by
  have strength : Phrase.eval base (.real 1 : Val Γ .real) rfl ρ = selection.ofRat 1 := rfl
  have discount :
      Phrase.eval base (.real (1 / 2) : Val Γ .real) rfl ρ = selection.ofRat (1 / 2) := rfl
  have regime : InfinitePY (Phrase.eval base (.real 1 : Val Γ .real) rfl ρ)
      (Phrase.eval base (.real (1 / 2) : Val Γ .real) rfl ρ) := by
    rw [strength, discount]
    exact appendixRegime
  have general := choose_kernel (e := e) (θ := .real 1) (d := .real (1 / 2)) rfl rfl meaning
    valid ρ regime
  rw [strength, discount] at general
  exact general

/-- At every valid seating within the static seat's lanes, the runtime seat at
`θ = 1`, `d = 1/2` and Appendix D's static seat have one kernel. -/
@[trust_claim] theorem seat_agree (n : Nat) {e : FirstOrderContext Γ} {z : List Nat}
    (valid : Valid z) (fits : z.length ≤ n)
    (runtime : FirstOrderInterpretation (FirstOrderContext.cons (FirstOrder.list FirstOrder.nat) e)
      (FirstOrder.product FirstOrder.nat FirstOrder.unit)
      (Runtime.choose (.real 1) (.real (1 / 2))))
    (static : FirstOrderInterpretation (FirstOrderContext.cons (FirstOrder.list FirstOrder.nat) e)
      (FirstOrder.product FirstOrder.nat FirstOrder.unit) (choose n))
    (ρ : Env base Γ) :
    runtime.kernel (z, ρ) = static.kernel (z, ρ) :=
  (runtimeSeat_kernel (e := e) valid runtime ρ).trans
    (staticSeat_kernel (e := e) n valid fits static ρ).symm

end Static

end

end RePPL.Examples.PitmanYor
