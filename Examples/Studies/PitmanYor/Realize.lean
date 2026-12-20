module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Meaning.Fold.Simulate
public import RePPL.Distributions.PitmanYor.Realize
public import Examples.Studies.PitmanYor.Exchange
public import Examples.Studies.PitmanYorFilter.Model
public import Probability.Measure.Exchangeable.PitmanYor.Urn
public import Probability.Measure.Configuration.Position
public import RePPL.Ch.Carrier.Stock.List
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.PitmanYor.Realize

open RePPL

open RePPL.Distributions.PitmanYor RePPL.Distributions.PitmanYor.Realize

open RePPL.Distributions.PitmanYor.Labels

open Probability.Measure.Exchangeable.PitmanYor

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Lanes RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space
open RePPL.Ch.Meaning.Safe.FirstOrder hiding FirstOrderInterpretation
open RePPL.Ch.Meaning.Fold.Simulate hiding Realizes
open RePPL.Ch.Meaning.FirstOrder.Values RePPL.Ch.Meaning.Space.Primitive
open RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open RePPL.Ch.Meaning.Fold.Simulate (Realizes)
open Probability.Measure Probability.Measure.Exchangeable Probability.Analysis
open Probability.Real Probability.Real.Construction.Dedekind
open RePPL.Distributions.Categorical.Runtime.Code RePPL.Distributions.Categorical.Runtime.Law
open scoped Probability.Real.Grind

noncomputable section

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

/-- The collapsed-filter example's seat: strength `1` and discount `1/2`. -/
theorem appendixRegime : InfinitePY (selection.ofRat 1) (selection.ofRat (1 / 2)) := by
  have half : selection.ofRat (1 / 2) = (1 : selection.Carrier) / 2 := by
    rw [ofRat_div]
    rfl
  have one : selection.ofRat 1 = (1 : selection.Carrier) := rfl
  unfold InfinitePY
  rw [half, one]
  exact ⟨by grind, by grind, by grind⟩

private theorem flatMap_single {extent : Nat} :
    ∀ coordinates : List (Fin extent),
      coordinates.flatMap (fun coordinate => [(coordinate, ())]) = coordinates.map fun coordinate =>
        (coordinate, ())
  | [] => rfl
  | coordinate :: rest => congrArg ((coordinate, ()) :: ·) (flatMap_single rest)

private theorem enumerate_single (count : Nat) :
    Shape.enumerate [count] = (List.finRange count).map fun coordinate => (coordinate, ()) :=
  flatMap_single _

/-- Each static lane's weight is the seat factor at its position, at `θ = 1`,
`d = 1/2`. -/
theorem weightsAt_seatFactor (n : Nat) {z : List Nat} (valid : Valid z) (fits : z.length ≤ n)
    (lane : Lane n) :
    weightsAt n z lane =
      NNReal.ofReal (seatFactor (selection.ofRat 1) (selection.ofRat (1 / 2)) z lane.1.val) := by
  have half : selection.ofRat (1 / 2) = (1 / 2 : selection.Carrier) := by
    rw [ofRat_div]
    rfl
  rw [← NNReal.ofReal_toReal (weightsAt n z lane), Exchange.seatWeights_factor valid fits lane]
  rw [half]
  rfl

/-- A static draw's kernel: the lane draw at its weights. -/
private theorem code_kernel_apply {e : FirstOrderContext Γ} {count : Nat} [NeZero count]
    {weights : Val Γ (.tensor [count] (.real .nonneg))} (pure : Pure weights)
    (i : FirstOrderInterpretation e (FirstOrder.index [count])
      (Distributions.Categorical.Code.code count weights))
    (ρ : Env base Γ) : i.kernel ρ = laneDraw count (weights.eval base pure ρ) := by
  have weightsSafe := Meaning.Safe.of_pure pure Probability.Measure.Set.univ
  rw [FirstOrderInterpretation.kernel_apply, Meaning.FirstOrder.Values.lawMeasure_eq,
    Distributions.Categorical.Law.code_law weights weightsSafe]
  refine (Meaning.Space.Primitive.categoricalValue_toGiry count _).trans ?_
  exact congrArg (laneDraw count)
    (Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic e
      (FirstOrder.tensor [count] (FirstOrder.real .nonneg)) weights pure weightsSafe ρ)

/-- The collapsed-filter example's static seat draws the next table from the Pitman–Yor kernel at
`θ = 1`, `d = 1/2`, at every valid seating within its lanes. -/
@[trust_claim] theorem staticSeat_kernel (n : Nat) {e : FirstOrderContext Γ} {z : List Nat}
    (valid : Valid z) (fits : z.length ≤ n)
    (meaning : FirstOrderInterpretation (FirstOrderContext.cons (FirstOrder.list FirstOrder.nat) e)
      (FirstOrder.product FirstOrder.nat FirstOrder.unit) (PitmanYorFilter.Model.choose n))
    (ρ : Env base Γ) :
    meaning.kernel (Surface.Derived.ListLaw.denoteEncode base .nat z, ρ) =
      (pyKernel (selection.ofRat 1) (selection.ofRat (1 / 2)) z).map (fun a => (a, ()))
        (MeasurableMap.from_discrete _ _) := by
  have weightsPure : Pure
      ((seatWeights (n := n)).rename (PitmanYorFilter.Model.seatingScope (context := Γ))) :=
    (Phrase.admitted_rename _ _).trans (seatWeights_pure n)
  have read :
      ((seatWeights (n := n)).rename (PitmanYorFilter.Model.seatingScope (context := Γ))).eval base
            weightsPure (Surface.Derived.ListLaw.denoteEncode base .nat z, ρ) = weightsAt n z := by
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
        (((seatWeights (n := n)).rename (PitmanYorFilter.Model.seatingScope (context := Γ))).eval
          base weightsPure (Surface.Derived.ListLaw.denoteEncode base .nat z, ρ)) =
      laneDraw (n + 1) (weightsAt n z) := congrArg _ read
  refine (FirstOrderInterpretation.kernel_lift_apply meaning
      (Surface.Derived.ListLaw.denoteEncode base .nat z, ρ)).trans
    ((FirstOrderInterpretation.kernel_bind_ret (Γ := .list .nat :: Γ) (FirstOrder.index [n + 1])
        (value := .pair (.tensorIndex (laneLabels (n := n)) (.var .head)) .unit) rfl _
        (FirstOrderInterpretation.ret rfl) (Surface.Derived.ListLaw.denoteEncode base .nat z, ρ)
        (MeasurableMap.from_discrete _ _)).trans
      ?_)
  exact (map_eq _ (MeasurableMap.from_discrete _ fun lane : Lane n => (lane.1.val, ()))
      ((code_kernel_apply weightsPure _
          ((Surface.Derived.ListLaw.denoteEncode base .nat z, ρ) : Env base
            (.list .nat :: Γ))).trans
        drawn)
      (funext
        fun _ => by simp only [laneLabels, phrase_eval, Var.get] <;> rfl)).trans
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
    i.kernel ρ =
      ((FirstOrderInterpretation.source (a := a)
            (⟨i.safe.lift_body⟩ : FirstOrderInterpretation e o
              (Phrase.bind (left := .prob) (right := .prob) source (.ret value)))).kernel
          ρ).map
        (fun point => value.eval base pure (point, ρ)) measurable :=
  (FirstOrderInterpretation.kernel_lift_apply i ρ).trans (FirstOrderInterpretation.kernel_bind_ret a
    pure _ (FirstOrderInterpretation.ret pure) ρ measurable)

/-- At a valid seating the runtime seat at a strength `θ` and a discount `d`
read from the environment draws the next table from the Pitman–Yor kernel at
their values. -/
@[trust_claim] theorem choose_kernel {e : FirstOrderContext Γ} {θ d : Val Γ (.real .all)}
    (θpure : Pure θ) (dpure : Pure d)
    (meaning : FirstOrderInterpretation (FirstOrderContext.cons (FirstOrder.list FirstOrder.nat) e)
      (FirstOrder.product FirstOrder.nat FirstOrder.unit) (Runtime.choose θ d))
    {z : List Nat} (valid : Valid z) (ρ : Env base Γ)
    (regime : InfinitePY (θ.eval base θpure ρ).val (d.eval base dpure ρ).val) :
    meaning.kernel (Surface.Derived.ListLaw.denoteEncode base .nat z, ρ) =
      (pyKernel (θ.eval base θpure ρ).val (d.eval base dpure ρ).val z).map (fun a => (a, ()))
        (MeasurableMap.from_discrete _ _) := by
  have kernel :=
    (seatDraw_kernel (e := e) θpure dpure ⟨Runtime.seatCall_safe θpure dpure⟩ valid ρ).trans
      (law_seatFactors regime valid)
  have unfolded := kernel_congr (p := Runtime.choose θ d)
    (p' := .lift (Phrase.bind (left := .prob) (right := .prob)
      (Distributions.Categorical.Runtime.Call.call (Runtime.seatParameters θ d))
      (.ret (.pair (.var .head) .unit))))
    rfl meaning ⟨Runtime.choose_safe θpure dpure⟩
    (Surface.Derived.ListLaw.denoteEncode base .nat z, ρ)
  have pushed := kernel_lift_bind_ret (Δ := .list .nat :: Γ)
    (e := FirstOrderContext.cons (FirstOrder.list FirstOrder.nat) e)
    (o := FirstOrder.product FirstOrder.nat FirstOrder.unit) FirstOrder.nat
    (source := Distributions.Categorical.Runtime.Call.call (Runtime.seatParameters θ d))
    (value := .pair (.var .head) .unit) rfl ⟨Runtime.choose_safe θpure dpure⟩
    (Surface.Derived.ListLaw.denoteEncode base .nat z, ρ) (MeasurableMap.from_discrete _ _)
  refine unfolded.trans (pushed.trans ?_)
  refine map_eq _ _ ?_ ?_
  · exact_kernel kernel
  · funext point
    simp only [phrase_eval, Var.get]

/-- The runtime seat at `θ = 1`, `d = 1/2` draws the next table from the
Pitman–Yor kernel there, at every valid seating. -/
@[trust_claim] theorem runtimeSeat_kernel {e : FirstOrderContext Γ} {z : List Nat} (valid : Valid z)
    (meaning : FirstOrderInterpretation (FirstOrderContext.cons (FirstOrder.list FirstOrder.nat) e)
      (FirstOrder.product FirstOrder.nat FirstOrder.unit)
      (Runtime.choose ((.rat .all ⟨1, rfl⟩)) ((.rat .all ⟨(1 / 2), rfl⟩))))
    (ρ : Env base Γ) :
    meaning.kernel (Surface.Derived.ListLaw.denoteEncode base .nat z, ρ) =
      (pyKernel (selection.ofRat 1) (selection.ofRat (1 / 2)) z).map (fun a => (a, ()))
        (MeasurableMap.from_discrete _ _) := by
  have strength : (Phrase.eval base ((.rat .all ⟨1, rfl⟩) : Val Γ (.real .all)) rfl ρ).val =
      selection.ofRat 1 := by simp only [phrase_eval] <;> rfl
  have discount : (Phrase.eval base ((.rat .all ⟨(1 / 2), rfl⟩) : Val Γ (.real .all)) rfl ρ).val =
      selection.ofRat (1 / 2) := by simp only [phrase_eval] <;> rfl
  have regime : InfinitePY
      ((Phrase.eval base ((.rat .all ⟨1, rfl⟩) : Val Γ (.real .all)) rfl ρ).val)
      ((Phrase.eval base ((.rat .all ⟨(1 / 2), rfl⟩) : Val Γ (.real .all)) rfl ρ).val) := by
    rw [strength, discount]
    exact appendixRegime
  have general := choose_kernel (e := e) (θ := (.rat .all ⟨1, rfl⟩))
    (d := (.rat .all ⟨(1 / 2), rfl⟩)) rfl rfl meaning valid ρ regime
  rw [strength, discount] at general
  exact general

/-- At every valid seating within the static seat's lanes, the runtime seat at
`θ = 1`, `d = 1/2` and the example's static seat have one kernel. -/
@[trust_claim] theorem seat_agree (n : Nat) {e : FirstOrderContext Γ} {z : List Nat}
    (valid : Valid z) (fits : z.length ≤ n)
    (runtime : FirstOrderInterpretation (FirstOrderContext.cons (FirstOrder.list FirstOrder.nat) e)
      (FirstOrder.product FirstOrder.nat FirstOrder.unit)
      (Runtime.choose ((.rat .all ⟨1, rfl⟩)) ((.rat .all ⟨(1 / 2), rfl⟩))))
    (static : FirstOrderInterpretation (FirstOrderContext.cons (FirstOrder.list FirstOrder.nat) e)
      (FirstOrder.product FirstOrder.nat FirstOrder.unit) (PitmanYorFilter.Model.choose n))
    (ρ : Env base Γ) :
    runtime.kernel (Surface.Derived.ListLaw.denoteEncode base .nat z, ρ) =
      static.kernel (Surface.Derived.ListLaw.denoteEncode base .nat z, ρ) :=
  (runtimeSeat_kernel (e := e) valid runtime ρ).trans
    (staticSeat_kernel (e := e) n valid fits static ρ).symm

end Static

end

end Examples.Studies.PitmanYor.Realize
