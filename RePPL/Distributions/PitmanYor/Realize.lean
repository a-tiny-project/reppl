module
import RePPL.Ch.Surface.Notation
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Meaning.Fold.Simulate
public import RePPL.Distributions.PitmanYor.Runtime
public import Probability.Measure.Exchangeable.PitmanYor.Urn
public import Probability.Measure.Configuration.Position
public import RePPL.Ch.Carrier.Stock.List
meta import Trust.Claim

@[expose] public section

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

namespace RePPL.Distributions.PitmanYor.Realize

open RePPL.Distributions.PitmanYor

open RePPL.Distributions.PitmanYor.Labels

open Probability.Measure.Exchangeable.PitmanYor

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space
open RePPL.Ch.Meaning.Safe.FirstOrder hiding FirstOrderInterpretation
open RePPL.Ch.Meaning.Fold.Simulate hiding Realizes
open RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open RePPL.Ch.Meaning.Fold.Simulate (Realizes)
open Probability.Measure Probability.Measure.Exchangeable Probability.Analysis
open Probability.Real Probability.Real.Construction.Dedekind
open RePPL.Distributions.Categorical.Runtime.Call RePPL.Distributions.Categorical.Runtime.Code
open scoped Probability.Real.Grind

noncomputable section

/-- The seat factors as runtime weights: one per open table and one for the
next. -/
abbrev seatFactors (θ d : selection.Carrier) (z : List Nat) : List NNReal :=
  (List.range (tables z + 1)).map fun a => NNReal.ofReal (seatFactor θ d z a)

private theorem toReal_partial {θ d : selection.Carrier} (regime : InfinitePY θ d) {z : List Nat}
    (valid : Valid z) :
    ∀ count,
      NNReal.toReal (NNReal.additiveLaws.listSum
          ((List.range count).map fun a => NNReal.ofReal (seatFactor θ d z a))) =
        factorSum θ d z count
  | 0 => Probability.Real.Grind.zero_eq
  | count + 1 => by
      rw [List.range_succ, List.map_append, NNReal.additiveLaws.listSum_append]
      show NNReal.toReal
          (NNReal.add _ (NNReal.add (NNReal.ofReal (seatFactor θ d z count)) NNReal.zero)) =
        factorSum θ d z count + seatFactor θ d z count
      rw [NNReal.toReal_add, NNReal.toReal_add, toReal_partial regime valid count,
        NNReal.toReal_ofReal
          (Probability.Real.Grind.zero_eq ▸ seatFactor_nonnegative regime valid count :
            Construction.Dedekind.le Construction.Dedekind.zero (seatFactor θ d z count)),
        NNReal.toReal_zero, add_zero]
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
    List.ext_getElem
      (by rw [List.length_map, List.length_range])
      fun a below _ => by rw [List.getElem_map, List.getElem_range, reads a below]
  have summed : total w = NNReal.one := by
    rw [listed]
    obtain ⟨extra, length⟩ := Nat.exists_eq_add_of_le long
    exact NNReal.ext ((toReal_partial regime valid w.length).trans
      ((length ▸ factorSum_beyond regime valid extra).trans Probability.Real.Grind.one_eq.symm))
  have nonempty : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  have read : ∀ a, a < w.length → readAt w a = NNReal.ofReal (seatFactor θ d z a) := by
    intro a below
    unfold readAt
    rw [ite_eq_right
        (by rw [summed]; exact NNReal.one_ne_zero), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem below, Option.getD_some, reads a below]
  have shareSum : NNReal.additiveLaws.listSum ((List.range w.length).map (readAt w)) =
      NNReal.one := by
    rw [List.map_congr_left fun a member => read a (List.mem_range.mp member), ← listed]
    exact summed
  apply Measure.ext_of_atoms (fun a : Nat => a) (fun _ _ same => same)
    (fun _ => Space.discrete_measurable _)
  intro a
  change _ = (Measure.counting.withDensity fun a => ENNReal.ofReal (seatFactor θ d z a))
    (Set.singleton a)
  rw [Measure.withDensity_apply _ _ (Space.discrete_measurable _),
    ← Probability.Measure.lintegral_indicator _ _ (Space.discrete_measurable _), lintegral_discrete,
    ENNReal.tsum_eq_of_at_most_one_nonzero _ a
      fun other different => by
        rw [ennrealIndicator_of_not_mem (region := Set.singleton a) different, ENNReal.zero_mul],
    ennrealIndicator_of_mem (show Set.singleton a a from rfl),
    show Measure.counting (Set.singleton a) = ENNReal.one from Measure.counting_singleton a,
    ENNReal.mul_one]
  unfold law
  rw [ite_eq_right nonempty, categorical_apply]
  by_cases below : a < w.length
  · rw [ENNReal.additiveLaws.listSum_map_eq_single _ a List.nodup_range (List.mem_range.mpr below) _
        fun other _ different => by
          show ENNReal.mul _ (Measure.dirac (Space.discrete Nat) other (Set.singleton a)) =
            ENNReal.zero
          rw [Measure.dirac_apply_of_not_mem (set := Set.singleton a) _ other
              (Space.discrete_measurable _) different,
            ENNReal.mul_zero],
      Measure.dirac_apply_of_mem (set := Set.singleton a) _ a (Space.discrete_measurable _) rfl,
      ENNReal.mul_one]
    unfold categoricalShare
    rw [shareSum, NNReal.div_one, read a below]
    rfl
  · rw [ENNReal.additiveLaws.listSum_map_eq_zero _ _ fun other member => by
        show ENNReal.mul _ (Measure.dirac (Space.discrete Nat) other (Set.singleton a)) =
          ENNReal.zero
        rw [Measure.dirac_apply_of_not_mem (set := Set.singleton a) _ other
            (Space.discrete_measurable _) (fun same =>
              below
                (by rw [← show other = a from same]; exact List.mem_range.mp member)),
          ENNReal.mul_zero], seatFactor_beyond θ d (by omega), ← Probability.Real.Grind.zero_eq]
    exact ENNReal.ofReal_zero.symm

/-- At a valid seating the runtime categorical law at the seat factors is the
Pitman–Yor draw kernel. -/
@[trust_claim] theorem law_seatFactors {θ d : selection.Carrier} (regime : InfinitePY θ d)
    {z : List Nat} (valid : Valid z) : law (seatFactors θ d z) = pyKernel θ d z :=
  law_of_reads regime valid
    (by rw [seatFactors, List.length_map, List.length_range]; exact Nat.le_refl _)
    fun a below => by simp only [seatFactors, List.getElem_map, List.getElem_range]

/-! ### The seat draw's realization -/

section Realize

variable {Γ : Ctx}

/-- Append the drawn label to the seating beneath it. -/
ch def appendLabel over Γ (seating : List ℕ) (label : ℕ) ⊢ List ℕ :=
  foldr (fun (entry : ℕ) => fun (rest : List ℕ) => entry :: rest) [label] seating

theorem appendLabel_pure : Pure (appendLabel (Γ := Γ)) := rfl

theorem appendLabel_eval (label : Nat) (seating : (Ty.list .nat).denote base)
    (environment : Env base Γ) :
    Surface.Derived.ListLaw.denoteDecode base .nat
        ((appendLabel (Γ := Γ)).eval base appendLabel_pure (label, seating, environment)) =
      Surface.Derived.ListLaw.denoteDecode base .nat seating ++
        ([label] : List (Ty.nat.denote base)) := by
  simp only [appendLabel]
  rw [Surface.Derived.ListLaw.eval_foldValue base rfl rfl rfl]
  simp only [phrase_eval, Var.get, Ty.share, Val.listNil, Phrase.listNil, Val.listCons,
    Phrase.listCons]
  generalize Surface.Derived.ListLaw.denoteDecode base .nat seating = listed
  induction listed with
  | nil =>
      rw [List.foldr_nil, List.nil_append]
      refine (congrArg (Surface.Derived.ListLaw.denoteDecode base .nat)
          (Surface.Derived.ListLaw.eval_consValue base _ _)).trans
        ?_
      rw [Surface.Derived.ListLaw.denoteDecode_encode]
      simp only [phrase_eval, Var.get]
      exact congrArg (List.cons label)
        ((congrArg (Surface.Derived.ListLaw.denoteDecode base .nat)
            (Surface.Derived.ListLaw.eval_nilValue base _ _)).trans
          (Surface.Derived.ListLaw.denoteDecode_encode base _ _))
  | cons current rest ih =>
      rw [List.foldr_cons, List.cons_append]
      refine (congrArg (Surface.Derived.ListLaw.denoteDecode base .nat)
          (Surface.Derived.ListLaw.eval_consValue base _ _)).trans
        ?_
      rw [Surface.Derived.ListLaw.denoteDecode_encode]
      simp only [phrase_eval, Var.get]
      exact congrArg (List.cons current) ih

/-- At a valid seating the runtime seat draw is the runtime categorical law at
the seat factors, at the strength and discount the environment gives. -/
theorem seatDraw_kernel {e : FirstOrderContext Γ} {θ d : Val Γ (.real .all)} (θpure : Pure θ)
    (dpure : Pure d)
    (meaning : FirstOrderInterpretation (FirstOrderContext.cons (FirstOrder.list FirstOrder.nat) e)
      FirstOrder.nat (call (Runtime.seatParameters θ d)))
    {z : List Nat} (valid : Valid z) (ρ : Env base Γ) :
    meaning.kernel (Surface.Derived.ListLaw.denoteEncode base .nat z, ρ) =
      law ((List.range (tables z + 1)).map fun table =>
        NNReal.ofReal
          (seatFactor (θ.eval base θpure ρ).val (d.eval base dpure ρ).val z table)) := by
  have first := call_kernel (Runtime.seatParameters_pure θpure dpure)
    (Meaning.Safe.of_pure (Runtime.seatParameters_pure θpure dpure) _) meaning
    (Surface.Derived.ListLaw.denoteEncode base .nat z, ρ)
  rw [Runtime.seatParameters_eval θpure dpure z ρ] at first
  exact first.trans (congrArg law
    (Runtime.seatWeights_valid valid (θ.eval base θpure ρ).val (d.eval base dpure ρ).val))

/-- At a valid seating the runtime seat draw is the Pitman–Yor draw kernel at
the strength and discount the environment gives. -/
theorem seatDraw_law {e : FirstOrderContext Γ} {θ d : Val Γ (.real .all)} (θpure : Pure θ)
    (dpure : Pure d) (regime : ∀ ρ, InfinitePY (θ.eval base θpure ρ).val (d.eval base dpure ρ).val)
    (ρ : Env base Γ) {z : List Nat} (valid : Valid z) :
    (⟨Runtime.seatCall_safe θpure dpure⟩ : FirstOrderInterpretation
          (FirstOrderContext.cons (FirstOrder.list FirstOrder.nat) e) FirstOrder.nat
          (call (Runtime.seatParameters θ d))).kernel
        (Surface.Derived.ListLaw.denoteEncode base .nat z, ρ) =
      pyKernel (θ.eval base θpure ρ).val (d.eval base dpure ρ).val z :=
  (seatDraw_kernel (e := e) θpure dpure _ valid ρ).trans (law_seatFactors (regime ρ) valid)

/-- The runtime seat draw at a strength `θ` and a discount `d` read from the
environment realizes the Pitman–Yor urn at their values, through the decoded
seating as its statistic. -/
@[trust_claim] theorem seatDraw_realizes (e : FirstOrderContext Γ) {θ d : Val Γ (.real .all)}
    (θpure : Pure θ) (dpure : Pure d)
    (regime : ∀ ρ, InfinitePY (θ.eval base θpure ρ).val (d.eval base dpure ρ).val) :
    Realizes e (FirstOrder.list .nat) FirstOrder.nat (call (Runtime.seatParameters θ d)) appendLabel
      (fun ρ => pyUrn (θ.eval base θpure ρ).val (d.eval base dpure ρ).val)
      (fun ρ => pySampled (regime ρ))
      (fun _ z => Surface.Derived.ListLaw.denoteDecode base .nat z) where
  drawI := ⟨Runtime.seatCall_safe θpure dpure⟩
  incPure := appendLabel_pure
  incSafe := Meaning.Safe.of_pure appendLabel_pure _
  rep_measurable _ := MeasurableMap.comp (positions_map_measurable seatings id)
    (FirstOrder.list_decode_measurable FirstOrder.nat)
  draw_law ρ seating valid := by
    have drawn := seatDraw_law (e := e) θpure dpure regime ρ valid
    rw [Surface.Derived.ListLaw.denoteEncode_decode] at drawn
    exact drawn
  inc_rep _ seating label := appendLabel_eval label seating _

/-- **The Pitman–Yor partition.** From the empty seating, the seating a fold of
the runtime seat draw builds over a list, decoded, has the Pitman–Yor history
law over the list's length. -/
@[trust_claim] theorem pyPartition (e : FirstOrderContext Γ) {θ d : Val Γ (.real .all)}
    (θpure : Pure θ) (dpure : Pure d)
    (regime : ∀ ρ, InfinitePY (θ.eval base θpure ρ).val (d.eval base dpure ρ).val) {element : Ty}
    (oe : FirstOrder element) {ys : Val Γ (.list element)} (ysPure : Pure ys)
    (i : FirstOrderInterpretation e (FirstOrder.list FirstOrder.nat)
      (Syntax.Core.Code.foldM (.ret .listNil)
        (Meaning.Fold.Realizes.simStep (call (Runtime.seatParameters θ d)) appendLabel) ys))
    (ρ : Env base Γ) :
    (i.kernel ρ).map (Surface.Derived.ListLaw.denoteDecode base .nat)
        (FirstOrder.list_decode_measurable FirstOrder.nat) =
      ((pyUrn (θ.eval base θpure ρ).val (d.eval base dpure ρ).val).law (pySampled (regime ρ)) []
          (Surface.Derived.ListLaw.denoteDecode base element (ys.eval base ysPure ρ)).length).map
        toList
        (toList_measurable (Space.discrete Nat)
          (Surface.Derived.ListLaw.denoteDecode base element (ys.eval base ysPure ρ)).length) := by
  have initialI : FirstOrderInterpretation e (FirstOrder.list FirstOrder.nat) (.ret .listNil) :=
    ⟨Meaning.Safe.ret Meaning.Safe.listNil⟩
  refine (seatDraw_realizes e θpure dpure regime).foldM_trace_law oe initialI ysPure
    (Meaning.Safe.of_pure ysPure _) i ρ (Surface.Derived.ListLaw.denoteDecode base .nat)
    (FirstOrder.list_decode_measurable FirstOrder.nat)
    (fun seating label => appendLabel_eval label seating ρ) ?_
  rw [FirstOrderInterpretation.kernel_ret_eval rfl initialI ρ]
  refine (Measure.map_dirac _ _ _).trans ?_
  erw [Surface.Derived.ListLaw.eval_nilValue, Surface.Derived.ListLaw.denoteDecode_encode]
  rfl

end Realize

end

end RePPL.Distributions.PitmanYor.Realize
