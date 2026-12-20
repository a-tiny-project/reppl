module

public import RePPL.Distributions.Categorical.Runtime.Law
public import RePPL.Ch.Meaning.Safe.FirstOrder
import RePPL.Ch.Meaning.Safe.TacticAttr
import RePPL.Ch.Syntax.EvalSimp
import Probability.Analysis.Count.Floor
import Probability.Measure.Kernel.Product.Transport
meta import RePPL.Ch.Meaning.Safe.TacticAttr
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Categorical.Runtime.Law

open RePPL RePPL.Ch RePPL.Ch.Syntax RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Space.Types RePPL.Ch.Carrier.Base
open Probability Probability.Measure Probability.Measure.Real
open Probability.Real Probability.Real.Construction.Dedekind

theorem indexPosition_safe : Safe Code.indexPosition Measure.Set.univ := Safe.of_pure rfl _

@[safe_rule, trust_claim] theorem uniformIndex_safe : Safe Code.uniformIndex Measure.Set.univ :=
  Safe.Meaning.bind_safe Uniform (Phrase.ret Code.indexPosition) (Safe.prim _ Safe.argsNil)
    (Safe.ret indexPosition_safe)

noncomputable def indexAt (bound : Nat) (u : UnitInterval) : Nat :=
  natFloor (mul u.val (add (selection.ofRat (bound : Rat)) one))

private noncomputable def tally (count : Nat) : NNReal :=
  NNReal.ofRat count Rat.natCast_nonneg

private theorem tally_cast (count : Nat) : (tally count).toReal = selection.ofRat (count : Rat) :=
  NNReal.toReal_ofRat _ _

private theorem cast_succ (bound : Nat) :
    selection.ofRat ((bound + 1 : Nat) : Rat) = add (selection.ofRat (bound : Rat)) one := by
  rw [Rat.natCast_add, ofRat_add]
  exact congrArg _ ofRat_one

private theorem tally_step (count : Nat) : (tally count).add NNReal.one = tally (count + 1) := by
  apply NNReal.ext
  rw [NNReal.toReal_add, tally_cast, tally_cast, NNReal.toReal_one, cast_succ]

private theorem read_one (live : Bool) : readWith live NNReal.one = NNReal.one := by
  cases live
  · exact NNReal.ofRat_one
  · rfl

private theorem flat_total (live : Bool) (count : Nat) :
    readTotalValue live (List.replicate count NNReal.one) = tally count := by
  induction count with
  | zero => rfl
  | succ n ih =>
    simp only [readTotalValue, List.replicate_succ, List.foldr_cons, read_one] at ih ⊢
    rw [ih, tally_step]

private theorem flat_scan (x : selection.Carrier) (hx : le zero x) (live : Bool) (fallback count : Nat) :
    (List.replicate count NNReal.one).foldr (stepValue x live) ((0, NNReal.ofRat 0 (by decide)), fallback) =
      ((count, tally count), if natFloor x < count then natFloor x else fallback) := by
  induction count with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldr_cons, ih]
    simp only [stepValue, read_one, tally_step, tally_cast]
    have atCut := Analysis.Count.IsFloor.lt_iff (floor := natFloor) natFloor_eq_iff hx
    by_cases before : natFloor x < n
    · rw [realLt_of_lt ((atCut n).mp before)]
      simp only [Bool.cond_true, before, Nat.lt_succ_of_lt before, ↓reduceIte]
    · rw [realLt_of_not_lt (mt (atCut n).mpr before)]
      by_cases through : natFloor x < n + 1
      · rw [realLt_of_lt ((atCut _).mp through)]
        simp only [Bool.cond_false, Bool.cond_true, through, ↓reduceIte]
        rw [show natFloor x = n by omega]
      · rw [realLt_of_not_lt (mt (atCut _).mpr through)]
        simp only [Bool.cond_false, before, through, ↓reduceIte]

theorem indexAt_lt (bound : Nat) (u : UnitInterval) (below : lt u.val one) :
    indexAt bound u < bound + 1 := by
  unfold indexAt
  rw [← cast_succ, Analysis.Count.IsFloor.lt_succ_iff (floor := natFloor) natFloor_eq_iff]
  have same := mul_lt_mul_positive_right below (ofRat_succ_positive bound)
  rwa [one_mul] at same

@[trust_claim] theorem indexAt_one (bound : Nat) : indexAt bound unitOne = bound + 1 := by
  unfold indexAt
  change natFloor (mul one _) = _
  rw [← cast_succ, one_mul, Analysis.Count.IsFloor.eq_iff (floor := natFloor) natFloor_eq_iff
    (ofRat_nat_nonnegative _)]
  exact ⟨(ofRat_lt_iff _ _).mpr (Rat.natCast_lt_natCast.mpr (Nat.lt_succ_self _)), lt_irrefl _⟩

@[trust_claim] theorem flat_decode (bound : Nat) (u : UnitInterval) :
    decodeValue (List.replicate (bound + 1) NNReal.one) u =
      if indexAt bound u < bound + 1 then indexAt bound u else bound := by
  unfold decodeValue indexAt
  simp only [summaryValue_eq, List.length_replicate, Nat.add_sub_cancel, flat_total,
    tally_cast, List.reverse_replicate, ← cast_succ]
  rw [flat_scan _ (mul_nonnegative u.property.1 (ofRat_nat_nonnegative _))]

theorem indexAt_measurable (bound : Nat) :
    MeasurableMap unitBorel (Measure.Space.discrete Nat) (indexAt bound) :=
  MeasurableMap.comp Ch.Carrier.Space.natFloor_measurable
    (measurable_mul unitInclusion_measurable (MeasurableMap.constant _ _ _))

@[trust_claim] theorem map_indexAt (bound : Nat) :
    uniform01.map (indexAt bound) (indexAt_measurable bound) =
      Code.law (List.replicate (bound + 1) NNReal.one) := by
  have endpoint : uniform01.NullSet (Set.complement fun u => lt u.val one) :=
    (uniform01_real_complement_finite one_nonnegative (le_refl _)).trans
      (congrArg ENNReal.finite (NNReal.ext (sub_self one)))
  refine (Measure.map_congr_on _ endpoint _
    (decodeValue_measurable _) ?_).trans (map_decode _ _)
  intro u inside
  rw [flat_decode, ite_eq_left (indexAt_lt bound u inside)]

open Safe.FirstOrder
open FirstOrderInterpretation

theorem boundsEnvironment : Ch.Carrier.Space.FirstOrderContext [.nat] := ⟨.nat, True.intro⟩

@[trust_claim] theorem uniformIndex_kernel
    (reading : FirstOrderInterpretation boundsEnvironment .nat Code.uniformIndex) (bound : Nat) :
    reading.kernel (bound, ()) = Code.law (List.replicate (bound + 1) NNReal.one) := by
  have evaluated : (fun u => Code.indexPosition.eval base rfl (u, bound, ())) = indexAt bound := by
    simp only [Code.indexPosition, phrase_eval, Var.get]
    change (fun u : UnitInterval =>
      natFloor (mul u.val (add (selection.ofRat (bound : Rat)) (selection.ofRat 1)))) = _
    rw [ofRat_one]
    rfl
  have measurable : MeasurableMap (Syntax.FirstOrder.real .unitInterval).space Syntax.FirstOrder.nat.space
      (fun u => Code.indexPosition.eval base rfl (u, bound, ())) := by
    rw [evaluated]
    exact indexAt_measurable _
  refine (kernel_bind_ret (source := Uniform) (value := Code.indexPosition) (.real .unitInterval)
    rfl reading ⟨Safe.ret indexPosition_safe⟩ (bound, ()) measurable).trans ?_
  rw [kernel_uniform_apply]
  exact (Measure.map_congr_function uniform01 measurable (indexAt_measurable _) evaluated).trans
    (map_indexAt _)

@[trust_claim] theorem uniformIndex_agrees (bound : Nat) (weights : (space Code.Weights).Carrier)
    (flat : Meaning.FirstOrder.List.decode (element := .real .nonneg) weights =
      List.replicate (bound + 1) NNReal.one) :
    Safe.Meaning.meaning Code.uniformIndex uniformIndex_safe (bound, ()) =
      Safe.Meaning.meaning Code.pick pick_safe (weights, ()) := by
  apply Meaning.FirstOrder.Values.lawMeasure_injective .prob .nat
  have drawn := uniformIndex_kernel ⟨uniformIndex_safe⟩ bound
  rw [kernel_apply] at drawn
  refine drawn.trans ?_
  rw [Meaning.FirstOrder.Values.lawMeasure_eq]
  exact (congrArg Code.law flat.symm).trans (pick_law (weights, ())).symm

end RePPL.Distributions.Categorical.Runtime.Law
