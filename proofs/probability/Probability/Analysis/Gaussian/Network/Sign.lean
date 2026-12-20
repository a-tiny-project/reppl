module

public import Probability.Analysis.Gaussian.Affine
public import Probability.Analysis.Gaussian.Network.Marginal
public import Probability.Analysis.Gaussian.Network.Scalar
public import Probability.Analysis.Gaussian.Cdf
import Probability.Real.Grind
import Probability.Measure.Real.Arithmetic
import Probability.Measure.Measurability

set_option autoImplicit false

namespace Probability.Analysis.Gaussian.Sign

open Probability.Real Probability.Measure Probability.Measure.Real
open Probability.Real.Construction.Dedekind

noncomputable section

public theorem nonpositive (m s : Carrier) (positive : lt zero s) :
    law m (mul s s) (Iic zero) = ENNReal.ofReal (cdf (neg (div m s))) := by
  rw [← law_standard_affine m s positive, Measure.map_apply _ _ _ (measurable_iic zero), cdf_eq]
  apply congrArg (law zero one)
  apply Set.ext
  intro x
  change le (add m (mul s x)) zero ↔ le x (neg (div m s))
  have cancel : mul s (div m s) = m := by
    rw [div_eq_mul_inverse, ← mul_assoc, mul_comm s m, mul_assoc, mul_inverse_cancel_of_positive positive, mul_one]
  rw [← mul_le_mul_left_iff positive (left := x),mul_neg,cancel]
  real_grind

public theorem positive (m s : Carrier) (pos : lt zero s) :
    law m (mul s s) (Ioi zero) = ENNReal.ofReal (cdf (div m s)) := by
  have covers : Set.union (Iic zero) (Ioi zero) = Set.univ := by
    apply Set.ext
    intro x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    by_cases h : le x zero
    · exact Or.inl h
    · exact Or.inr (lt_of_not_le h)
  have whole := (law m (mul s s)).union_disjoint (measurable_iic zero) (measurable_ioi zero)
    (fun x below above => above.2 below)
  rw [covers,(law_isProbability m (mul s s)).univ_eq_one,nonpositive m s pos] at whole
  have complement (z : Carrier) :
      ENNReal.add (ENNReal.ofReal (cdf (neg z))) (ENNReal.ofReal (cdf z)) = ENNReal.one := by
    rw [← ENNReal.ofReal_add (cdf_nonnegative _) (cdf_nonnegative _),cdf_neg,
      show add (sub one (cdf z)) (cdf z) = one by real_grind,ENNReal.ofReal_one]
  have h := congrArg (fun x => ENNReal.sub x (ENNReal.ofReal (cdf (neg (div m s)))))
    (whole.symm.trans (complement (div m s)).symm)
  simpa only [ENNReal.add_sub_cancel_left (ENNReal.ofReal_finite _)] using h

open Probability.Analysis (sqrt sqrt_positive sqrt_square)

@[expose] public def signal (m v : Carrier) : Carrier :=
  div m (sqrt (NNReal.ofReal v)).toReal

@[expose] public def event (answer : Bool) : Set Carrier :=
  if answer then Ioi zero else Iic zero

public theorem mass (m v : Carrier) (pos : lt zero v) (answer : Bool) :
    law m v (event answer) =
      ENNReal.ofReal (cdf (if answer then signal m v else neg (signal m v))) := by
  have h : NNReal.lt NNReal.zero (NNReal.ofReal v) := by
    change lt zero (NNReal.ofReal v).toReal
    rw [NNReal.toReal_ofReal pos.1]
    exact pos
  have sq : mul (sqrt (NNReal.ofReal v)).toReal (sqrt (NNReal.ofReal v)).toReal = v :=
    (congrArg NNReal.toReal (sqrt_square _)).trans (NNReal.toReal_ofReal pos.1)
  cases answer
  · have a := nonpositive m _ (sqrt_positive _ h)
    rw [sq] at a
    exact a
  · have a := positive m _ (sqrt_positive _ h)
    rw [sq] at a
    exact a

private theorem singleton (n : Network) (len : n.length = 1) :
    ∃ (m v : Carrier) (pos : lt zero v), n = Network.single m v pos := by
  rcases n with ⟨rows,shape,valid⟩
  change rows.length = 1 at len
  obtain ⟨⟨m,b,v⟩,rfl⟩ := List.length_eq_one_iff.mp len
  have empty : b = [] := List.eq_nil_of_length_eq_zero (shape 0 _ rfl)
  cases empty
  exact ⟨m,v,valid _ (List.mem_singleton_self _),rfl⟩

private def mask (i k : Nat) := List.replicate i false ++ true :: List.replicate k false

private theorem kept (i k : Nat) (xs : List Carrier) : entry (select (mask i k) xs) 0 = entry xs i := by
  induction i generalizing xs with
  | zero => cases xs <;> rfl
  | succ i ih =>
    cases xs with
    | nil => simp [mask,List.replicate_succ,select,entry]
    | cons v vs =>
      simp only [mask,List.replicate_succ,List.cons_append,select]
      exact ih vs

public theorem node_law (n : Network) (i : Nat) (hi : i < n.length) :
    lt zero (n.covarianceAt i i) ∧
    n.law.map (fun xs => entry xs i) (entry_measurable i) =
      law (n.meanAt i) (n.covarianceAt i i) := by
  let k := n.length-i-1
  let keep := mask i k
  have count : keep.length = n.length := by simp [keep,mask,k]; omega
  have len : (n.marginal keep).length = 1 := by
    rw [n.length_marginal keep count]
    simp [keep,mask]
  obtain ⟨m,v,pos,eq⟩ := singleton _ len
  have pair := (Network.single m v pos).moments_eq (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 0)
  have same := n.marginal_law keep
  rw [eq] at same
  have hh := n.moments_eq hi hi
  have fst := HasRealIntegral.map (select_measurable keep) (entry_measurable 0)
    (measure := n.law) (value := n.meanAt i) (by
      change HasRealIntegral _ (fun xs => entry (select (mask i k) xs) 0) _
      simp only [kept]
      exact hh.1)
  have snd := HasRealIntegral.map (select_measurable keep)
    (f := fun xs => mul (entry xs 0) (entry xs 0))
    (by measurability [entry_measurable 0, mul_measurable])
    (measure := n.law) (value := add (n.covarianceAt i i) (mul (n.meanAt i) (n.meanAt i))) (by
      dsimp only [keep]
      simp only [kept]
      exact hh.2)
  rw [same] at fst snd
  have first := fst.unique pair.1
  have second := snd.unique pair.2
  change n.meanAt i = add m zero at first
  change _ = add (add zero v) (mul (add m zero) (add m zero)) at second
  rw [add_zero] at first
  rw [add_zero,zero_add,first] at second
  have variance : n.covarianceAt i i = v := by real_grind
  rw [variance,first]
  refine ⟨pos,?_⟩
  have packed := congrArg (fun μ : Measure (Space.list borel) =>
    μ.map (fun xs => entry xs 0) (entry_measurable 0)) same
  rw [Network.single_law, Measure.map_comp, Measure.map_comp] at packed
  rw [Measure.map_congr_function _ _ (entry_measurable i) (funext (kept i k)),
    Measure.map_congr_function _ _ (MeasurableMap.identity borel)
      (first := fun x => entry [x] 0) rfl,Measure.map_id] at packed
  exact packed

public theorem network_mass (n : Network) (i : Nat) (hi : i < n.length) (answer : Bool) :
    n.law (Set.preimage (fun xs => entry xs i) (event answer)) =
      ENNReal.ofReal (cdf (if answer then signal (n.meanAt i) (n.covarianceAt i i)
        else neg (signal (n.meanAt i) (n.covarianceAt i i)))) := by
  have measurable : borel.Measurable (event answer) := by
    cases answer
    · exact measurable_iic _
    · exact measurable_ioi _
  obtain ⟨pos,eq⟩ := node_law n i hi
  rw [← Measure.map_apply n.law _ (entry_measurable i) measurable, eq]
  exact mass _ _ pos _

end
end Probability.Analysis.Gaussian.Sign
