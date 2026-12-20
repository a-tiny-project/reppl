module

public import Probability.Analysis.Categorical
public import Probability.Measure.Kernel.Composition.Bind.ListSum
public import Probability.Real.Nonnegative.ListSum

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Auxiliary.Pairs

open Probability.Real Probability.Measure Probability.Analysis

variable {ι κ : Type} {X : Space ι} {Y : Space κ}

noncomputable def weighted (X : Space ι) (points : List ι) (weight : ι → NNReal) : Measure X :=
  Measure.listSum (points.map fun point =>
    Measure.smul (ENNReal.finite (weight point)) (Measure.dirac X point))

noncomputable def shares (X : Space ι) (points : List ι) (weight : ι → NNReal) : Measure X :=
  Measure.listSum (points.map fun point =>
    Measure.smul (categoricalShare points weight point) (Measure.dirac X point))

theorem shares_weighted (points : List ι) (weight : ι → NNReal)
    (positive : NNReal.additiveLaws.listSum (points.map weight) ≠ NNReal.zero) :
    shares X points weight =
      Measure.smul (ENNReal.finite (NNReal.div NNReal.one
          (NNReal.additiveLaws.listSum (points.map weight))))
        (weighted X points weight) := by
  unfold shares weighted
  rw [Measure.smul_listSum, List.map_map]
  refine congrArg Measure.listSum (List.map_congr_left fun point _ => ?_)
  show _ = Measure.smul _ (Measure.smul _ _)
  rw [Measure.smul_smul, ENNReal.finite_mul_finite]
  unfold categoricalShare
  refine congrArg (fun factor => Measure.smul (ENNReal.finite factor) _) ?_
  apply NNReal.mul_right_cancel positive
  rw [NNReal.div_mul_cancel _ positive, NNReal.mul_comm (NNReal.div _ _), NNReal.mul_assoc,
    NNReal.div_mul_cancel _ positive, NNReal.mul_one]

theorem listSum_perm {left right : List (Measure X)} (permutation : left.Perm right) :
    Measure.listSum left = Measure.listSum right := by
  apply Measure.ext
  intro set measurable
  rw [Measure.listSum_apply _ measurable, Measure.listSum_apply _ measurable]
  exact ENNReal.additiveLaws.listSum_perm (permutation.map _)

theorem listSum_smul (measure : Measure X) {γ : Type} (indices : List γ) (weight : γ → NNReal) :
    Measure.listSum (indices.map fun index =>
        Measure.smul (ENNReal.finite (weight index)) measure) =
      Measure.smul (ENNReal.finite (NNReal.additiveLaws.listSum (indices.map weight)))
        measure := by
  induction indices with
  | nil => exact (Measure.zero_smul measure).symm
  | cons index rest induction =>
      show Measure.add _ (Measure.listSum (rest.map _)) = _
      rw [induction]
      apply Measure.ext
      intro set measurable
      rw [Measure.add_apply_measurable _ _ measurable,
        Measure.smul_apply_measurable _ _ measurable,
        Measure.smul_apply_measurable _ _ measurable,
        Measure.smul_apply_measurable _ _ measurable]
      show _ = ENNReal.mul (ENNReal.add (ENNReal.finite (weight index))
        (ENNReal.finite (NNReal.additiveLaws.listSum (rest.map weight)))) _
      rw [ENNReal.mul_comm (ENNReal.finite (weight index)),
        ENNReal.mul_comm (ENNReal.finite (NNReal.additiveLaws.listSum (rest.map weight))),
        ← ENNReal.mul_add, ENNReal.mul_comm]

theorem spread (points : List ι) (weight : ι → NNReal) :
    Measure.smul (ENNReal.finite (NNReal.additiveLaws.listSum (points.map weight)))
        (shares X points weight) =
      weighted X points weight := by
  unfold shares weighted
  rw [Measure.smul_listSum, List.map_map]
  refine congrArg Measure.listSum (List.map_congr_left fun point member => ?_)
  show Measure.smul _ (Measure.smul (categoricalShare points weight point) _) = _
  rw [Measure.smul_smul]
  refine congrArg (fun factor => Measure.smul factor (Measure.dirac X point)) ?_
  unfold categoricalShare
  rw [ENNReal.finite_mul_finite]
  refine congrArg ENNReal.finite ?_
  by_cases zero : NNReal.additiveLaws.listSum (points.map weight) = NNReal.zero
  · rw [zero, NNReal.zero_mul]
    exact (NNReal.listSum_member_zero weight points point member zero).symm
  · exact NNReal.mul_div_cancel _ zero

theorem spread_of_agrees (points : List ι) (weight : ι → NNReal) (measure : Measure X)
    (agrees : NNReal.additiveLaws.listSum (points.map weight) ≠ NNReal.zero →
      measure = shares X points weight) :
    Measure.smul (ENNReal.finite (NNReal.additiveLaws.listSum (points.map weight))) measure =
      weighted X points weight := by
  by_cases zero : NNReal.additiveLaws.listSum (points.map weight) = NNReal.zero
  · rw [← spread, zero]
    show Measure.smul ENNReal.zero _ = Measure.smul ENNReal.zero _
    rw [Measure.zero_smul, Measure.zero_smul]
  · rw [agrees zero]
    exact spread points weight

theorem spread_uniform (points : List ι) (weight : NNReal) :
    Measure.smul (ENNReal.finite (NNReal.additiveLaws.listSum (points.map fun _ => weight)))
        (shares X points fun _ => NNReal.one) =
      weighted X points fun _ => weight := by
  have total : NNReal.additiveLaws.listSum (points.map fun _ => weight) =
      NNReal.mul weight (NNReal.additiveLaws.listSum (points.map fun _ => NNReal.one)) := by
    refine Eq.trans ?_ (NNReal.semiring.listSum_map_mul_left points weight fun _ => NNReal.one)
    exact congrArg NNReal.additiveLaws.listSum
      (List.map_congr_left fun _ _ => (NNReal.mul_one weight).symm)
  rw [total, ← ENNReal.finite_mul_finite, ← Measure.smul_smul, spread points fun _ => NNReal.one]
  unfold weighted
  rw [Measure.smul_listSum, List.map_map]
  refine congrArg Measure.listSum (List.map_congr_left fun point _ => ?_)
  show Measure.smul _ (Measure.smul (ENNReal.finite NNReal.one) _) = _
  rw [Measure.smul_smul, ENNReal.finite_mul_finite, NNReal.mul_one]

theorem weighted_bind (points : List ι) (weight : ι → NNReal) (kernel : Kernel X Y) :
    (weighted X points weight).bind kernel =
      Measure.listSum (points.map fun point =>
        Measure.smul (ENNReal.finite (weight point)) (kernel point)) := by
  unfold weighted
  rw [Measure.listSum_bind, List.map_map]
  refine congrArg Measure.listSum (List.map_congr_left fun point _ => ?_)
  show (Measure.smul _ (Measure.dirac X point)).bind kernel = _
  rw [Measure.smul_bind, Measure.dirac_bind]

theorem shares_map (points : List ι) (weight : ι → NNReal) (function : ι → κ)
    (measurable : MeasurableMap X Y function) (image : κ → NNReal)
    (agree : ∀ point, point ∈ points → weight point = image (function point)) :
    (shares X points weight).map function measurable = shares Y (points.map function) image := by
  have total : NNReal.additiveLaws.listSum (points.map weight) =
      NNReal.additiveLaws.listSum ((points.map function).map image) := by
    rw [List.map_map]
    exact NNReal.additiveLaws.listSum_map_congr points agree
  unfold shares
  rw [Measure.listSum_map, List.map_map, List.map_map]
  refine congrArg Measure.listSum (List.map_congr_left fun point member => ?_)
  show (Measure.smul _ (Measure.dirac X point)).map function measurable =
    Measure.smul _ (Measure.dirac Y (function point))
  rw [Measure.map_smul, Measure.map_dirac]
  refine congrArg (fun factor => Measure.smul factor (Measure.dirac Y (function point))) ?_
  unfold categoricalShare
  rw [total, agree point member]

def pairsOut (left : List ι) (out : ι → List κ) : List (ι × κ) :=
  left.flatMap fun point => (out point).map fun aux => (point, aux)

def pairsBack (right : List κ) (back : κ → List ι) : List (ι × κ) :=
  right.flatMap fun aux => (back aux).map fun point => (point, aux)

noncomputable def rowTotal (out : ι → List κ) (joint : ι → κ → NNReal) (point : ι) : NNReal :=
  NNReal.additiveLaws.listSum ((out point).map (joint point))

noncomputable def columnTotal (back : κ → List ι) (joint : ι → κ → NNReal) (aux : κ) : NNReal :=
  NNReal.additiveLaws.listSum ((back aux).map fun point => joint point aux)

theorem carries (left : List ι) (out : ι → List κ) (right : List κ) (back : κ → List ι)
    (joint : ι → κ → NNReal) (same : (pairsOut left out).Perm (pairsBack right back))
    (kernel : Kernel X Y)
    (spreads : ∀ point, point ∈ left →
      Measure.smul (ENNReal.finite (rowTotal out joint point)) (kernel point) =
        weighted Y (out point) (joint point)) :
    (weighted X left (rowTotal out joint)).bind kernel =
      weighted Y right (columnTotal back joint) := by
  rw [weighted_bind]
  have rows : (left.map fun point =>
        Measure.smul (ENNReal.finite (rowTotal out joint point)) (kernel point)) =
      left.map fun point => Measure.listSum ((out point).map fun aux =>
        Measure.smul (ENNReal.finite (joint point aux)) (Measure.dirac Y aux)) :=
    List.map_congr_left fun point member => spreads point member
  have fromLeft : (left.flatMap fun point => (out point).map fun aux =>
        Measure.smul (ENNReal.finite (joint point aux)) (Measure.dirac Y aux)) =
      (pairsOut left out).map fun pair =>
        Measure.smul (ENNReal.finite (joint pair.1 pair.2)) (Measure.dirac Y pair.2) := by
    simp [pairsOut, List.map_flatMap, List.map_map, Function.comp_def]
  have fromRight : ((pairsBack right back).map fun pair =>
        Measure.smul (ENNReal.finite (joint pair.1 pair.2)) (Measure.dirac Y pair.2)) =
      right.flatMap fun aux => (back aux).map fun point =>
        Measure.smul (ENNReal.finite (joint point aux)) (Measure.dirac Y aux) := by
    simp [pairsBack, List.map_flatMap, List.map_map, Function.comp_def]
  rw [rows, ← Measure.listSum_flatMap, fromLeft, listSum_perm (same.map _), fromRight,
    Measure.listSum_flatMap]
  unfold weighted
  refine congrArg Measure.listSum (List.map_congr_left fun aux _ => ?_)
  exact listSum_smul (Measure.dirac Y aux) (back aux) fun point => joint point aux

theorem carries_back (left : List ι) (out : ι → List κ) (right : List κ) (back : κ → List ι)
    (joint : ι → κ → NNReal) (same : (pairsOut left out).Perm (pairsBack right back))
    (kernel : Kernel Y X)
    (spreads : ∀ aux, aux ∈ right →
      Measure.smul (ENNReal.finite (columnTotal back joint aux)) (kernel aux) =
        weighted X (back aux) fun point => joint point aux) :
    (weighted Y right (columnTotal back joint)).bind kernel =
      weighted X left (rowTotal out joint) := by
  have swapped : (pairsOut right back).Perm (pairsBack left out) := by
    have mapped := (same.symm.map Prod.swap)
    have fromRight : (pairsBack right back).map Prod.swap = pairsOut right back := by
      simp [pairsBack, pairsOut, List.map_flatMap, List.map_map, Function.comp_def]
    have fromLeft : (pairsOut left out).map Prod.swap = pairsBack left out := by
      simp [pairsBack, pairsOut, List.map_flatMap, List.map_map, Function.comp_def]
    rw [fromRight, fromLeft] at mapped
    exact mapped
  exact carries right back left out (fun aux point => joint point aux) swapped kernel spreads

theorem invariant (left : List ι) (out : ι → List κ) (right : List κ) (back : κ → List ι)
    (joint : ι → κ → NNReal) (same : (pairsOut left out).Perm (pairsBack right back))
    (forward : Kernel X Y) (backward : Kernel Y X)
    (rows : ∀ point, point ∈ left →
      Measure.smul (ENNReal.finite (rowTotal out joint point)) (forward point) =
        weighted Y (out point) (joint point))
    (columns : ∀ aux, aux ∈ right →
      Measure.smul (ENNReal.finite (columnTotal back joint aux)) (backward aux) =
        weighted X (back aux) fun point => joint point aux) :
    ((weighted X left (rowTotal out joint)).bind forward).bind backward =
      weighted X left (rowTotal out joint) := by
  rw [carries left out right back joint same forward rows,
    carries_back left out right back joint same backward columns]

theorem listSum_ne_zero {ι : Type} (weight : ι → NNReal) {point : ι} (nonzero : weight point ≠ NNReal.zero) :
    ∀ {points : List ι}, point ∈ points →
      NNReal.additiveLaws.listSum (points.map weight) ≠ NNReal.zero
  | _ :: rest, member, zero => by
      have split := NNReal.add_eq_zero_iff.mp zero
      cases List.mem_cons.mp member with
      | inl here => exact nonzero (here ▸ split.1)
      | inr there => exact listSum_ne_zero weight nonzero there split.2

end RePPL.Inference.MCMC.Auxiliary.Pairs
