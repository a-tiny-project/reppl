module

public import Probability.Measure.Exchangeable.History
public import Probability.Measure.Kernel.Product.Transport
public import Probability.Measure.Kernel.Product
public import Probability.Measure.Kernel.Product.Permute

set_option autoImplicit false

/-!
# Permutation invariance of product powers

The `n`-fold power of an s-finite base is the finite product of `n` copies of
the base (`power_eq_finProduct`): appending the last draw is inserting it at the
last lane, and the product splits at that lane (`Kernel.finProduct_split`). So
every permutation leaves each power unchanged (`power_permute`), as the
constant-family instance of `Kernel.finProduct_permute`.
-/

namespace Probability.Measure.Exchangeable

open Probability.Real

public section

universe u v w

variable {α : Type u} {n : Nat}

theorem skip_last (k : Fin n) : skip (Fin.last n) k = k.castSucc :=
  Fin.ext (by rw [skip_val]; simp [k.isLt])

theorem map_congr_function {β : Type v} {γ : Type w} {source : Space β}
    (measure : Measure source)
    {first second : β → γ} {Z : Space γ} (equal : first = second)
    (firstMeasurable : MeasurableMap source Z first)
    (secondMeasurable : MeasurableMap source Z second) :
    measure.map first firstMeasurable = measure.map second secondMeasurable := by
  subst equal
  rfl

private theorem laneInsert_last (h : Fin n → α) (y : α) :
    Kernel.laneInsert (Fin.last n) (y, h) = snoc h y := by
  funext index
  unfold Kernel.laneInsert Kernel.laneOther snoc
  by_cases below : index.val < n
  · simp [below, Fin.val_last]
  · have last : index.val = n := by have := index.isLt; omega
    simp [last, Fin.val_last]

/-- The `n`-fold power is the finite product of `n` copies of the base. -/
theorem power_eq_finProduct {Y : Space α} (base : Measure Y) (finite : Measure.SFinite base) :
    ∀ n : Nat, power base finite n =
      Kernel.finProduct n (fun _ => Kernel.const (Space.discrete Unit) base)
        (fun _ => Kernel.IsSFinite.const _ finite) ()
  | 0 => by
      rw [power_zero, Kernel.finProduct_dirac 0 _ _ (values := fun lane => lane.elim0)
        fun lane => lane.elim0]
      exact congrArg _ (funext fun lane => lane.elim0)
  | n + 1 => by
      have rest := power_eq_finProduct base finite n
      have restFinite := (Kernel.IsSFinite.finProduct n
        (fun _ => Kernel.const (Space.discrete Unit) base)
        fun _ => Kernel.IsSFinite.const _ finite).measure ()
      have split := Kernel.finProduct_split n (fun _ => Kernel.const (Space.discrete Unit) base)
        (fun _ => Kernel.IsSFinite.const _ finite) (Fin.last n) ()
      rw [power_succ]
      calc
        _ = ((Measure.prod (power base finite n) base finite).map
            (fun pair => (pair.2, pair.1)) (Space.swap_measurable _ _)).map
            (Kernel.laneInsert (Fin.last n)) (Kernel.laneInsert_measurable (Fin.last n)) := by
          exact (Measure.map_congr_function _ (snoc_measurable Y n)
              (MeasurableMap.comp (Kernel.laneInsert_measurable (Fin.last n))
                (Space.swap_measurable _ _))
              (funext fun pair => (laneInsert_last pair.1 pair.2).symm)).trans
            (Measure.map_comp _ _ _ (Space.swap_measurable _ _)
              (Kernel.laneInsert_measurable (Fin.last n))).symm
        _ = (Measure.prod base (power base finite n) (power_sfinite base finite n)).map
            (Kernel.laneInsert (Fin.last n)) (Kernel.laneInsert_measurable (Fin.last n)) := by
          rw [Measure.prod_swap (power_sfinite base finite n) finite]
        _ = ((Kernel.finProduct (n + 1) (fun _ => Kernel.const (Space.discrete Unit) base)
              (fun _ => Kernel.IsSFinite.const _ finite) ()).map
              (Kernel.laneSplit (Fin.last n)) (Kernel.laneSplit_measurable (Fin.last n))).map
            (Kernel.laneInsert (Fin.last n)) (Kernel.laneInsert_measurable (Fin.last n)) := by
          rw [split]
          congr 1
          rw [Measure.prod_congr_right base (power_sfinite base finite n) restFinite rest]
          rfl
        _ = _ := by
          rw [Measure.map_comp, Measure.map_congr_function _ _ (MeasurableMap.identity _)
            (funext fun table => Kernel.laneInsert_split (Fin.last n) table), Measure.map_id]

/-- Every permutation leaves each power of the base unchanged. -/
theorem power_permute {Y : Space α} (base : Measure Y) (finite : Measure.SFinite base)
    (n : Nat) (σ : Perm n) :
    (power base finite n).map (permute σ) (permute_measurable Y σ) = power base finite n := by
  rw [power_eq_finProduct base finite n]
  exact Kernel.finProduct_permute n _ _ σ ()

end

end Probability.Measure.Exchangeable
