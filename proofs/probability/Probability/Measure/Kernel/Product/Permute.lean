module

public import Probability.Measure.Kernel.Product.Finite
public import Probability.Measure.Exchangeable.Perm
import Probability.Measure.Kernel.Product.Transport

set_option autoImplicit false

/-! # Permuting the lanes of a finite product

A finite product of s-finite kernels does not depend on the order of its lanes:
reading the product through a permutation of `Fin extent` is the product of the
permuted family (`finProduct_permute`). At a successor extent the permutation
sends some lane `a` to lane `0`; the product split at `a` (`finProduct_split`) is
that lane's measure beside the product of the others, and the others are
permuted among themselves by `Perm.removeAt`, so induction finishes the step.
-/

namespace Probability.Measure

open Probability.Real

universe u v

namespace Kernel

variable {α : Type u} {β : Type v} {source : Space α} {target : Space β}

public section

private theorem laneSkip_eq_skip {extent : Nat} (lane : Fin (extent + 1)) (position : Fin extent) :
    laneSkip lane position = Exchangeable.skip lane position :=
  rfl

/-- A finite product read through a permutation of its lanes is the product of
the permuted family. -/
theorem finProduct_permute :
    (extent : Nat) → (family : Fin extent → Kernel source target) →
    (finite : ∀ lane, IsSFinite (family lane)) → (σ : Exchangeable.Perm extent) → (input : α) →
    (finProduct extent family finite input).map (fun table lane => table (σ.inverse lane))
        (Space.pi_reindex (fun _ : Fin extent => target) σ.inverse) =
      finProduct extent (fun lane => family (σ.inverse lane)) (fun lane => finite (σ.inverse lane))
        input
  | 0, family, finite, σ, input => by
      rw [finProduct_dirac 0 family finite (values := fun lane => lane.elim0) fun lane => lane.elim0,
        finProduct_dirac 0 _ _ (values := fun lane => lane.elim0) fun lane => lane.elim0,
        Measure.map_dirac]
      exact congrArg _ (funext fun lane => lane.elim0)
  | extent + 1, family, finite, σ, input => by
      let first := σ.inverse 0
      let rest := σ.removeAt 0
      have spec : ∀ position : Fin extent,
          laneSkip first (rest.inverse position) = σ.inverse position.succ := fun position => by
        rw [laneSkip_eq_skip, Exchangeable.Perm.removeAt_spec]
        exact congrArg σ.inverse (Fin.ext (by simp [Exchangeable.skip_val]))
      have restMeasurable : MeasurableMap (Space.pi fun _ : Fin extent => target)
          (Space.pi fun _ : Fin extent => target) (fun table lane => table (rest.inverse lane)) :=
        Space.pi_reindex (fun _ : Fin extent => target) rest.inverse
      have pairMeasurable : MeasurableMap (Space.product target (Space.pi fun _ : Fin extent => target))
          (Space.product target (Space.pi fun _ : Fin extent => target))
          (fun pair => (pair.1, fun lane => pair.2 (rest.inverse lane))) :=
        Space.product_map (MeasurableMap.identity target) restMeasurable
      have factored : (fun table : Fin (extent + 1) → β => fun lane => table (σ.inverse lane)) =
          fun table => (fun pair : β × (Fin extent → β) => (Fin.cases pair.1 pair.2 :
            Fin (extent + 1) → β))
            ((fun pair : β × (Fin extent → β) => (pair.1, fun lane => pair.2 (rest.inverse lane)))
              (laneSplit first table)) := by
        funext table lane
        cases lane using Fin.cases with
        | zero => rfl
        | succ position =>
            show table (σ.inverse position.succ) = table (laneSkip first (rest.inverse position))
            rw [spec]
      have swapped := Measure.prod_map_right (family first input)
        (finProduct extent (fun position => family (laneSkip first position))
          (fun position => finite (laneSkip first position)) input)
        ((IsSFinite.finProduct extent _ fun position => finite (laneSkip first position)).measure input)
        (fun table lane => table (rest.inverse lane)) restMeasurable
      have tail := finProduct_permute extent (fun position => family (laneSkip first position))
        (fun position => finite (laneSkip first position)) rest input
      rw [Measure.map_congr_function _ _
          (MeasurableMap.comp (cons_measurable fun _ : Fin (extent + 1) => target)
            (MeasurableMap.comp pairMeasurable (laneSplit_measurable first))) factored,
        ← Measure.map_comp _ _ _ (MeasurableMap.comp pairMeasurable (laneSplit_measurable first))
          (cons_measurable fun _ : Fin (extent + 1) => target),
        ← Measure.map_comp _ _ _ (laneSplit_measurable first) pairMeasurable,
        finProduct_split extent family finite first input,
        ← swapped,
        finProduct_succ_apply]
      congr 1
      have moved := tail.trans (finProduct_congr_at extent _ _
        (fun position => family (σ.inverse position.succ))
        (fun position => finite (σ.inverse position.succ)) input input fun position => by
          show family (laneSkip first (rest.inverse position)) input =
            family (σ.inverse position.succ) input
          rw [spec])
      rw [Measure.prod_congr_right _ _
        ((IsSFinite.finProduct extent _ fun position => finite (σ.inverse position.succ)).measure
          input) moved]

end

end Kernel

end Probability.Measure
