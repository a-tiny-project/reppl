module

public import Probability.QuasiBorel.Domain.Recursive.Powerdomain
public import Probability.QuasiBorel.Domain.Store.Status

/-!
# The ambient heap

The recursive heap of a generative memo scope, `H ≅ lift (List (Σ σ, Cell_σ H))`,
over the real source. A cell stores a producer and a finite cache:

- `Producer_σ(H) = R(H) ⇒ (K_σ ⇒ (H ⇒ T(V_σ(H) × H)))`, open in the resolver
  `R(H) = Π τ, (handle × K_τ) ⇒ (H ⇒ T(V_τ(H) × H))`, the product over
  signatures of read-capability function spaces;
- `Cache_σ(H) = List (K_σ × (Running + Ready V_σ(H)))`, with the status of
  `Store.status`.

The equation is mixed-variance: function arguments read the heap at the swapped
input. `heap` assembles it from the combinators, and `solve_predomain` gives a
natural, locally continuous, minimal and total solution with the literal total
isomorphism at every mixed parameter.

Comparison always fixes list lengths, signature tags and Running/Ready tags. It
fixes the exact cache key sequences when the key orders are equality, as in the
discrete-key instance. Over an ordered key predomain, keys may increase
entrywise. Running and Ready are incomparable in every case.

This is the ambient s-finite store. It states no allocation, lookup, read,
hit/miss, frame or probability law, and no validity or duplicate-freedom
interface. It says nothing about a refined or probability store, valid
preworlds or a graded interpretation.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Predomain

public section

open Probability.Domain
open Probability.Measure.Real (borel Carrier)
open Probability.QuasiBorel.SFinite (realSource)

universe v x y z

set_option hygiene false in
set_option quotPrecheck false in
/-- The nullary product, the unit predomain at carrier universe `v`. -/
local notation "unit" =>
  Predomain.pi (fun index : PEmpty.{v + 1} => PEmpty.elim (C := Predomain.{0, v} _) index)

variable {PObj : Type x} {P : Expansion.{x, y, z} PObj} {Sig : Type v}
  (handle : Predomain.{0, v} realSource) (key : Sig → Predomain.{0, v} realSource)
  (value : Sig → RecursiveOperator P (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel))
    (expansion.{0, v} borel))

namespace Heap

/-- The product, over signatures, of the read-capability function spaces
`(handle × K_τ) ⇒ (H ⇒ T(V_τ × H))`. It is a type, not a read operation. -/
noncomputable def resolver :
    RecursiveOperator P (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel))
      (expansion.{0, v} borel) :=
  Operator.pi (fun signature => Operator.pureArrow
      (Operator.constant (Predomain.product handle (key signature)))
      (Operator.computation (value signature))
      (Operator.constant_totalAction _) (Operator.computation_totalAction _))
    (fun _ => Operator.pureArrow_totalAction _ _ _ _)

private theorem resolver_totalAction : Operator.TotalAction (resolver handle key value) :=
  Operator.pi_totalAction _ _

/-- A producer of signature `σ`: `R(H) ⇒ (K_σ ⇒ (H ⇒ T(V_σ × H)))`. -/
noncomputable def producer (signature : Sig) :
    RecursiveOperator P (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel))
      (expansion.{0, v} borel) :=
  Operator.pureArrow (resolver handle key value)
    (Operator.pureArrow (Operator.constant (key signature)) (Operator.computation (value signature))
      (Operator.constant_totalAction _) (Operator.computation_totalAction _))
    (resolver_totalAction handle key value) (Operator.pureArrow_totalAction _ _ _ _)

private theorem resolver_obj
    {object : (PObj × (Fin 1 → Predomain.{0, v} realSource)) × (PObj × (Fin 1 → Predomain.{0, v} realSource))} :
    (resolver handle key value).expanded.obj object = Predomain.pi (fun other : Sig =>
      exponential (Predomain.product handle (key other)) ((Operator.computation (value other)).expanded.obj object)) :=
  (Operator.pi_obj _ _).trans (congrArg Predomain.pi (funext fun _ =>
    (Operator.pureArrow_obj _ _ (Operator.constant_totalAction _) (Operator.computation_totalAction _)).trans
      (congrArg (fun A => exponential A _) (Operator.constant_obj _))))

private theorem producer_obj (signature : Sig)
    {object : (PObj × (Fin 1 → Predomain.{0, v} realSource)) × (PObj × (Fin 1 → Predomain.{0, v} realSource))} :
    (producer handle key value signature).expanded.obj object =
      exponential ((resolver handle key value).expanded.obj (object.2, object.1))
        (exponential (key signature) ((Operator.computation (value signature)).expanded.obj object)) :=
  (Operator.pureArrow_obj _ _ (resolver_totalAction handle key value)
      (Operator.pureArrow_totalAction _ _ (Operator.constant_totalAction _) (Operator.computation_totalAction _))).trans
    (congrArg (exponential _)
      ((Operator.pureArrow_obj _ _ (Operator.constant_totalAction _) (Operator.computation_totalAction _)).trans
        (congrArg (fun A => exponential A _) (Operator.constant_obj _))))

/-- `Running + Ready V_σ`: the tag `true` is Ready, with a value, and `false` is
Running. Its object is `Store.status` of the value's (`status_obj`). -/
noncomputable def status (signature : Sig) :
    RecursiveOperator P (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel))
      (expansion.{0, v} borel) :=
  Operator.sigma (fun tag : ULift.{v} Bool => cond tag.down (value signature) (Operator.constant unit))

/-- The status operator's object is the store status of the value's object. -/
theorem status_obj (signature : Sig)
    {object : (PObj × (Fin 1 → Predomain.{0, v} realSource)) × (PObj × (Fin 1 → Predomain.{0, v} realSource))} :
    (status value signature).expanded.obj object = Store.status ((value signature).expanded.obj object) := by
  refine (Operator.sigma_obj _).trans (congrArg Predomain.sigma (funext (fun tag => ?_)))
  obtain ⟨_ | _⟩ := tag
  · exact Operator.constant_obj _
  · rfl

/-- A finite cache `List (K_σ × (Running + Ready V_σ))`. -/
noncomputable def cache (signature : Sig) :
    RecursiveOperator P (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel))
      (expansion.{0, v} borel) :=
  Operator.list (Operator.product (Operator.constant (key signature)) (status value signature))

/-- A cell: a producer and its cache. -/
noncomputable def cell (signature : Sig) :
    RecursiveOperator P (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel))
      (expansion.{0, v} borel) :=
  Operator.product (producer handle key value signature) (cache key value signature)

end Heap

/-- `H ↦ lift (List (Σ σ, Cell_σ H))`, with the outer lift as `1 ⇒ lift X`. -/
noncomputable def heap :
    RecursiveOperator P (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel))
      (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel)) :=
  RecursiveOperator.pi (fun _ => Operator.arrow (Operator.constant unit)
    (Operator.list (Operator.sigma (fun signature => Heap.cell handle key value signature))))

/-- `heap` at parameters `(p⁻, p⁺)` and arguments `(negative, positive)`. The
resolver reads the swapped input. -/
theorem heap_applied (parameter : PObj × PObj)
    (negative positive : Fin 1 → Predomain.{0, v} realSource) :
    (heap handle key value).applied parameter negative positive = fun _ =>
      exponential unit (lift (Predomain.list (Predomain.sigma (fun signature : Sig =>
        Predomain.product
          (exponential
            (Predomain.pi (fun other : Sig =>
              exponential (Predomain.product handle (key other))
                (exponential (positive 0) (Predomain.powerdomain (Predomain.product
                  ((value other).applied (parameter.2, parameter.1) positive negative)
                  (negative 0))))))
            (exponential (key signature)
              (exponential (negative 0) (Predomain.powerdomain (Predomain.product
                ((value signature).applied parameter negative positive) (positive 0))))))
          (Predomain.list (Predomain.product (key signature)
            (Store.status ((value signature).applied parameter negative positive)))))))) := by
  funext _
  show (Operator.arrow (Operator.constant unit)
      (Operator.list (Operator.sigma (fun signature => Heap.cell handle key value signature)))).expanded.obj
        ((parameter.1, negative), (parameter.2, positive)) = _
  simp only [Heap.cell, Heap.cache, Operator.arrow_obj, Operator.constant_obj, Operator.list_obj,
    Operator.sigma_obj, Operator.product_obj, Heap.producer_obj, Heap.resolver_obj, Operator.computation_obj,
    Heap.status_obj]

/-- The ambient heap exists: a solution of `heap`, natural, locally continuous
and minimal, which restricts to total maps. At every mixed parameter `(p⁻, p⁺)`,
write `D` for the solution there and `D'` for the solution at `(p⁺, p⁻)`. Its
total roll, composed with the coherence and read through `(1 ⇒ X) ≅ X`, is a
total isomorphism `lift (List (Σ σ, Producer_σ × Cache_σ)) ≅ D`. The producer's
resolver reads `D` where the producer reads `D'`, and conversely. On a diagonal
parameter `D = D'`. -/
theorem heap_solution :
    ∃ (solution : MixedVariance P.expanded
        (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel)).expanded)
      (roll : ∀ parameter, (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel)).expanded.Iso
        ((heap handle key value).applied parameter (solution.obj (parameter.2, parameter.1))
          (solution.obj parameter))
        (solution.obj parameter)),
      (heap handle key value).Solution solution roll ∧
      (heap handle key value).TotalSolution solution roll ∧
      ∀ parameter : PObj × PObj,
        Nonempty ((totalCategory realSource).Iso
          (lift (Predomain.list (Predomain.sigma (fun signature : Sig =>
            Predomain.product
              (exponential
                (Predomain.pi (fun other : Sig =>
                  exponential (Predomain.product handle (key other))
                    (exponential (solution.obj parameter 0) (Predomain.powerdomain (Predomain.product
                      ((value other).applied (parameter.2, parameter.1) (solution.obj parameter)
                        (solution.obj (parameter.2, parameter.1)))
                      (solution.obj (parameter.2, parameter.1) 0))))))
                (exponential (key signature)
                  (exponential (solution.obj (parameter.2, parameter.1) 0)
                    (Predomain.powerdomain (Predomain.product
                      ((value signature).applied parameter (solution.obj (parameter.2, parameter.1))
                        (solution.obj parameter))
                      (solution.obj parameter 0))))))
              (Predomain.list (Predomain.product (key signature)
                (Store.status
                  ((value signature).applied parameter (solution.obj (parameter.2, parameter.1))
                    (solution.obj parameter)))))))))
          (solution.obj parameter 0)) := by
  haveI : Nonempty Carrier := ⟨Probability.Real.Construction.Dedekind.zero⟩
  obtain ⟨solution, roll, solved, total⟩ := solve_predomain borel (Fin 1) P (heap handle key value)
  refine ⟨solution, roll, solved, total, fun parameter => ?_⟩
  obtain ⟨applied⟩ := total.appliedIso parameter
  rw [heap_applied] at applied
  have unroll_roll : ∀ point, (applied.inv 0).val.toFun ((applied.hom 0).val.toFun point) = point :=
    fun point => congrArg (fun morphism => (morphism 0).val.toFun point) applied.inv_hom
  have roll_unroll : ∀ point, (applied.hom 0).val.toFun ((applied.inv 0).val.toFun point) = point :=
    fun point => congrArg (fun morphism => (morphism 0).val.toFun point) applied.hom_inv
  refine ⟨{ hom := Hom.comp (applied.hom 0) (exponentialUnit _).inv
            inv := Hom.comp (exponentialUnit _).hom (applied.inv 0)
            inv_hom := Hom.ext (fun point => ?_)
            hom_inv := Hom.ext (fun point => ?_) }⟩
  · change (exponentialUnit _).hom.val.toFun ((applied.inv 0).val.toFun
      ((applied.hom 0).val.toFun ((exponentialUnit _).inv.val.toFun point))) = point
    rw [unroll_roll]
    exact congrArg (fun morphism => morphism.val.toFun point) (exponentialUnit _).hom_inv
  · change (applied.hom 0).val.toFun ((exponentialUnit _).inv.val.toFun
      ((exponentialUnit _).hom.val.toFun ((applied.inv 0).val.toFun point))) = point
    have back := congrArg (fun morphism => morphism.val.toFun ((applied.inv 0).val.toFun point))
      (exponentialUnit _).inv_hom
    exact (congrArg (applied.hom 0).val.toFun back).trans (roll_unroll point)

end

end Probability.QuasiBorel.Domain.Predomain
