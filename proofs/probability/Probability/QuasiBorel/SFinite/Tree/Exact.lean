module

public import Probability.QuasiBorel.SFinite.Tree
public import Probability.Tree.Depth
meta import Trust.Claim

set_option autoImplicit false

namespace Probability.QuasiBorel.SFinite.Tree

@[expose] public section

open Probability.Measure hiding Space
open Probability.Real (ENNReal)

variable {signature : Signature.{0, 0} Nat}
  (fields : Fields (signature := signature)) (seeds : Seeds)

def outputDepth (output : (Output fields).Carrier) : Nat :=
  Probability.Tree.depth output.2

@[trust_claim] theorem tree_bound_measurable (sort fuel : Nat) :
    (Space.tree fields sort).toMeasurable.Measurable
      (fun tree => Probability.Tree.depth tree ≤ fuel) :=
  Space.tree_depth_measurable fields sort (set := fun depth => depth ≤ fuel) trivial

@[trust_claim] theorem output_bound_measurable (fuel : Nat) :
    (Output fields).toMeasurable.Measurable (fun tree => outputDepth fields tree ≤ fuel) := by
  intro random accepted
  induction accepted with
  | mk sort accepted => exact tree_bound_measurable fields sort fuel accepted
  | reparam measurable _ induction => exact measurable induction
  | @piecewise partition branches measurable _ induction =>
      have equal : Set.preimage (fun seed => branches (partition seed) seed)
          (fun tree => outputDepth fields tree ≤ fuel) =
          Set.iUnion (fun i seed => partition seed = i ∧ outputDepth fields (branches i seed) ≤ fuel) := by
        funext seed
        exact propext ⟨fun member => ⟨partition seed, rfl, member⟩,
          fun ⟨_, same, member⟩ => by subst same; exact member⟩
      have measured := Measure.Real.borel.iUnion fun i =>
        Measure.Real.borel.inter (measurable i) (induction i)
      exact equal.symm ▸ measured

@[trust_claim] theorem child_agree (fuel : Nat)
    (first second : FamilyHom (Input seeds) (Output fields))
    (agree : AgreeWithin (outputDepth fields) fuel first second) (sort : Nat)
    (input : (seeds sort).Carrier) :
    AgreeOn (fun tree => Probability.Tree.depth tree ≤ fuel)
      ((child fields seeds sort).operator first input)
      ((child fields seeds sort).operator second input) := by
  intro set measurable included
  change (bind (first ⟨sort, input⟩) (extract fields sort)).val set =
    (bind (second ⟨sort, input⟩) (extract fields sort)).val set
  rw [bind_val, bind_val, Measure.bind_apply _ _ @measurable, Measure.bind_apply _ _ @measurable]
  have agreed : AgreeOn (fun tree => outputDepth fields tree ≤ fuel)
      (first ⟨sort, input⟩) (second ⟨sort, input⟩) := agree ⟨sort, input⟩
  apply agreed.lintegral_eq (output_bound_measurable fields fuel)
  intro output outside
  rcases output with ⟨found, tree⟩
  by_cases same : found = sort
  · subst found
    have absent : ¬set tree := fun member => outside (included tree member)
    change (extract fields sort ⟨sort, tree⟩).val set = _
    simp only [extract, Space.sigmaCopair, Hom.apply]
    exact Measure.dirac_apply_of_not_mem _ tree @measurable absent
  · change (extract fields sort ⟨found, tree⟩).val set = _
    simp only [extract, Space.sigmaCopair, Hom.apply, dite_eq_right same]
    exact Measure.zero_apply set

@[trust_claim] theorem part_agree (fuel : Nat)
    (first second : FamilyHom (Input seeds) (Output fields))
    (agree : AgreeWithin (outputDepth fields) fuel first second) (sort : Nat)
    (ctor : signature.Ctor sort) (input : (Part fields seeds sort ctor).Carrier) :
    AgreeOn (fun tree => Probability.Tree.depth tree ≤ fuel + 1)
      ((part fields seeds sort ctor).operator first input)
      ((part fields seeds sort ctor).operator second input) := by
  let children : ∀ index : Fin (signature.arity sort ctor),
      PositiveMap (Input seeds) (Output fields) (Part fields seeds sort ctor)
        (Space.tree fields (signature.childSort sort ctor index)) :=
    fun index => (child fields seeds (signature.childSort sort ctor index)).precomp
      (Hom.comp (Space.project
        (fun index => seeds (signature.childSort sort ctor index)) index)
        (Space.second (fields sort ctor) _))
  have each : ∀ index, AgreeOn (fun tree => Probability.Tree.depth tree ≤ fuel)
      ((children index).operator first input) ((children index).operator second input) :=
    fun index => child_agree fields seeds fuel first second agree
      (signature.childSort sort ctor index) (input.2 index)
  have childrenAgree := PositiveMap.piFin_agree (signature.arity sort ctor)
    (fun index => Space.tree fields (signature.childSort sort ctor index)) children
    (fun _ tree => Probability.Tree.depth tree ≤ fuel)
    (fun index => tree_bound_measurable fields (signature.childSort sort ctor index) fuel)
    first second input each
  let field : PositiveMap (Input seeds) (Output fields) (Part fields seeds sort ctor)
      (fields sort ctor) := PositiveMap.constant _ _ (Hom.comp (unit (fields sort ctor)) (Space.first _ _))
  have fieldAgree : AgreeOn Set.univ (field.operator first input)
      (field.operator second input) := fun _ _ _ => rfl
  have paired := fieldAgree.product childrenAgree (fields sort ctor).toMeasurable.univ
  rw [← PositiveMap.product_operator, ← PositiveMap.product_operator] at paired
  exact paired.map (target := fun tree : (Space.tree fields sort).Carrier =>
    Probability.Tree.depth tree ≤ fuel + 1) (rollPart fields sort ctor) (fun value bounded => by
    refine ⟨trivial, fun index => ?_⟩
    have smaller := Probability.Tree.depth_child_lt ctor value.1 value.2 index
    change Probability.Tree.depth (Probability.Tree.node ctor value.1 value.2) ≤ fuel + 1 at bounded
    omega)

@[trust_claim] theorem operator_agree (coalgebra : Coalgebra fields seeds) (fuel : Nat)
    (first second : FamilyHom (Input seeds) (Output fields))
    (agree : AgreeWithin (outputDepth fields) fuel first second) :
    AgreeWithin (outputDepth fields) (fuel + 1)
      ((operator fields seeds coalgebra).operator first)
      ((operator fields seeds coalgebra).operator second) := by
  intro input set measurable bounded
  rcases input with ⟨sort, seed⟩
  have layers : ∀ input, AgreeOn (fun tree => Probability.Tree.depth tree ≤ fuel + 1)
      ((layer fields seeds sort).operator first input)
      ((layer fields seeds sort).operator second input) :=
    fun input => part_agree fields seeds fuel first second agree sort input.1 input.2
  have boundLaw := AgreeOn.bind (coalgebra sort seed)
    ((layer fields seeds sort).operator first) ((layer fields seeds sort).operator second) layers
  have total := boundLaw.map (target := fun output => outputDepth fields output ≤ fuel + 1)
    (Space.sigmaMk (Space.tree fields) sort) (fun _ within => within)
  exact total set @measurable bounded

@[trust_claim] theorem generateWithin_exact (coalgebra : Coalgebra fields seeds) (fuel : Nat) :
    AgreeWithin (outputDepth fields) fuel
      (generateWithin fields seeds coalgebra fuel) (generate fields seeds coalgebra) :=
  unroll_exact_within (operator fields seeds coalgebra) (outputDepth fields)
    (fun output => Probability.Tree.depth_positive output.2)
    (operator_agree fields seeds coalgebra) fuel

end

end Probability.QuasiBorel.SFinite.Tree
