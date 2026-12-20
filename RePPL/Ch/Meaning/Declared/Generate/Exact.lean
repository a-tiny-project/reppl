module

public import RePPL.Ch.Meaning.Declared.Generate.Bounds
public import RePPL.Ch.Meaning.Declared.Generate.Depth
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Declared.Generate.Exact

open Probability Probability.QuasiBorel Meaning.Space.Data Meaning.Safe.Meaning Meaning.Space Meaning.Space.Types SFinite

variable {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children)
  (seed : Syntax.Type.Ty)

@[trust_claim] theorem kids_agree (fuel : Nat)
    (first second : FamilyHom (Semantic.Input seed) (Semantic.Output fields))
    (agree : AgreeWithin (SFinite.Tree.outputDepth (Fields.signatureFields fields)) fuel first
      second) :
    (head : Nat) →
      (rest : List Nat) →
      (input : (space (Syntax.Type.Ty.children (fun _ => seed) head rest)).Carrier) →
      AgreeOn (Depth.kidsWithin fields fuel head rest)
        ((Semantic.kids fields seed head rest).operator first input)
        ((Semantic.kids fields seed head rest).operator second input)
  | head, [], input =>
      SFinite.Tree.child_agree (Fields.signatureFields fields) (fun _ => space seed) fuel first
        second agree head input
  | head, next :: rest, input => by
      rw [Semantic.kids, PositiveMap.product_operator, PositiveMap.product_operator]
      exact (SFinite.Tree.child_agree (Fields.signatureFields fields) (fun _ => space seed) fuel
          first second agree head input.1).product
        (kids_agree fuel first second agree next rest input.2)
        (SFinite.Tree.tree_bound_measurable (Fields.signatureFields fields) head fuel)

@[trust_claim] theorem part_agree (fuel : Nat)
    (first second : FamilyHom (Semantic.Input seed) (Semantic.Output fields))
    (agree : AgreeWithin (SFinite.Tree.outputDepth (Fields.signatureFields fields)) fuel first
      second)
    (field : Syntax.Type.Ty) :
    (children' : List Nat) →
      (input : (space (Syntax.Type.Ty.part (fun _ => seed) children' field)).Carrier) →
      AgreeOn (Depth.partWithin fields fuel field children')
        ((Semantic.part fields seed field children').operator first input)
        ((Semantic.part fields seed field children').operator second input)
  | [], _ => fun _ _ _ => rfl
  | head :: rest, input => by
      rw [Semantic.part, PositiveMap.product_operator, PositiveMap.product_operator]
      have independent : AgreeOn Measure.Set.univ (pure (space field) input.1)
          (pure (space field) input.1) := fun _ _ _ => rfl
      have paired := independent.product
        (kids_agree fields seed fuel first second agree head rest input.2)
        (space field).toMeasurable.univ
      exact fun set measurable included =>
        paired set @measurable (fun value member => ⟨trivial, included value member⟩)

@[trust_claim] theorem layer_agree (fuel : Nat)
    (first second : FamilyHom (Semantic.Input seed) (Semantic.Output fields))
    (agree : AgreeWithin (SFinite.Tree.outputDepth (Fields.signatureFields fields)) fuel first
      second) :
    {ctors : List (List Nat)} →
      (list : Syntax.Type.FieldList ctors) →
      (input : (space (Syntax.Type.Ty.sumOf (list.parts (fun _ => seed)))).Carrier) →
      AgreeOn (Depth.layerWithin fields fuel list)
        ((Semantic.layer fields seed list).operator first input)
        ((Semantic.layer fields seed list).operator second input)
  | _, .nil, _ => fun _ _ _ => rfl
  | children' :: _, .cons field .nil, input =>
      part_agree fields seed fuel first second agree field children' input
  | children' :: laterKids :: _, .cons field (.cons next rest), input => by
      change Sum (space (Syntax.Type.Ty.part (fun _ => seed) children' field)).Carrier
        (space (Syntax.Type.Ty.sumOf ((Syntax.Type.FieldList.cons (children := laterKids) next rest).parts (fun _ => seed)))).Carrier at input
      cases input with
      | inl input =>
          exact (part_agree fields seed fuel first second agree field children' input).map
            (Space.inl _ _) (fun _ within => within)
      | inr input =>
          exact (layer_agree fuel first second agree (.cons next rest) input).map (Space.inr _ _)
            (fun _ within => within)

@[trust_claim] theorem operator_agree (coalgebra : Semantic.Coalgebra fields seed) (fuel : Nat)
    (first second : FamilyHom (Semantic.Input seed) (Semantic.Output fields))
    (agree : AgreeWithin (SFinite.Tree.outputDepth (Fields.signatureFields fields)) fuel first
      second) :
    AgreeWithin (SFinite.Tree.outputDepth (Fields.signatureFields fields)) (fuel + 1)
      ((Semantic.operator fields seed coalgebra).operator first)
      ((Semantic.operator fields seed coalgebra).operator second) := by
  intro input set measurable included
  rcases input with ⟨sort, initial⟩
  have layers := AgreeOn.bind (coalgebra sort initial)
    ((Semantic.layer fields seed (fields.at sort)).operator first)
    ((Semantic.layer fields seed (fields.at sort)).operator second)
    (layer_agree fields seed fuel first second agree (fields.at sort))
  have rolled := layers.map (target := fun tree => Tree.depth tree ≤ fuel + 1)
    (Data.roll fields sort) (fun value within => Depth.roll_shallow fields fuel sort value within)
  have tagged := rolled.map
    (target := fun output =>
      SFinite.Tree.outputDepth (Fields.signatureFields fields) output ≤ fuel + 1)
    (Space.sigmaMk (fun sort => space (.data children fields sort)) sort) (fun _ within => within)
  exact tagged set @measurable included

@[trust_claim] theorem generateWithin_exact {context : Syntax.Core.Ctx} (fuel : Nat)
    (coalgebra : Surface.Derived.Declared.Generate.Coalgebra fields seed context)
    (coalgebraSafe : ∀ sort, Safe (coalgebra sort) Measure.Set.univ) (sort : Nat)
    (initial : Syntax.Core.Val context seed) (initialSafe : Safe initial Measure.Set.univ)
    (input : (environment context).Carrier) :
    AgreeOn (fun tree => Tree.depth tree ≤ fuel)
      (meaning (Surface.Derived.Declared.Generate.generateWithin fuel coalgebra sort initial)
        (Safe.generateWithin_safe fuel coalgebra coalgebraSafe sort initial initialSafe) input)
      (Bounds.generate coalgebra coalgebraSafe sort initial initialSafe input) := by
  rw [Unfolding.generateWithin_reads fuel coalgebra coalgebraSafe sort initial initialSafe input]
  exact SFinite.Tree.child_agree (Fields.signatureFields fields) (fun _ => space seed) fuel _ _
    (unroll_exact_within
      (Semantic.operator fields seed (Unfolding.readCoalgebra coalgebra coalgebraSafe input))
      (SFinite.Tree.outputDepth (Fields.signatureFields fields))
      (fun output => Tree.depth_positive output.2)
      (operator_agree fields seed (Unfolding.readCoalgebra coalgebra coalgebraSafe input)) fuel)
    sort _

end RePPL.Ch.Meaning.Declared.Generate.Exact
