module

public import RePPL.Ch.Meaning.Declared.Generate.Safe
public import Probability.QuasiBorel.SFinite.Tree.Exact
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Declared.Generate.Semantic

open Probability Probability.QuasiBorel Meaning.Space.Data Meaning.Space Meaning.Space.Types SFinite

variable {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children)
  (seed : Syntax.Type.Ty)

noncomputable section

abbrev Input := Space.sigma (fun _ : Nat => space seed)
abbrev Output := SFinite.Tree.Output (Fields.signatureFields fields)
abbrev Coalgebra := ∀ sort, FamilyHom (space seed) (space (fields.layerOver (fun _ => seed) sort))

noncomputable def child (sort : Nat) :
    PositiveMap (Input seed) (Output fields) (space seed) (space (.data children fields sort)) :=
  SFinite.Tree.child (Fields.signatureFields fields) (fun _ => space seed) sort

noncomputable def kids :
    (first : Nat) →
      (rest : List Nat) →
      PositiveMap (Input seed) (Output fields)
        (space (Syntax.Type.Ty.children (fun _ => seed) first rest))
        (space (Syntax.Type.Ty.children (.data children fields) first rest))
  | first, [] => child fields seed first
  | first, next :: rest =>
      ((child fields seed first).precomp (Space.first _ _)).product
        ((kids next rest).precomp (Space.second _ _))

noncomputable def part (field : Syntax.Type.Ty) :
    (children' : List Nat) →
      PositiveMap (Input seed) (Output fields)
        (space (Syntax.Type.Ty.part (fun _ => seed) children' field))
        (space (Syntax.Type.Ty.part (.data children fields) children' field))
  | [] => PositiveMap.constant _ _ (unit (space field))
  | first :: rest =>
      (PositiveMap.constant _ _ (Hom.comp (unit (space field)) (Space.first _ _))).product
        ((kids fields seed first rest).precomp (Space.second _ _))

noncomputable def layer :
    {ctors : List (List Nat)} →
      (list : Syntax.Type.FieldList ctors) →
      PositiveMap (Input seed) (Output fields)
        (space (Syntax.Type.Ty.sumOf (list.parts (fun _ => seed))))
        (space (Syntax.Type.Ty.sumOf (list.parts (.data children fields))))
  | _, .nil => PositiveMap.constant _ _ (zeroFamily _ _)
  | children' :: _, .cons field .nil => part fields seed field children'
  | children' :: _, .cons field (.cons next rest) =>
      ((part fields seed field children').map (Space.inl _ _)).copair
        ((layer (.cons next rest)).map (Space.inr _ _))

noncomputable def operator (coalgebra : Coalgebra fields seed) :
    PositiveMap (Input seed) (Output fields) (Input seed) (Output fields) :=
  PositiveMap.sigmaCopair fun sort =>
    (((PositiveMap.constant _ _ (coalgebra sort)).compose (layer fields seed (fields.at sort))).map
        (Data.roll fields sort)).map
      (Space.sigmaMk (fun sort => space (.data children fields sort)) sort)

@[trust_claim] theorem kids_mass (family : FamilyHom (Input seed) (Output fields))
    (bounded : MassBound family) :
    (first : Nat) → (rest : List Nat) → MassBound ((kids fields seed first rest).operator family)
  | first, [] =>
      SFinite.Tree.child_mass (Fields.signatureFields fields) (fun _ => space seed) family bounded
        first
  | first, next :: rest =>
      PositiveMap.massBound_product _ _ family
        (PositiveMap.massBound_precomp _ _ family
          (SFinite.Tree.child_mass (Fields.signatureFields fields) (fun _ => space seed) family
            bounded first))
        (PositiveMap.massBound_precomp _ _ family (kids_mass family bounded next rest))

@[trust_claim] theorem part_mass (family : FamilyHom (Input seed) (Output fields))
    (bounded : MassBound family) (field : Syntax.Type.Ty) :
    (children' : List Nat) → MassBound ((part fields seed field children').operator family)
  | [] => fun input => (mass_pure input).symm ▸ Real.ENNReal.le_refl _
  | first :: rest =>
      PositiveMap.massBound_product _ _ family
        (fun input => (mass_pure input.1).symm ▸ Real.ENNReal.le_refl _)
        (PositiveMap.massBound_precomp _ _ family (kids_mass fields seed family bounded first rest))

@[trust_claim] theorem layer_mass (family : FamilyHom (Input seed) (Output fields))
    (bounded : MassBound family) :
    {ctors : List (List Nat)} →
      (list : Syntax.Type.FieldList ctors) →
      MassBound ((layer fields seed list).operator family)
  | _, .nil => by
      intro input
      change Real.ENNReal.le (mass _ (zero _)) Real.ENNReal.one
      rw [mass_zero]
      exact Real.ENNReal.zero_le _
  | children' :: _, .cons field .nil => part_mass fields seed family bounded field children'
  | children' :: _, .cons field (.cons next rest) => by
      intro input
      cases input with
      | inl value =>
          exact PositiveMap.massBound_map _ _ family
            (part_mass fields seed family bounded field children') value
      | inr value =>
          exact PositiveMap.massBound_map _ _ family (layer_mass family bounded (.cons next rest))
            value

@[trust_claim] theorem preserves_mass (coalgebra : Coalgebra fields seed)
    (bounded : ∀ sort, MassBound (coalgebra sort)) (family : FamilyHom (Input seed) (Output fields))
    (familyBound : MassBound family) :
    MassBound ((operator fields seed coalgebra).operator family) :=
  PositiveMap.massBound_sigmaCopair _ family fun sort =>
    PositiveMap.massBound_map _ _ family
      (PositiveMap.massBound_map _ _ family
        (PositiveMap.massBound_compose _ _ family (bounded sort)
          (layer_mass fields seed family familyBound (fields.at sort))))

@[trust_claim] theorem child_zero (sort : Nat) (initial : (space seed).Carrier) :
    (child fields seed sort).operator (zeroFamily (Input seed) (Output fields)) initial =
      zero (space (.data children fields sort)) :=
  zero_bind _

@[trust_claim] theorem child_step (coalgebra : Coalgebra fields seed)
    (family : FamilyHom (Input seed) (Output fields)) (sort : Nat)
    (initial : (space seed).Carrier) :
    (child fields seed sort).operator ((operator fields seed coalgebra).operator family) initial =
      SFinite.map (Data.roll fields sort)
        (SFinite.bind (coalgebra sort initial)
          ((layer fields seed (fields.at sort)).operator family)) := by
  change SFinite.bind (SFinite.map (Space.sigmaMk (fun sort => space (.data children fields sort)) sort)
    (SFinite.map (Data.roll fields sort)
      (SFinite.bind (coalgebra sort initial) ((layer fields seed (fields.at sort)).operator family))))
    (SFinite.Tree.extract (Fields.signatureFields fields) sort) = _
  rw [SFinite.bind_map]
  have extracts : Hom.comp (SFinite.Tree.extract (Fields.signatureFields fields) sort)
        (Space.sigmaMk (fun sort => space (.data children fields sort)) sort) =
      unit (space (.data children fields sort)) := by
    apply Hom.ext
    intro value
    simp only [Hom.comp_apply, Space.sigmaMk, SFinite.Tree.extract, Space.sigmaCopair, Hom.apply, dite_eq_ite,
      ite_true]
  rw [extracts, SFinite.bind_unit]

end

end RePPL.Ch.Meaning.Declared.Generate.Semantic
