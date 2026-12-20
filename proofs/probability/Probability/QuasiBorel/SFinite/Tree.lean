module

public import Probability.QuasiBorel.Tree
public import Probability.QuasiBorel.SFinite.Iteration.Assembly
meta import Trust.Claim

set_option autoImplicit false

namespace Probability.QuasiBorel.SFinite.Tree

@[expose] public section

open Probability.Measure hiding Space
open Probability.Real (ENNReal)

variable {signature : Signature.{0, 0} Nat}

abbrev Fields := ∀ sort, signature.Ctor sort → Space.{0, 0} realSource
abbrev Seeds := Nat → Space.{0, 0} realSource

variable (fields : Fields (signature := signature)) (seeds : Seeds)

abbrev Input := Space.sigma seeds
abbrev Output := Space.sigma (Space.tree fields)

noncomputable def extract (sort : Nat) : FamilyHom (Output fields) (Space.tree fields sort) :=
  Space.sigmaCopair fun found =>
    if same : found = sort then by
      subst found
      exact unit (Space.tree fields sort)
    else zeroFamily _ _

@[trust_claim] theorem extract_mass (sort : Nat) : MassBound (extract fields sort) := by
  intro input
  rcases input with ⟨found, tree⟩
  by_cases same : found = sort
  · subst found
    simp only [extract, Space.sigmaCopair, Hom.apply]
    change ENNReal.le (mass _ (pure _ tree)) ENNReal.one
    exact (mass_pure tree).symm ▸ ENNReal.le_refl ENNReal.one
  · simp only [extract, Space.sigmaCopair, Hom.apply, dite_eq_right same]
    change ENNReal.le (mass (Space.tree fields sort) (zero (Space.tree fields sort))) ENNReal.one
    rw [mass_zero]
    exact ENNReal.zero_le _

noncomputable def child (sort : Nat) :
    PositiveMap (Input seeds) (Output fields) (seeds sort) (Space.tree fields sort) :=
  (PositiveMap.call (Space.sigmaMk seeds sort)).compose
    (PositiveMap.constant (Input seeds) (Output fields) (extract fields sort))

abbrev Part (sort : Nat) (ctor : signature.Ctor sort) :=
  Space.product (fields sort ctor)
    (Space.pi fun index : Fin (signature.arity sort ctor) => seeds (signature.childSort sort ctor index))

def rollPart (sort : Nat) (ctor : signature.Ctor sort) :
    Hom (Space.product (fields sort ctor)
      (Space.pi fun index : Fin (signature.arity sort ctor) =>
        Space.tree fields (signature.childSort sort ctor index))) (Space.tree fields sort) :=
  Hom.comp (Space.treeRoll fields sort) (Space.sigmaMk (fun constructor : signature.Ctor sort =>
    Space.product (fields sort constructor)
      (Space.pi fun index : Fin (signature.arity sort constructor) =>
        Space.tree fields (signature.childSort sort constructor index))) ctor)

noncomputable def part (sort : Nat) (ctor : signature.Ctor sort) :
    PositiveMap (Input seeds) (Output fields) (Part fields seeds sort ctor) (Space.tree fields sort) :=
  ((PositiveMap.constant (Input seeds) (Output fields)
    (Hom.comp (unit (fields sort ctor)) (Space.first _ _))).product
      (PositiveMap.piFin (signature.arity sort ctor)
        (fun index => Space.tree fields (signature.childSort sort ctor index))
        (fun index => (child fields seeds (signature.childSort sort ctor index)).precomp
          (Hom.comp (Space.project _ index) (Space.second _ _))))).map (rollPart fields sort ctor)

noncomputable def layer (sort : Nat) :
    PositiveMap (Input seeds) (Output fields) (Space.treeLayer fields seeds sort) (Space.tree fields sort) :=
  PositiveMap.sigmaCopair (part fields seeds sort)

abbrev Coalgebra := ∀ sort, FamilyHom (seeds sort) (Space.treeLayer fields seeds sort)

noncomputable def operator (coalgebra : Coalgebra fields seeds) :
    PositiveMap (Input seeds) (Output fields) (Input seeds) (Output fields) :=
  PositiveMap.sigmaCopair fun sort =>
    ((PositiveMap.constant (Input seeds) (Output fields) (coalgebra sort)).compose
      (layer fields seeds sort)).map (Space.sigmaMk (Space.tree fields) sort)

noncomputable def generateWithin (coalgebra : Coalgebra fields seeds) (fuel : Nat) :
    FamilyHom (Input seeds) (Output fields) :=
  unroll (operator fields seeds coalgebra) fuel

noncomputable def generate (coalgebra : Coalgebra fields seeds) :
    FamilyHom (Input seeds) (Output fields) :=
  least (operator fields seeds coalgebra)

@[trust_claim] theorem child_mass (family : FamilyHom (Input seeds) (Output fields))
    (bounded : MassBound family) (sort : Nat) :
    MassBound ((child fields seeds sort).operator family) :=
  PositiveMap.massBound_compose _ _ family (fun input => bounded ⟨sort, input⟩)
    (extract_mass fields sort)

@[trust_claim] theorem part_mass (family : FamilyHom (Input seeds) (Output fields))
    (bounded : MassBound family) (sort : Nat) (ctor : signature.Ctor sort) :
    MassBound ((part fields seeds sort ctor).operator family) := by
  apply PositiveMap.massBound_map
  apply PositiveMap.massBound_product
  · intro input
    change ENNReal.le (mass _ (pure _ input.1)) ENNReal.one
    exact (mass_pure input.1).symm ▸ ENNReal.le_refl ENNReal.one
  · apply PositiveMap.massBound_piFin
    intro index
    exact PositiveMap.massBound_precomp _ _ family (child_mass fields seeds family bounded _)

@[trust_claim] theorem preserves_mass (coalgebra : Coalgebra fields seeds)
    (bounded : ∀ sort, MassBound (coalgebra sort))
    (family : FamilyHom (Input seeds) (Output fields)) (familyBound : MassBound family) :
    MassBound ((operator fields seeds coalgebra).operator family) := by
  apply PositiveMap.massBound_sigmaCopair
  intro sort
  apply PositiveMap.massBound_map
  apply PositiveMap.massBound_compose
  · exact bounded sort
  · exact PositiveMap.massBound_sigmaCopair _ family (part_mass fields seeds family familyBound sort)

@[trust_claim] theorem generateWithin_mass_le_one (coalgebra : Coalgebra fields seeds)
    (bounded : ∀ sort, MassBound (coalgebra sort)) (fuel : Nat) :
    MassBound (generateWithin fields seeds coalgebra fuel) :=
  unroll_mass_le_one _ (preserves_mass fields seeds coalgebra bounded) fuel

@[trust_claim] theorem generate_mass_le_one (coalgebra : Coalgebra fields seeds)
    (bounded : ∀ sort, MassBound (coalgebra sort)) :
    MassBound (generate fields seeds coalgebra) :=
  least_mass_le_one _ (preserves_mass fields seeds coalgebra bounded)

@[trust_claim] theorem generateWithin_mono (coalgebra : Coalgebra fields seeds)
    {first second : Nat} (ordered : first ≤ second) :
    Below (generateWithin fields seeds coalgebra first) (generateWithin fields seeds coalgebra second) :=
  unroll_le _ ordered

@[trust_claim] theorem generate_sup (coalgebra : Coalgebra fields seeds) (input : (Input seeds).Carrier)
    {set : Set (Output fields).Carrier} (measurable : (Output fields).toMeasurable.Measurable set) :
    (generate fields seeds coalgebra input).val set =
      ENNReal.iSup (fun fuel => (generateWithin fields seeds coalgebra fuel input).val set) :=
  least_apply _ input @measurable

end

end Probability.QuasiBorel.SFinite.Tree
