module

public import Probability.Measure.Integral.Density.Algebra
public import Probability.Measure.Integral.Density.AlmostEverywhere
import Probability.Measure.Integral.Lebesgue.Transport
public import Probability.Measure.Additive.Atom

set_option autoImplicit false

/-!
# Densities read at atoms

A reference counts when every measure has its own point masses as density
against it. On a countable space with measurable singletons, a reference that
gives every point unit mass counts: both sides of the density equation agree at
every atom, and atoms fix a measure there.
-/

namespace Probability.Measure

open Probability.Real

universe u

variable {alpha : Type u} {space : Space alpha}

public theorem lintegral_restrict_singleton (measure : Measure space) {point : alpha}
    (singleton : space.Measurable (Set.singleton point)) (function : alpha → ENNReal) :
    lintegral (measure.restrict (Set.singleton point)) function =
      ENNReal.mul (function point) (measure (Set.singleton point)) := by
  rw [Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_dirac_of_measurable_singleton _ _ _ singleton, ENNReal.mul_comm]

namespace Measure

/-- A density weights a measurable singleton by its value there. -/
public theorem withDensity_singleton (reference : Measure space) (density : alpha → ENNReal)
    {point : alpha} (singleton : space.Measurable (Set.singleton point)) :
    reference.withDensity density (Set.singleton point) =
      ENNReal.mul (density point) (reference (Set.singleton point)) := by
  rw [withDensity_apply _ _ singleton, lintegral_restrict_singleton _ singleton]

public theorem withDensity_singleton_indicator (reference : Measure space) (weight : ENNReal)
    {point : alpha} (singleton : space.Measurable (Set.singleton point)) :
    reference.withDensity (ennrealIndicator (Set.singleton point) fun _ => weight) =
      smul (ENNReal.mul weight (reference (Set.singleton point))) (dirac space point) := by
  rw [withDensity_indicator _ _ singleton, withDensity_const, restrict_singleton, smul_smul]

public theorem IsDensity.apply_singleton {candidate reference : Measure space}
    {density : alpha → ENNReal} (law : IsDensity candidate reference density)
    {point : alpha} (singleton : space.Measurable (Set.singleton point)) :
    candidate (Set.singleton point) = ENNReal.mul (density point) (reference (Set.singleton point)) :=
  (congrArg (fun measure : Measure space => measure (Set.singleton point)) law).trans
    (withDensity_singleton _ _ singleton)

public theorem isDensity_iff_atoms (code : alpha → Nat) (injective : Function.Injective code)
    (singletons : ∀ point, space.Measurable (Set.singleton point))
    {candidate reference : Measure space} {density : alpha → ENNReal} :
    IsDensity candidate reference density ↔ ∀ point, candidate (Set.singleton point) =
      ENNReal.mul (density point) (reference (Set.singleton point)) := by
  constructor
  · exact fun law point => law.apply_singleton (singletons point)
  · intro atoms
    exact ext_of_atoms code injective singletons fun point =>
      (atoms point).trans (withDensity_singleton _ _ (singletons point)).symm

public theorem isDensity_iff_atoms_on {region : Set alpha} (code : Subtype region → Nat)
    (injective : Function.Injective code)
    (singletons : ∀ point : Subtype region, space.Measurable (Set.singleton point.val))
    {candidate reference : Measure space} {density : alpha → ENNReal} :
    IsDensity candidate reference density ↔
      (∀ point : Subtype region, candidate (Set.singleton point.val) =
        ENNReal.mul (density point.val) (reference (Set.singleton point.val))) ∧
      IsDensity (candidate.restrict (Set.complement region))
        (reference.restrict (Set.complement region)) density := by
  have outside := space.complement (Space.measurable_of_countable_singletons code injective singletons)
  constructor
  · intro law
    exact ⟨fun point => law.apply_singleton (singletons point),
      law ▸ (withDensity_restrict reference density outside).symm⟩
  · rintro ⟨atoms, rest⟩
    exact (ext_iff_atoms_on code injective singletons).2
      ⟨fun point => (atoms point).trans (withDensity_singleton _ _ (singletons point)).symm,
        rest.eq_withDensity.trans (withDensity_restrict reference density outside)⟩

public theorem isDensity_iff_at_point {candidate base : Measure space}
    {density : alpha → ENNReal} {point : alpha} (measurable : space.Measurable (Set.singleton point)) :
    Measure.IsDensity candidate base density ↔
      candidate (Set.singleton point) = ENNReal.mul (density point) (base (Set.singleton point)) ∧
      Measure.IsDensity (candidate.restrict (Set.complement (Set.singleton point)))
        (base.restrict (Set.complement (Set.singleton point))) density := by
  have unique (p : Subtype (Set.singleton point)) : p.val = point := p.property
  rw [Measure.isDensity_iff_atoms_on (region := Set.singleton point) (fun _ => 0)
    (fun p q _ => Subtype.ext ((unique p).trans (unique q).symm))
    (fun p => by simpa only [unique p] using measurable)]
  constructor
  · exact fun ⟨atoms, rest⟩ => ⟨atoms ⟨point, rfl⟩, rest⟩
  · exact fun ⟨atom, rest⟩ => ⟨fun p => by simpa only [unique p] using atom, rest⟩

public theorem withDensity_eq_iff_at_point {reference : Measure space} {left right : alpha → ENNReal}
    {point : alpha} (measurable : space.Measurable (Set.singleton point))
    (away : (reference.restrict (Set.complement (Set.singleton point))).AEEq left right) :
    reference.withDensity left = reference.withDensity right ↔
      ENNReal.mul (left point) (reference (Set.singleton point)) =
        ENNReal.mul (right point) (reference (Set.singleton point)) := by
  change IsDensity (reference.withDensity left) reference right ↔ _
  rw [isDensity_iff_at_point measurable, withDensity_singleton _ _ measurable]
  exact ⟨And.left, fun atPoint => ⟨atPoint,
    (withDensity_restrict reference left (space.complement measurable)).symm.trans
      (withDensity_congr_ae away)⟩⟩

public theorem IsDensity.unit_atom_of_eq_mass {candidate reference : Measure space}
    {density : alpha → ENNReal} (law : IsDensity candidate reference density)
    {point : alpha} (singleton : space.Measurable (Set.singleton point))
    (equal : density point = candidate (Set.singleton point))
    (finite : ENNReal.Finite (density point)) (positive : density point ≠ ENNReal.zero) :
    reference (Set.singleton point) = ENNReal.one := by
  apply ENNReal.mul_right_cancel_of_finite finite (ENNReal.zero_lt_iff_ne_zero.mpr positive)
  rw [ENNReal.mul_comm, ← law.apply_singleton singleton, ← equal, ENNReal.one_mul]

/-- Every measure is its point masses against the reference. -/
@[expose] public def Counts (reference : Measure space) : Prop :=
  ∀ measure : Measure space,
    IsDensity measure reference fun point => measure (Set.singleton point)

public theorem Counts.unit_atom {reference : Measure space} (counts : Counts reference)
    {point : alpha} (singleton : space.Measurable (Set.singleton point)) :
    reference (Set.singleton point) = ENNReal.one := by
  have unit := dirac_apply_of_mem space point singleton rfl
  have law := counts (dirac space point)
  exact law.unit_atom_of_eq_mass singleton rfl (unit ▸ True.intro)
    (unit ▸ ENNReal.one_ne_zero)

/-- A reference with unit mass at every point counts, on a countable space with
measurable singletons. -/
public theorem counts_of_atoms (code : alpha → Nat) (injective : Function.Injective code)
    (singletons : ∀ point, space.Measurable (Set.singleton point))
    {reference : Measure space}
    (unit : ∀ point, reference (Set.singleton point) = ENNReal.one) :
    Counts reference := fun measure =>
  (isDensity_iff_atoms code injective singletons).2 fun point => by rw [unit point, ENNReal.mul_one]

end Measure

end Probability.Measure
