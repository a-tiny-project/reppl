module

public import Probability.QuasiBorel.SFinite.Probability.Normalized
public import Probability.QuasiBorel.SFinite.Scale
public import Probability.QuasiBorel.Probability.Monad
public import Probability.Measure.Extended.Ratio
public import Probability.Measure.Normalization
public import Probability.Measure.Extended.Order
public import Probability.QuasiBorel.Sum
public import Probability.QuasiBorel.SFinite.Glue

@[expose] public section

/-!
# Normalization of s-finite law families

This module assembles normalization as a quasi-Borel morphism. A family of
s-finite laws whose mass is finite and nonzero at every point normalizes to a
family of probability laws:

```
normalize f = toProbabilityHom ∘ subtypeLift (scale ∘ ⟨reciprocal ∘ mass, id⟩ ∘ f)
```

The reciprocal weight is the measurable density ratio `1 / w`, so no new
random-family argument is needed. Each normalized law is the measure-level
`Measure.normalize` of its input. Normalization fixes probability families,
ignores finite nonzero rescaling, and commutes with pushforward.

The total normalizer needs no mass premise. It classifies each point by its
law's mass: zero mass, infinite mass, or finite and nonzero mass, where it
returns the normalized probability law. The classes are preimages of Borel
sets under the mass morphism, and case assembly glues the three answers into
one morphism into the sum space `normalization space`.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.SFinite

open Probability.Measure hiding Space
open Probability.Real (ENNReal NNReal)

universe u v w

/-- Reciprocal weight `w ↦ 1 / w` as a quasi-Borel endomorphism of the weight space. -/
noncomputable def reciprocal : Hom weightSpace weightSpace :=
  Hom.ofMeasurable (ENNRealMeasurable.densityRatio
    (ENNRealMeasurable.constant ennrealBorel ENNReal.one) ENNRealMeasurable.identity).measurableMap

@[simp] theorem reciprocal_apply (weight : ENNReal) :
    reciprocal weight = ENNReal.densityRatio ENNReal.one weight := rfl

/-- Scaling a normalizable measure by the reciprocal of its mass normalizes it. -/
private theorem smul_reciprocal_eq_normalize {α : Type v} {measurable : Probability.Measure.Space α}
    (measure : Measure measurable) (defined : Measure.IsNormalizable measure) :
    Measure.smul (ENNReal.densityRatio ENNReal.one (measure Set.univ)) measure =
      Measure.normalize measure defined := by
  rcases ENNReal.exists_finite_of_finite defined.finite.univ_finite with ⟨mass, total⟩
  have nonzero : mass ≠ NNReal.zero := by
    intro equal
    apply defined.nonzero
    rw [total, equal]
    rfl
  have inverse : ENNReal.mul (measure Set.univ)
      (ENNReal.finite (NNReal.div NNReal.one mass)) = ENNReal.one := by
    rw [total]
    change ENNReal.finite (NNReal.mul mass (NNReal.div NNReal.one mass)) = ENNReal.one
    rw [NNReal.mul_div_cancel NNReal.one nonzero]
    rfl
  have ratio := ENNReal.densityRatio_mul_of_finite defined.finite.univ_finite
    defined.nonzero (ENNReal.finite (NNReal.div NNReal.one mass))
  rw [inverse] at ratio
  rw [ratio, Measure.normalize_eq_of_total_eq measure defined total]

variable {space : Space.{0, u} realSource}

/-- Rescale an s-finite law by the reciprocal of its total mass. -/
noncomputable def rescale (space : Space.{0, u} realSource) : Hom (object space) (object space) :=
  Hom.comp (scale space)
    (Space.pair (Hom.comp reciprocal (mass space)) (Hom.identity (object space)))

theorem rescale_val (law : Law space) :
    (rescale space law).val =
      Measure.smul (ENNReal.densityRatio ENNReal.one (law.val Set.univ)) law.val :=
  scale_val (ENNReal.densityRatio ENNReal.one (law.val Set.univ)) law

/-- On a law of finite nonzero mass, rescaling is measure-level normalization. -/
theorem rescale_eq_normalize (law : Law space) (ready : Measure.IsNormalizable law.val) :
    (rescale space law).val = Measure.normalize law.val ready := by
  rw [rescale_val]
  exact smul_reciprocal_eq_normalize law.val ready

theorem rescale_probability (law : Law space) (ready : Measure.IsNormalizable law.val) :
    Measure.IsProbability (rescale space law).val := by
  rw [rescale_eq_normalize law ready]
  exact Measure.normalize_isProbability law.val ready

variable {domain : Space.{0, v} realSource}

/-- Normalize a family of s-finite laws whose mass is finite and nonzero at every point. -/
noncomputable def normalize (family : Hom domain (object space))
    (ready : ∀ point, Measure.IsNormalizable (family point).val) :
    Hom domain (Probability.object space) :=
  Hom.comp (Normalized.toProbabilityHom space)
    ((Hom.comp (rescale space) family).subtypeLift (fun law => Measure.IsProbability law.val)
      (fun point => rescale_probability (family point) (ready point)))

/-- Each normalized law is the measure-level normalization of its input. -/
theorem normalize_val (family : Hom domain (object space))
    (ready : ∀ point, Measure.IsNormalizable (family point).val) (point : domain.Carrier) :
    (normalize family ready point).val.val = Measure.normalize (family point).val (ready point) :=
  rescale_eq_normalize (family point) (ready point)

/-- Normalization fixes families of probability laws. -/
theorem normalize_ofProbability (family : Hom domain (Probability.object space))
    (ready : ∀ point,
      Measure.IsNormalizable ((Hom.comp (ofProbabilityHom space) family) point).val) :
    normalize (Hom.comp (ofProbabilityHom space) family) ready = family := by
  apply Hom.ext
  intro point
  apply Probability.Law.ext
  apply Subtype.ext
  rw [normalize_val]
  exact Measure.normalize_eq_self (ofProbability_probability (family point))

/-- Normalization ignores a pointwise weight that keeps every law normalizable. -/
theorem normalize_scale (weight : Hom domain weightSpace) (family : Hom domain (object space))
    (ready : ∀ point, Measure.IsNormalizable (family point).val)
    (scaledReady : ∀ point, Measure.IsNormalizable
      ((Hom.comp (scale space) (Space.pair weight family)) point).val) :
    normalize (Hom.comp (scale space) (Space.pair weight family)) scaledReady =
      normalize family ready := by
  apply Hom.ext
  intro point
  apply Probability.Law.ext
  apply Subtype.ext
  rw [normalize_val, normalize_val]
  have equal := scale_val (weight point) (family point)
  have scaled : Measure.IsNormalizable (Measure.smul (weight point) (family point).val) :=
    equal ▸ scaledReady point
  exact (Measure.normalize_congr equal (scaledReady point) scaled).trans
    (Measure.normalize_smul (family point).val (ready point) (weight point) scaled)

/-- Normalization commutes with pushforward along a quasi-Borel morphism. -/
theorem map_normalize {target : Space.{0, w} realSource} (function : Hom space target)
    (family : Hom domain (object space))
    (ready : ∀ point, Measure.IsNormalizable (family point).val)
    (mappedReady : ∀ point,
      Measure.IsNormalizable ((Hom.comp (map function) family) point).val) :
    Hom.comp (Probability.map function) (normalize family ready) =
      normalize (Hom.comp (map function) family) mappedReady := by
  apply Hom.ext
  intro point
  apply Probability.Law.ext
  apply Subtype.ext
  rw [normalize_val, Hom.comp_apply, Probability.map_val]
  change (normalize family ready point).val.val.map function function.toMeasurable = _
  rw [normalize_val, ← Measure.normalize_map]
  exact Measure.normalize_congr (map_val function (family point)).symm _ _

/-- What the total normalizer returns: a probability law, or the class of a law
with no normalization, zero mass (left tag) or infinite mass (right tag). -/
noncomputable def normalization (space : Space.{0, u} realSource) : Space realSource :=
  Space.sum (Probability.object space)
    (Space.sum (Space.terminal realSource) (Space.terminal realSource))

/-- The points where a family's mass is zero. -/
def zeroMass (family : Hom domain (object space)) : Set domain.Carrier :=
  Set.preimage (Hom.comp (mass space) family) (ennrealSingleton ENNReal.zero)

/-- The points where a family's mass is infinite. -/
def infiniteMass (family : Hom domain (object space)) : Set domain.Carrier :=
  Set.preimage (Hom.comp (mass space) family) (ennrealSingleton ENNReal.top)

/-- The points where a family's mass is finite and nonzero. -/
def normalizable (family : Hom domain (object space)) : Set domain.Carrier :=
  Set.inter (Set.complement (zeroMass family)) (Set.complement (infiniteMass family))

theorem zeroMass_measurable (family : Hom domain (object space)) :
    domain.toMeasurable.Measurable (zeroMass family) :=
  (weight_measurable (Hom.comp (mass space) family)).singleton ENNReal.zero

theorem infiniteMass_measurable (family : Hom domain (object space)) :
    domain.toMeasurable.Measurable (infiniteMass family) :=
  (weight_measurable (Hom.comp (mass space) family)).singleton ENNReal.top

theorem normalizable_measurable (family : Hom domain (object space)) :
    domain.toMeasurable.Measurable (normalizable family) :=
  domain.toMeasurable.inter (domain.toMeasurable.complement (zeroMass_measurable family))
    (domain.toMeasurable.complement (infiniteMass_measurable family))

/-- A point is in the normalizable set exactly when its law is normalizable. -/
theorem normalizable_iff (family : Hom domain (object space)) (point : domain.Carrier) :
    normalizable family point ↔ Measure.IsNormalizable (family point).val := by
  constructor
  · intro member
    refine ⟨⟨?_⟩, member.1⟩
    have finite : (family point).val Set.univ ≠ ENNReal.top := member.2
    cases equal : (family point).val Set.univ with
    | finite _ => trivial
    | top => exact absurd equal finite
  · intro ready
    refine ⟨ready.nonzero, fun infinite => ?_⟩
    have finite := ready.finite.univ_finite
    have equal : (family point).val Set.univ = ENNReal.top := infinite
    rw [equal] at finite
    exact finite

/-- The class off the normalizable set: zero mass or infinite mass. -/
noncomputable def massClass (family : Hom domain (object space)) :
    Hom domain (Space.sum (Space.terminal realSource) (Space.terminal realSource)) :=
  Hom.extend (zeroMass_measurable family) (Hom.constant _ _ (Sum.inl ()))
    (Hom.constant _ _ (Sum.inr ()))

/-- The normalized laws on the normalizable set. -/
noncomputable def normalizedPart (family : Hom domain (object space)) :
    Hom (domain.subtype (normalizable family)) (Probability.object space) :=
  normalize (Hom.comp family (domain.subtypeVal (normalizable family)))
    (fun point => (normalizable_iff family point.val).mp point.property)

/-- The total normalizer: the normalized probability law where the mass is
finite and nonzero, and the mass class elsewhere. -/
noncomputable def normalizeTotal (family : Hom domain (object space)) :
    Hom domain (normalization space) :=
  Hom.cases (normalizable_measurable family)
    (Hom.comp (Space.inl _ _) (normalizedPart family))
    (Hom.comp (Space.inr _ _) (Hom.comp (massClass family) (domain.subtypeVal _)))

/-- Where the mass is finite and nonzero, the total normalizer returns the
normalized law. -/
theorem normalizeTotal_normalizable (family : Hom domain (object space))
    (point : domain.Carrier) (ready : Measure.IsNormalizable (family point).val) :
    ∃ law : (Probability.object space).Carrier, normalizeTotal family point = Sum.inl law ∧
      law.val.val = Measure.normalize (family point).val ready := by
  have member := (normalizable_iff family point).mpr ready
  let inside : (domain.subtype (normalizable family)).Carrier := ⟨point, member⟩
  refine ⟨normalizedPart family inside, ?_, ?_⟩
  · exact Hom.cases_inside (normalizable_measurable family) _ _ point member
  · exact normalize_val _ _ inside

/-- Where the mass is zero, the total normalizer returns the zero-mass class. -/
theorem normalizeTotal_zero (family : Hom domain (object space)) (point : domain.Carrier)
    (zero : (family point).val Set.univ = ENNReal.zero) :
    normalizeTotal family point = Sum.inr (Sum.inl ()) := by
  have nonmember : ¬normalizable family point := fun member => member.1 zero
  have answer : massClass family point = Sum.inl () :=
    Hom.extend_inside (zeroMass_measurable family) _ _ point zero
  exact (Hom.cases_outside (normalizable_measurable family) _ _ point nonmember).trans
    (congrArg Sum.inr answer)

/-- Where the mass is infinite, the total normalizer returns the infinite-mass
class. -/
theorem normalizeTotal_infinite (family : Hom domain (object space)) (point : domain.Carrier)
    (infinite : (family point).val Set.univ = ENNReal.top) :
    normalizeTotal family point = Sum.inr (Sum.inr ()) := by
  have nonmember : ¬normalizable family point := fun member => member.2 infinite
  have nonzero : ¬zeroMass family point := fun zero =>
    ENNReal.noConfusion (infinite.symm.trans zero)
  have answer : massClass family point = Sum.inr () :=
    Hom.extend_outside (zeroMass_measurable family) _ _ point nonzero
  exact (Hom.cases_outside (normalizable_measurable family) _ _ point nonmember).trans
    (congrArg Sum.inr answer)

/-- The total normalizer reads only the law it classifies: equal laws at two
points of two families give the same answer. -/
theorem normalizeTotal_congr_at {other : Space.{0, w} realSource}
    (left : Hom domain (object space)) (right : Hom other (object space))
    {leftPoint : domain.Carrier} {rightPoint : other.Carrier}
    (equal : left leftPoint = right rightPoint) :
    normalizeTotal left leftPoint = normalizeTotal right rightPoint := by
  by_cases zero : (left leftPoint).val Set.univ = ENNReal.zero
  · rw [normalizeTotal_zero left leftPoint zero,
      normalizeTotal_zero right rightPoint (equal ▸ zero)]
  · by_cases infinite : (left leftPoint).val Set.univ = ENNReal.top
    · rw [normalizeTotal_infinite left leftPoint infinite,
        normalizeTotal_infinite right rightPoint (equal ▸ infinite)]
    · have leftReady := (normalizable_iff left leftPoint).mp ⟨zero, infinite⟩
      have rightReady : Measure.IsNormalizable (right rightPoint).val := equal ▸ leftReady
      obtain ⟨leftLaw, leftAnswer, leftValue⟩ :=
        normalizeTotal_normalizable left leftPoint leftReady
      obtain ⟨rightLaw, rightAnswer, rightValue⟩ :=
        normalizeTotal_normalizable right rightPoint rightReady
      rw [leftAnswer, rightAnswer]
      apply congrArg Sum.inl
      apply Probability.Law.ext
      apply Subtype.ext
      rw [leftValue, rightValue]
      exact Measure.normalize_congr (congrArg Subtype.val equal) leftReady rightReady

end Probability.QuasiBorel.SFinite
