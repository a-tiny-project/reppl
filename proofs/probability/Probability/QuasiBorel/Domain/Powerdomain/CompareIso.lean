module

public import Probability.QuasiBorel.Domain.Powerdomain.Compare
public import Probability.QuasiBorel.SFinite.Standard.Surjective
public import Probability.Measure.Kernel.Supremum

/-!
# Represented laws and `T (discrete X)`

Under the closure premise `RepresentedOmegaClosed X`, that accepted families
of represented laws have represented setwise limits, every generated family of
`T (discrete X)` is the image of an accepted family of laws
(`represented_random`). Generated families start from `generate_lawful`.

The represented laws, setwise ordered, form the predomain
`representedLaws X closed`. `ofRepresented` is `ofLaw (discrete X)` on it, and
`readLaw` reads a point's mass on each measurable set at the set's indicator
(`readLaw_apply`). The two are inverse (`compare_iso_of_represented_closed`).

At a standard-Borel carrier the premise holds
(`representedOmegaClosed_of_standardBorel`): families of laws are s-finite
kernels (Corollary 2), and increasing limits of s-finite kernels into a
standard-Borel target are s-finite (`Kernel.IsSFinite.iSupIncreasing`).

`RepresentedOmegaClosed` is a premise only: it chooses no representative, and
no uniqueness of extension is assumed.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Powerdomain

public section

open Probability.Domain
open Probability.Measure hiding Space
open Probability.Measure.Real (borel Carrier)
open Probability.Real (ENNReal)
open Probability.QuasiBorel.SFinite (realSource weightSpace Law)
open Probability.QuasiBorel.Domain.Predomain hiding kleisli strength
open Probability.QuasiBorel.Domain.Factorization

universe v

/-! ### The closure premise -/

variable {X : Space.{0, v} realSource}

/-- Accepted families of represented laws that increase setwise have an
accepted family of represented setwise limits. A premise only. -/
def RepresentedOmegaClosed (X : Space.{0, v} realSource) : Prop :=
  ∀ (chain : Nat → Carrier → Law X)
    (increasing : ∀ seed index region, X.toMeasurable.Measurable region →
      ENNReal.le ((chain index seed).val region) ((chain (index + 1) seed).val region)),
    (∀ index, (SFinite.object X).Random (chain index)) →
      ∃ family : Carrier → Law X, (SFinite.object X).Random family ∧
        ∀ seed, (family seed).val =
          Measure.iSupIncreasing (fun index => (chain index seed).val) (increasing seed)

/-- The setwise limit of an increasing chain of represented laws, represented
by the premise at the constant families. -/
private noncomputable def representedSup (closed : RepresentedOmegaClosed X)
    (chain : Nat → Law X)
    (increasing : ∀ index region, X.toMeasurable.Measurable region →
      ENNReal.le ((chain index).val region) ((chain (index + 1)).val region)) : Law X :=
  ⟨Measure.iSupIncreasing (fun index => (chain index).val) increasing, by
    obtain ⟨family, _, equal⟩ := closed (fun index _ => chain index) (fun _ => increasing)
      (fun index => (SFinite.object X).constant (chain index))
    exact equal (Probability.Real.Construction.Dedekind.zero : Carrier) ▸
      (family (Probability.Real.Construction.Dedekind.zero : Carrier)).property⟩

/-- Represented laws ordered setwise, with setwise limits. -/
noncomputable def representedOrder (X : Space.{0, v} realSource)
    (closed : RepresentedOmegaClosed X) : CPO (Law X) where
  le := fun left right => ∀ region, X.toMeasurable.Measurable region →
    ENNReal.le (left.val region) (right.val region)
  refl := fun _ _ _ => ENNReal.le_refl _
  trans := fun first second region measurable =>
    ENNReal.le_trans (first region @measurable) (second region @measurable)
  antisymm := fun first second => SFinite.Law.ext (Measure.ext fun region measurable =>
    ENNReal.le_antisymm (first region @measurable) (second region @measurable))
  sup := fun chain increasing => representedSup closed chain
    (fun index => increasing index (index + 1) (Nat.le_succ index))
  below_sup := fun chain increasing index region measurable => by
    show ENNReal.le ((chain index).val region)
      (Measure.iSupIncreasing (fun index => (chain index).val)
        (fun index => increasing index (index + 1) (Nat.le_succ index)) region)
    rw [Measure.iSupIncreasing_apply_measurable _ _ @measurable]
    exact ENNReal.le_iSup (fun index => (chain index).val region) index
  sup_least := fun chain increasing bound below region measurable => by
    show ENNReal.le
      (Measure.iSupIncreasing (fun index => (chain index).val)
        (fun index => increasing index (index + 1) (Nat.le_succ index)) region)
      (bound.val region)
    rw [Measure.iSupIncreasing_apply_measurable _ _ @measurable]
    exact ENNReal.iSup_le (fun index => below index region @measurable)

/-- The represented law predomain on the s-finite law object. -/
@[expose] noncomputable def representedLaws (X : Space.{0, v} realSource)
    (closed : RepresentedOmegaClosed X) : Predomain realSource where
  space := SFinite.object X
  order := representedOrder X closed
  random_sup := fun chain increasing accepted => by
    obtain ⟨family, familyAccepted, equal⟩ := closed chain
      (fun seed index => increasing seed index (index + 1) (Nat.le_succ index)) accepted
    have same : family = fun seed =>
        (representedOrder X closed).sup (fun index => chain index seed) (increasing seed) :=
      funext fun seed => Subtype.ext (equal seed)
    exact same ▸ familyAccepted

/-! ### Every generated family is represented -/

/-- Under the premise, every generated family of `T (discrete X)` is the
image under `ofLaw` of an accepted family of laws. -/
theorem represented_random (closed : RepresentedOmegaClosed X)
    {family : Carrier → (powerdomain (discrete X)).space.Carrier}
    (accepted : (powerdomain (discrete X)).space.Random family) :
    ∃ laws : Carrier → Law X, (SFinite.object X).Random laws ∧
      ∀ seed, family seed = ofLaw (discrete X) (laws seed) := by
  refine randomInduction (D := discrete X) (fun family => ∃ laws : Carrier → Law X,
      (SFinite.object X).Random laws ∧ ∀ seed, family seed = ofLaw (discrete X) (laws seed))
    ?_ ?_ ?_ ?_ family accepted
  · intro random randomAccepted
    exact generate_lawful randomAccepted
  · rintro reparam family measurable _ ⟨laws, lawsAccepted, equal⟩
    exact ⟨fun seed => laws (reparam seed), (SFinite.object X).reparam measurable lawsAccepted,
      fun seed => equal (reparam seed)⟩
  · intro partition branches partitioned _ represented
    let laws := fun index => Classical.choose (represented index)
    have spec := fun index => Classical.choose_spec (represented index)
    exact ⟨fun seed => laws (partition seed) seed,
      (SFinite.object X).piecewise partitioned (fun index => (spec index).1),
      fun seed => (spec (partition seed)).2 seed⟩
  · intro chain increasing _ represented
    let laws := fun index => Classical.choose (represented index)
    have spec := fun index => Classical.choose_spec (represented index)
    have setwise : ∀ seed index region, X.toMeasurable.Measurable region →
        ENNReal.le ((laws index seed).val region) ((laws (index + 1) seed).val region) := by
      intro seed index region measurable
      have below : (powerdomain (discrete X)).order.le (chain index seed) (chain (index + 1) seed) :=
        increasing seed index (index + 1) (Nat.le_succ index)
      rw [(spec index).2 seed, (spec (index + 1)).2 seed] at below
      exact (ofLaw_le_iff _ _).mp below region @measurable
    obtain ⟨limit, limitAccepted, limitEqual⟩ := closed laws setwise (fun index => (spec index).1)
    refine ⟨limit, limitAccepted, fun seed => ext (fun (test : Hom (discrete X) weight) => ?_)⟩
    refine (functional_sup _ _ test).trans (Eq.trans ?_
      (functional_ofLaw (D := discrete X) (limit seed) test).symm)
    rw [limitEqual seed]
    refine Eq.trans ?_ (lintegral_iSupIncreasing_measure _ _ _).symm
    exact congrArg ENNReal.iSup (funext fun index => by
      rw [(spec index).2 seed]
      exact functional_ofLaw (D := discrete X) _ test)

/-- Under the premise, every point of `T (discrete X)` is a represented law. -/
theorem represented_point (closed : RepresentedOmegaClosed X)
    (point : (powerdomain (discrete X)).space.Carrier) :
    ∃ law : Law X, point = ofLaw (discrete X) law := by
  obtain ⟨laws, _, equal⟩ :=
    represented_random closed ((powerdomain (discrete X)).space.constant point)
  exact ⟨laws (Probability.Real.Construction.Dedekind.zero : Carrier),
    equal (Probability.Real.Construction.Dedekind.zero : Carrier)⟩

/-! ### The isomorphism -/

/-- `ofLaw (discrete X)` on the represented law predomain. -/
noncomputable def ofRepresented (X : Space.{0, v} realSource) (closed : RepresentedOmegaClosed X) :
    Hom (representedLaws X closed) (powerdomain (discrete X)) :=
  ⟨ofLaw (discrete X),
    { monotone := fun {left right} below => ofLaw_monotone (D := discrete X) left right below
      preserves := fun chain increasing => ext (fun (test : Hom (discrete X) weight) =>
        (functional_ofLaw (D := discrete X) _ test).trans
          ((lintegral_iSupIncreasing_measure test.val (fun index => (chain index).val)
            (fun index => increasing index (index + 1) (Nat.le_succ index))).trans
            (congrArg ENNReal.iSup (funext fun index =>
              (functional_ofLaw (D := discrete X) (chain index) test).symm)))) }⟩

private theorem ofRepresented_toFun (closed : RepresentedOmegaClosed X) (law : Law X) :
    (ofRepresented X closed).val.toFun law = ofLaw (discrete X) law :=
  rfl

theorem ofRepresented_apply (closed : RepresentedOmegaClosed X) (law : Law X) :
    ofRepresented X closed law = ofLaw (discrete X) law :=
  ofRepresented_toFun closed law

private theorem functional_ofLaw_content (law : Law X) (region : Set X.Carrier)
    (measurable : X.toMeasurable.Measurable region) :
    functional (ofLaw (discrete X) law)
      (weightIndicator (discrete X) region (CPO.discrete_scottOpen region) @measurable) =
      law.val.content region measurable :=
  (functional_ofLaw_weightIndicator (D := discrete X) law region
    (CPO.discrete_scottOpen region) @measurable).trans (law.val.apply_measurable @measurable)

/-- A point's mass on each measurable set, read at the set's indicator. -/
private noncomputable def readMeasure (closed : RepresentedOmegaClosed X)
    (point : (powerdomain (discrete X)).space.Carrier) : Measure X.toMeasurable where
  content := fun region measurable => functional point
    (weightIndicator (discrete X) region (CPO.discrete_scottOpen region) @measurable)
  empty := by
    obtain ⟨law, rfl⟩ := represented_point closed point
    rw [functional_ofLaw_content]
    exact law.val.empty
  content_iUnion_disjoint := by
    intro sets measurable disjoint
    obtain ⟨law, rfl⟩ := represented_point closed point
    rw [functional_ofLaw_content, law.val.content_iUnion_disjoint sets measurable disjoint]
    exact congrArg ENNReal.tsum (funext fun index =>
      (functional_ofLaw_content law (sets index) (measurable index)).symm)

private theorem readMeasure_ofLaw (closed : RepresentedOmegaClosed X) (law : Law X) :
    readMeasure closed (ofLaw (discrete X) law) = law.val :=
  Measure.content_ext (fun region measurable => functional_ofLaw_content law region @measurable)

private noncomputable def readValue (closed : RepresentedOmegaClosed X)
    (point : (powerdomain (discrete X)).space.Carrier) : Law X :=
  ⟨readMeasure closed point, by
    obtain ⟨law, rfl⟩ := represented_point closed point
    rw [readMeasure_ofLaw]
    exact law.property⟩

private theorem readValue_ofLaw (closed : RepresentedOmegaClosed X) (law : Law X) :
    readValue closed (ofLaw (discrete X) law) = law :=
  SFinite.Law.ext (readMeasure_ofLaw closed law)

private theorem readValue_apply (closed : RepresentedOmegaClosed X)
    (point : (powerdomain (discrete X)).space.Carrier) (region : Set X.Carrier)
    (measurable : X.toMeasurable.Measurable region) :
    (readValue closed point).val region = functional point
      (weightIndicator (discrete X) region (CPO.discrete_scottOpen region) @measurable) :=
  (readMeasure closed point).apply_measurable measurable

private theorem readValue_monotone (closed : RepresentedOmegaClosed X)
    {left right : (powerdomain (discrete X)).space.Carrier}
    (below : (powerdomain (discrete X)).order.le left right) (region : Set X.Carrier)
    (measurable : X.toMeasurable.Measurable region) :
    ENNReal.le ((readValue closed left).val region) ((readValue closed right).val region) := by
  rw [readValue_apply closed left region @measurable,
    readValue_apply closed right region @measurable]
  exact (le_iff _ _).mp below (weightIndicator (discrete X) region (CPO.discrete_scottOpen region) @measurable)

/-- The inverse of `ofRepresented`: a point's law reads its mass on each
measurable set at the set's indicator. -/
noncomputable def readLaw (X : Space.{0, v} realSource) (closed : RepresentedOmegaClosed X) :
    Hom (powerdomain (discrete X)) (representedLaws X closed) :=
  ⟨{ toFun := readValue closed
     map_random := fun {family} accepted => by
       obtain ⟨laws, lawsAccepted, equal⟩ := represented_random closed accepted
       have same : (fun seed => readValue closed (family seed)) = laws :=
         funext fun seed => by
           rw [equal seed]
           exact readValue_ofLaw closed (laws seed)
       show (SFinite.object X).Random (fun seed => readValue closed (family seed))
       rw [same]
       exact lawsAccepted },
    { monotone := fun {_ _} below region measurable =>
        readValue_monotone closed below region @measurable
      preserves := fun chain increasing => SFinite.Law.ext (Measure.ext fun region measurable =>
        (readValue_apply closed _ region @measurable).trans ((functional_sup chain increasing _).trans
          ((congrArg ENNReal.iSup (funext fun index =>
            (readValue_apply closed (chain index) region @measurable).symm)).trans
              (Measure.iSupIncreasing_apply_measurable (fun index => (readValue closed (chain index)).val)
                (fun index => readValue_monotone closed (increasing index (index + 1) (Nat.le_succ index)))
                @measurable).symm))) }⟩

private theorem readLaw_toFun (closed : RepresentedOmegaClosed X)
    (point : (powerdomain (discrete X)).space.Carrier) :
    (readLaw X closed).val.toFun point = readValue closed point :=
  rfl

/-- A represented law reads each measurable set through the general weight indicator. -/
theorem readLaw_apply (closed : RepresentedOmegaClosed X)
    (point : (powerdomain (discrete X)).space.Carrier) (region : Set X.Carrier)
    (measurable : X.toMeasurable.Measurable region) :
    (readLaw X closed point).val region = functional point
      (weightIndicator (discrete X) region (CPO.discrete_scottOpen region) @measurable) := by
  rw [readLaw_toFun]
  exact readValue_apply closed point region @measurable

/-- Pro's isomorphism: under the closure premise, `ofRepresented` and
`readLaw` are inverse continuous maps between the represented laws and
`T (discrete X)`. -/
theorem compare_iso_of_represented_closed (X : Space.{0, v} realSource)
    (closed : RepresentedOmegaClosed X) :
    Hom.comp (readLaw X closed) (ofRepresented X closed) = Hom.identity _ ∧
      Hom.comp (ofRepresented X closed) (readLaw X closed) = Hom.identity _ :=
  ⟨Hom.ext (fun law => by
      show (readLaw X closed).val.toFun ((ofRepresented X closed).val.toFun law) = law
      exact ((congrArg (readLaw X closed).val.toFun (ofRepresented_toFun closed law)).trans
        (readLaw_toFun closed _)).trans (readValue_ofLaw closed law)),
    Hom.ext (fun point => by
      obtain ⟨law, rfl⟩ := represented_point closed point
      show (ofRepresented X closed).val.toFun ((readLaw X closed).val.toFun (ofLaw (discrete X) law)) =
        ofLaw (discrete X) law
      rw [readLaw_toFun, readValue_ofLaw, ofRepresented_toFun])⟩

/-! ### Standard-Borel carriers -/

/-- At a standard-Borel carrier the closure premise holds: families of laws
are s-finite kernels (Corollary 2), and their increasing limits are s-finite
kernels. -/
theorem representedOmegaClosed_of_standardBorel {α : Type v} {target : Probability.Measure.Space α}
    (presentation : StandardBorel target) :
    RepresentedOmegaClosed (QuasiBorel.Space.ofMeasurable borel target) := by
  intro chain increasing accepted
  have carried := fun index =>
    (SFinite.Standard.random_iff_kernel presentation (chain index)).mp (accepted index)
  let kernels := fun index => Classical.choose (carried index)
  have spec := fun index => Classical.choose_spec (carried index)
  have monotone : ∀ index, Kernel.le (kernels index) (kernels (index + 1)) := by
    intro index seed set measurable
    rw [(spec index).2 seed, (spec (index + 1)).2 seed]
    exact increasing seed index set measurable
  have standard : StandardBorel (QuasiBorel.Space.ofMeasurable borel target).toMeasurable :=
    (QuasiBorel.Space.toMeasurable_of_standardBorel_real presentation).symm ▸ presentation
  obtain ⟨family, familyAccepted, equal⟩ := SFinite.Standard.random_of_kernel presentation
    (Kernel.iSupIncreasing kernels monotone)
    (Kernel.IsSFinite.iSupIncreasing standard kernels monotone
      (fun index => Classical.choice (spec index).1))
  refine ⟨family, familyAccepted, fun seed => (equal seed).trans
    (Measure.ext fun region measurable => ?_)⟩
  rw [Kernel.iSupIncreasing_apply_measurable _ _ _ @measurable,
    Measure.iSupIncreasing_apply_measurable _ _ @measurable]
  exact congrArg ENNReal.iSup (funext fun index => by rw [(spec index).2 seed])

end

end Probability.QuasiBorel.Domain.Powerdomain
