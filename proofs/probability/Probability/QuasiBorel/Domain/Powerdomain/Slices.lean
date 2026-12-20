module

public import Probability.QuasiBorel.Domain.Powerdomain.Probability
public import Probability.QuasiBorel.Domain.Sum
public import Probability.Real.Extended.Approximation
public import Probability.Real.Series.Core

/-!
# Countable tag slices of `T`

The slice of a law on the coproduct `∐ A` at a tag `i` is its restriction to
that tag, `T (∐ A) → T (A i)`: the Kleisli extension of the kernel that is `η`
on the tag and zero elsewhere (`slice`, read by `functional_slice`). It is
defined at every index type. Gathering sums the injected components along a
coding `ι → Nat` (`gather`, read by `functional_gather`), and along an
injective coding the two are inverse (`slices_gather`, `gather_slices`): this
is Pro's types report §4.3, (Slices), `T (∐ A) ≅ ∏ T (A i)`.

At probability grade the product is restricted by `Σ mass = 1`
(`massSumOne`, the preimage of mass one under `gather`), and the isomorphism
restricts (`probabilitySlices`, `probabilityGather`).

Packages do not commute with effects: the single-tag map
`∐ T (A i) → T (∐ A)` (`singleTag`) is not injective, since zero laws at
different tags meet (`singleTag_not_injective`), and it misses the fair
mixture of two tags, a law of mass one (`package_effect_not_single_tag`,
Pro's types report §4.3 and §6.4).

Not claimed: slices over uncountably many tags gathered back, a
marginalization law for `T (∏ A) → ∏ T A`, or branch normalization.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Powerdomain

public section

open Probability.Domain
open Probability.Real (ENNReal)
open Probability.QuasiBorel.SFinite (realSource)
open Probability.QuasiBorel.Domain.Predomain hiding kleisli strength
open Probability.Countable (decodeOf)

universe v w

variable {ι : Type w} (A : ι → Predomain.{0, v} realSource)

/-! ### Restriction to a tag -/

open Classical in
/-- `η` on the tag `index`, zero on every other tag. -/
private noncomputable def sliceKernel (index other : ι) :
    Hom (A other) (powerdomain (A index)) :=
  if same : other = index then by subst same; exact pure (A other)
  else Hom.constant (A other) (powerdomain (A index)) (zero (A index))

/-- Restriction to the clopen tag `index`, `T (∐ A) → T (A index)`. -/
noncomputable def slice (index : ι) :
    Hom (powerdomain (sigma A)) (powerdomain (A index)) :=
  kleisli (sigmaCopair (sliceKernel A index))

open Classical in
/-- A test on one tag, extended by zero to the coproduct. -/
noncomputable def tagTest (index : ι) (test : Hom (A index) weight) :
    Hom (sigma A) weight :=
  sigmaCopair (fun other =>
    if same : other = index then by subst same; exact test
    else Hom.constant (A other) weight ENNReal.zero)

private theorem sliceKernel_self (index : ι) : sliceKernel A index index = pure (A index) := by
  unfold sliceKernel
  exact dite_eq_left rfl

private theorem sliceKernel_other (index other : ι) (different : other ≠ index) :
    sliceKernel A index other =
      Hom.constant (A other) (powerdomain (A index)) (zero (A index)) := by
  unfold sliceKernel
  exact dite_eq_right different

/-- A tag test on its own tag is the test. -/
theorem tagTest_sigmaMk_self (index : ι) (test : Hom (A index) weight) :
    Hom.comp (tagTest A index test) (sigmaMk A index) = test :=
  (sigmaCopair_sigmaMk _ index).trans (dite_eq_left rfl)

/-- A tag test on any other tag is zero. -/
theorem tagTest_sigmaMk_other (index other : ι) (test : Hom (A index) weight)
    (different : other ≠ index) :
    Hom.comp (tagTest A index test) (sigmaMk A other) =
      Hom.constant (A other) weight ENNReal.zero :=
  (sigmaCopair_sigmaMk _ other).trans (dite_eq_right different)

/-- The slice kernel read through a test is the test on its tag. -/
private theorem throughTest_sliceKernel (index : ι) (test : Hom (A index) weight) :
    throughTest (sigmaCopair (sliceKernel A index)) test = tagTest A index test := by
  refine sigma_hom_ext (fun other => ?_)
  refine (Hom.ext (fun _ => rfl) :
    Hom.comp (throughTest (sigmaCopair (sliceKernel A index)) test) (sigmaMk A other) =
      throughTest (sliceKernel A index other) test).trans ?_
  by_cases same : other = index
  · subst same
    rw [sliceKernel_self, tagTest_sigmaMk_self]
    exact Hom.ext (fun _ => rfl)
  · rw [sliceKernel_other A index other same, tagTest_sigmaMk_other A index other test same]
    exact Hom.ext (fun _ => functional_zero test)

/-- A test restricted to one tag and extended by zero. -/
private theorem tagTest_restrict [DecidableEq ι] (index : ι) (test : Hom (sigma A) weight)
    (point : (sigma A).space.Carrier) :
    tagTest A index (Hom.comp test (sigmaMk A index)) point =
      if index = point.1 then test point else ENNReal.zero := by
  obtain ⟨tag, inner⟩ := point
  by_cases same : index = tag
  · refine (congrArg (fun current : Hom (A tag) weight => current inner)
      (?_ : Hom.comp (tagTest A index (Hom.comp test (sigmaMk A index))) (sigmaMk A tag) =
        Hom.comp test (sigmaMk A tag))).trans (ite_eq_left same).symm
    subst same
    exact tagTest_sigmaMk_self A _ _
  · exact (congrArg (fun current : Hom (A tag) weight => current inner)
      (tagTest_sigmaMk_other A index tag _ (fun equal => same equal.symm))).trans
        (ite_eq_right same).symm

/-- A slice integrates a test as the law integrates the test on its tag. -/
theorem functional_slice (index : ι) (point : (powerdomain (sigma A)).space.Carrier)
    (test : Hom (A index) weight) :
    functional (slice A index point) test = functional point (tagTest A index test) :=
  (functional_kleisli _ point test).trans
    (congrArg (functional point) (throughTest_sliceKernel A index test))

/-- Slicing a law injected at its own tag returns it. -/
theorem slice_map_sigmaMk (index : ι) (point : (powerdomain (A index)).space.Carrier) :
    slice A index (map (sigmaMk A index) point) = point := by
  have equal : Hom.comp (slice A index) (map (sigmaMk A index)) = Hom.identity _ := by
    unfold slice
    rw [kleisli_comp_map, sigmaCopair_sigmaMk, sliceKernel_self, kleisli_pure]
  exact congrArg
    (fun morphism : Hom (powerdomain (A index)) (powerdomain (A index)) => morphism point) equal

/-- Slicing a law injected at another tag gives zero. -/
theorem slice_map_sigmaMk_other (index other : ι) (point : (powerdomain (A index)).space.Carrier)
    (different : other ≠ index) :
    slice A other (map (sigmaMk A index) point) = zero (A other) := by
  have equal : Hom.comp (slice A other) (map (sigmaMk A index)) =
      kleisli (Hom.constant (A index) (powerdomain (A other)) (zero (A other))) := by
    unfold slice
    rw [kleisli_comp_map, sigmaCopair_sigmaMk,
      sliceKernel_other A other index (fun same => different same.symm)]
  exact (congrArg
    (fun morphism : Hom (powerdomain (A index)) (powerdomain (A other)) => morphism point)
      equal).trans (bind_zero point)

/-- Every slice: `T (∐ A) → ∏ T (A i)`. -/
noncomputable def slices :
    Hom (powerdomain (sigma A)) (pi (fun index => powerdomain (A index))) :=
  tuple (slice A)

/-- Each coordinate of `slices` is the slice at that tag. -/
theorem slices_apply (point : (powerdomain (sigma A)).space.Carrier) (index : ι) :
    slices A point index = slice A index point :=
  id rfl

/-! ### Gathering the slices -/

/-- The sum of injected components, along a coding of the tags. -/
noncomputable def gather (code : ι → Nat) :
    Hom (pi (fun index => powerdomain (A index))) (powerdomain (sigma A)) :=
  Hom.comp (sum (sigma A)) (tuple (fun position =>
    (decodeOf code position).elim
      (Hom.constant _ (powerdomain (sigma A)) (zero (sigma A)))
      (fun index => Hom.comp (map (sigmaMk A index))
        (project (fun index => powerdomain (A index)) index))))

/-- Gathering integrates a test as the coded sum of the components' integrals
of the test on each tag. -/
theorem functional_gather (code : ι → Nat)
    (components : (pi (fun index => powerdomain (A index))).space.Carrier)
    (test : Hom (sigma A) weight) :
    functional (gather A code components) test =
      ENNReal.codedSum code (fun index =>
        functional (components index) (Hom.comp test (sigmaMk A index))) := by
  have term : ∀ decoded : Option ι,
      functional ((decoded.elim (Hom.constant _ (powerdomain (sigma A)) (zero (sigma A)))
        (fun index => Hom.comp (map (sigmaMk A index))
          (project (fun index => powerdomain (A index)) index)) :
            Hom (pi (fun index => powerdomain (A index))) (powerdomain (sigma A))) components)
        test =
      decoded.elim ENNReal.zero (fun index =>
        functional (components index) (Hom.comp test (sigmaMk A index)))
    | none => functional_zero test
    | some index => functional_map (sigmaMk A index) (components index) test
  exact (functional_sum (fun position =>
    ((decodeOf code position).elim (Hom.constant _ (powerdomain (sigma A)) (zero (sigma A)))
      (fun index => Hom.comp (map (sigmaMk A index))
        (project (fun index => powerdomain (A index)) index)) :
          Hom (pi (fun index => powerdomain (A index))) (powerdomain (sigma A))) components)
    test).trans ((congrArg ENNReal.tsum
      (funext (fun position => term (decodeOf code position)))).trans
        (ENNReal.codedSum_eq code _).symm)

open Classical in
/-- Pro's types report §4.3, (Slices): along an injective coding, gathering
the slices of a family of components returns the family. -/
theorem slices_gather (code : ι → Nat) (injective : Function.Injective code) :
    Hom.comp (slices A) (gather A code) = Hom.identity _ := by
  refine Hom.ext (fun components => funext (fun index => ext (fun test => ?_)))
  refine (functional_slice A index (gather A code components) test).trans ?_
  refine (functional_gather A code components (tagTest A index test)).trans ?_
  refine (congrArg (ENNReal.codedSum code) (funext (fun other =>
    (?_ : functional (components other) (Hom.comp (tagTest A index test) (sigmaMk A other)) =
      if other = index then functional (components index) test else ENNReal.zero)))).trans
    (ENNReal.codedSum_single injective index (functional (components index) test))
  by_cases same : other = index
  · refine Eq.trans ?_ (ite_eq_left same).symm
    subst same
    exact congrArg (functional (components _)) (tagTest_sigmaMk_self A _ test)
  · refine Eq.trans ?_ (ite_eq_right same).symm
    rw [tagTest_sigmaMk_other A index other test same, functional_constant, ENNReal.zero_mul]

open Classical in
/-- Pro's types report §4.3, (Slices): along an injective coding, gathering
the slices of a law returns the law, by countable linearity in the test. -/
theorem gather_slices (code : ι → Nat) (injective : Function.Injective code) :
    Hom.comp (gather A code) (slices A) = Hom.identity _ := by
  refine Hom.ext (fun point => ext (fun (test : Hom (sigma A) weight) => ?_))
  have reads : ∀ decoded : Option ι,
      decoded.elim ENNReal.zero
        (fun index => functional (slice A index point) (Hom.comp test (sigmaMk A index))) =
      functional point (decoded.elim (Hom.constant (sigma A) weight ENNReal.zero)
        (fun index => tagTest A index (Hom.comp test (sigmaMk A index))))
    | none => ((functional_constant point ENNReal.zero).trans (ENNReal.zero_mul _)).symm
    | some index => functional_slice A index point _
  have pointwise : ∀ (value : (sigma A).space.Carrier) (decoded : Option ι),
      (decoded.elim (Hom.constant (sigma A) weight ENNReal.zero)
        (fun index => tagTest A index (Hom.comp test (sigmaMk A index))) :
          Hom (sigma A) weight) value =
      decoded.elim ENNReal.zero
        (fun index => if index = value.1 then test value else ENNReal.zero)
    | _, none => rfl
    | value, some index => tagTest_restrict A index test value
  have summed : sumTest (fun position =>
      (decodeOf code position).elim (Hom.constant (sigma A) weight ENNReal.zero)
        (fun index => tagTest A index (Hom.comp test (sigmaMk A index)))) = test :=
    Hom.ext (fun value =>
      (congrArg ENNReal.tsum
        (funext (fun position => pointwise value (decodeOf code position)))).trans
        ((ENNReal.codedSum_eq code _).symm.trans
          (ENNReal.codedSum_single injective value.1 (test value))))
  refine (functional_gather A code (slices A point) test).trans ?_
  refine (ENNReal.codedSum_eq code _).trans ?_
  refine (congrArg ENNReal.tsum (funext (fun position => reads (decodeOf code position)))).trans ?_
  exact (functional_sumTest point _).symm.trans (congrArg (functional point) summed)

/-! ### Probability grade -/

/-- Gathering adds the components' masses. -/
theorem mass_gather (code : ι → Nat)
    (components : (pi (fun index => powerdomain (A index))).space.Carrier) :
    mass (sigma A) (gather A code components) =
      ENNReal.codedSum code (fun index => mass (A index) (components index)) :=
  (functional_gather A code components (Hom.constant (sigma A) weight ENNReal.one)).trans
    (congrArg (ENNReal.codedSum code) (funext (fun index =>
      congrArg (functional (components index)) (Hom.ext (fun _ => rfl) :
        Hom.comp (Hom.constant (sigma A) weight ENNReal.one) (sigmaMk A index) =
          Hom.constant (A index) weight ENNReal.one))))

/-- Along an injective coding, a law's mass is the coded sum of its slices'
masses. -/
theorem mass_eq_codedSum_slice (code : ι → Nat) (injective : Function.Injective code)
    (point : (powerdomain (sigma A)).space.Carrier) :
    mass (sigma A) point =
      ENNReal.codedSum code (fun index => mass (A index) (slice A index point)) :=
  (congrArg (mass (sigma A)) (congrArg
    (fun morphism : Hom (powerdomain (sigma A)) (powerdomain (sigma A)) => morphism point)
      (gather_slices A code injective))).symm.trans (mass_gather A code (slices A point))

/-- Components whose masses sum to one: the preimage of mass one under `gather`. -/
noncomputable def massSumOne (code : ι → Nat) :
    Refinement (pi (fun index => powerdomain (A index))) :=
  Refinement.preimage (gather A code) (massOne (sigma A))

theorem massSumOne_holds (code : ι → Nat)
    (components : (pi (fun index => powerdomain (A index))).space.Carrier) :
    (massSumOne A code).holds components ↔
      ENNReal.codedSum code (fun index => mass (A index) (components index)) = ENNReal.one :=
  (massOne_holds (sigma A) (gather A code components)).trans
    (Iff.of_eq (congrArg (fun value => value = ENNReal.one) (mass_gather A code components)))

/-- The slices of a law of mass one, as components whose masses sum to one. -/
noncomputable def probabilitySlices (code : ι → Nat)
    (injective : Function.Injective code) :
    Hom (Predomain.probability (sigma A)) (Refine _ (massSumOne A code)) :=
  refine (Hom.comp (slices A) (forget (powerdomain (sigma A)) (massOne (sigma A))))
    (fun law => (massSumOne_holds A code _).mpr
      ((mass_eq_codedSum_slice A code injective law.val).symm.trans
        ((massOne_holds (sigma A) law.val).mp law.property)))

/-- Components whose masses sum to one, gathered to a law of mass one. -/
noncomputable def probabilityGather (code : ι → Nat) :
    Hom (Refine _ (massSumOne A code)) (Predomain.probability (sigma A)) :=
  refine (Hom.comp (gather A code) (forget _ (massSumOne A code)))
    (fun components => components.property)

theorem probabilitySlices_val (code : ι → Nat) (injective : Function.Injective code)
    (law : (Predomain.probability (sigma A)).space.Carrier) :
    (probabilitySlices A code injective law).val = slices A law.val :=
  id rfl

theorem probabilityGather_val (code : ι → Nat)
    (components : (Refine _ (massSumOne A code)).space.Carrier) :
    (probabilityGather A code components).val = gather A code components.val :=
  id rfl

/-- At probability grade, gathering the slices returns the law. -/
theorem probabilityGather_probabilitySlices (code : ι → Nat)
    (injective : Function.Injective code) :
    Hom.comp (probabilityGather A code) (probabilitySlices A code injective) =
      Hom.identity _ :=
  Hom.ext (fun law => Subtype.ext (congrArg
    (fun morphism : Hom (powerdomain (sigma A)) (powerdomain (sigma A)) => morphism law.val)
      (gather_slices A code injective)))

/-- At probability grade, slicing the gathered components returns them. -/
theorem probabilitySlices_probabilityGather (code : ι → Nat)
    (injective : Function.Injective code) :
    Hom.comp (probabilitySlices A code injective) (probabilityGather A code) =
      Hom.identity _ :=
  Hom.ext (fun components => Subtype.ext (congrArg
    (fun morphism : Hom (pi (fun index => powerdomain (A index)))
      (pi (fun index => powerdomain (A index))) => morphism components.val)
      (slices_gather A code injective)))

/-! ### Packages do not commute with effects -/

/-- A law on one tag, injected: `∐ T (A i) → T (∐ A)`. -/
noncomputable def singleTag :
    Hom (sigma (fun index => powerdomain (A index))) (powerdomain (sigma A)) :=
  sigmaCopair (fun index => map (sigmaMk A index))

/-- The single-tag map at a tag pushes the law forward along that tag. -/
theorem singleTag_mk (index : ι) (law : (powerdomain (A index)).space.Carrier) :
    singleTag A ⟨index, law⟩ = map (sigmaMk A index) law :=
  congrArg (fun morphism : Hom (powerdomain (A index)) (powerdomain (sigma A)) => morphism law)
    (sigmaCopair_sigmaMk (fun index => map (sigmaMk A index)) index)

/-- The single-tag map is not injective: the zero laws at two tags meet. -/
theorem singleTag_not_injective :
    ¬ Function.Injective (fun tagged :
      (sigma (fun _ : Bool => powerdomain (terminal realSource))).space.Carrier =>
        singleTag (fun _ : Bool => terminal realSource) tagged) := fun injective => by
  have images :
      singleTag (fun _ : Bool => terminal realSource) ⟨true, zero (terminal realSource)⟩ =
      singleTag (fun _ : Bool => terminal realSource) ⟨false, zero (terminal realSource)⟩ :=
    (zero_bind (Hom.comp (pure _) (sigmaMk (fun _ : Bool => terminal realSource) true))).trans
      (zero_bind (Hom.comp (pure _) (sigmaMk (fun _ : Bool => terminal realSource) false))).symm
  exact Bool.noConfusion (congrArg Sigma.fst (@injective ⟨true, zero (terminal realSource)⟩
    ⟨false, zero (terminal realSource)⟩ images))

/-- The fair mixture of the two tags of `∐_{Bool} 1`. -/
private noncomputable def fairMixture :
    (powerdomain (sigma (fun _ : Bool => terminal realSource))).space.Carrier :=
  add (sigma (fun _ : Bool => terminal realSource))
    (scale (sigma (fun _ : Bool => terminal realSource))
        (ENNReal.half ENNReal.one,
          pure (sigma (fun _ : Bool => terminal realSource)) ⟨true, ()⟩),
      scale (sigma (fun _ : Bool => terminal realSource))
        (ENNReal.half ENNReal.one,
          pure (sigma (fun _ : Bool => terminal realSource)) ⟨false, ()⟩))

private theorem mass_fairMixture :
    mass (sigma (fun _ : Bool => terminal realSource)) fairMixture = ENNReal.one :=
  (mass_apply fairMixture).trans ((functional_add _ _ _).trans
    ((congr (congrArg ENNReal.add (ENNReal.mul_one _)) (ENNReal.mul_one _)).trans
      (ENNReal.half_add_half ENNReal.one)))

/-- Each slice of the fair mixture has mass one half. -/
private theorem mass_slice_fairMixture (tag : Bool) :
    mass (terminal realSource) (slice (fun _ : Bool => terminal realSource) tag fairMixture) =
      ENNReal.half ENNReal.one := by
  have read :
      mass (terminal realSource) (slice (fun _ : Bool => terminal realSource) tag fairMixture) =
        ENNReal.add
          (ENNReal.mul (ENNReal.half ENNReal.one)
            (tagTest (fun _ : Bool => terminal realSource) tag
              (Hom.comp (Hom.constant (sigma (fun _ : Bool => terminal realSource)) weight
                ENNReal.one) (sigmaMk (fun _ : Bool => terminal realSource) tag)) ⟨true, ()⟩))
          (ENNReal.mul (ENNReal.half ENNReal.one)
            (tagTest (fun _ : Bool => terminal realSource) tag
              (Hom.comp (Hom.constant (sigma (fun _ : Bool => terminal realSource)) weight
                ENNReal.one) (sigmaMk (fun _ : Bool => terminal realSource) tag))
              ⟨false, ()⟩)) :=
    (mass_apply _).trans
      ((congrArg (functional (slice (fun _ : Bool => terminal realSource) tag fairMixture))
        (Hom.ext (fun _ => rfl) : Hom.constant (terminal realSource) weight ENNReal.one =
          Hom.comp (Hom.constant (sigma (fun _ : Bool => terminal realSource)) weight ENNReal.one)
            (sigmaMk (fun _ : Bool => terminal realSource) tag))).trans
        ((functional_slice _ tag fairMixture _).trans (functional_add _ _ _)))
  have value : ∀ other : Bool,
      tagTest (fun _ : Bool => terminal realSource) tag
        (Hom.comp (Hom.constant (sigma (fun _ : Bool => terminal realSource)) weight ENNReal.one)
          (sigmaMk (fun _ : Bool => terminal realSource) tag)) ⟨other, ()⟩ =
        if tag = other then ENNReal.one else ENNReal.zero := fun other =>
    tagTest_restrict (fun _ : Bool => terminal realSource) tag
      (Hom.constant (sigma (fun _ : Bool => terminal realSource)) weight ENNReal.one)
      ⟨other, ()⟩
  refine read.trans ((congr (congrArg ENNReal.add (congrArg (ENNReal.mul _) (value true)))
    (congrArg (ENNReal.mul _) (value false))).trans ?_)
  cases tag
  · exact (congr (congrArg ENNReal.add (ENNReal.mul_zero _)) (ENNReal.mul_one _)).trans
      (ENNReal.zero_add _)
  · exact (congr (congrArg ENNReal.add (ENNReal.mul_one _)) (ENNReal.mul_zero _)).trans
      (ENNReal.add_zero _)

private theorem not_ne_self (index : Bool) : (!index) ≠ index := by
  cases index <;> decide

private theorem slice_singleTag_not (index : Bool)
    (law : (powerdomain (terminal realSource)).space.Carrier) :
    slice (fun _ : Bool => terminal realSource) (!index)
      (singleTag (fun _ : Bool => terminal realSource) ⟨index, law⟩) =
        zero (terminal realSource) :=
  (congrArg (slice (fun _ : Bool => terminal realSource) (!index))
    (singleTag_mk (fun _ : Bool => terminal realSource) index law)).trans
    (slice_map_sigmaMk_other (fun _ : Bool => terminal realSource) index (!index) law
      (not_ne_self index))

/-- Pro's types report §4.3 and §6.4: the fair mixture of two tags has mass
one and is not the image of any single-tag law. -/
theorem package_effect_not_single_tag :
    ∃ point : (powerdomain (sigma (fun _ : Bool => terminal realSource))).space.Carrier,
      mass _ point = ENNReal.one ∧
        ∀ tagged : (sigma (fun _ : Bool => powerdomain (terminal realSource))).space.Carrier,
          singleTag (fun _ : Bool => terminal realSource) tagged ≠ point := by
  refine ⟨fairMixture, mass_fairMixture, fun tagged equal => ?_⟩
  obtain ⟨index, law⟩ := tagged
  have halfZero : ENNReal.half ENNReal.one = ENNReal.zero :=
    (mass_slice_fairMixture (!index)).symm.trans
      ((congrArg (fun current =>
        mass (terminal realSource) (slice (fun _ : Bool => terminal realSource) (!index) current))
          equal).symm.trans
        ((congrArg (mass (terminal realSource)) (slice_singleTag_not index law)).trans mass_zero))
  exact ENNReal.half_ne_zero ENNReal.one_ne_zero halfZero

end

end Probability.QuasiBorel.Domain.Powerdomain
