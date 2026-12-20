module

public import Probability.QuasiBorel.SFinite.Standard.Family
public import Probability.QuasiBorel.Measurable.StandardBorel

set_option autoImplicit false

/-!
# Every s-finite measure on a standard-Borel space is a law

On `Space.ofMeasurable borel target` with `target` standard Borel, every
s-finite measure is a represented law (`law_of_sfinite`), and a family of laws
is accepted exactly when one s-finite kernel `ℝ ⇝ target` carries it
(`random_iff_kernel`, `random_of_kernel`). This is Corollary 2 of Vákár and
Ong. The identity on `target` is a standard-Borel generator, so the measure or
kernel is its own source.
-/

namespace Probability.QuasiBorel.SFinite.Standard

public section

open Probability.Measure hiding Space
open Probability.Measure.Real (Carrier borel)

universe u

variable {α : Type u} {target : Probability.Measure.Space α}

/-- Through the identity generator, a measure is its own source. -/
private theorem identity_roundTrip (presentation : StandardBorel target)
    (measure : Measure (Space.ofMeasurable borel target).toMeasurable) :
    (measure.map (fun point => point)
        (Space.identity_measurable_of_standardBorel_real presentation)).map
      (identityGenerator presentation).random (identityGenerator presentation).measurable =
        measure :=
  (Measure.map_comp _ _ _ _ _).trans (Measure.map_id measure)

/-- Corollary 2, laws: every s-finite measure on a standard-Borel carrier is a
represented law. -/
theorem law_of_sfinite (presentation : StandardBorel target)
    (measure : Measure (Space.ofMeasurable borel target).toMeasurable)
    (sfinite : Measure.SFinite measure) :
    ∃ law : Law (Space.ofMeasurable borel target), law.val = measure := by
  let standard : Presentation.{u, u} (Space.ofMeasurable borel target) :=
    { toGenerator := identityGenerator presentation
      sourceMeasure := measure.map (fun point => point)
        (Space.identity_measurable_of_standardBorel_real presentation)
      sfinite := sfinite.map (fun point => point)
        (Space.identity_measurable_of_standardBorel_real presentation) }
  exact ⟨standard.toLaw, identity_roundTrip presentation measure⟩

/-- Corollary 2, families: every s-finite kernel into a standard-Borel carrier
carries an accepted family of laws. -/
theorem random_of_kernel (presentation : StandardBorel target)
    (kernel : Kernel borel (Space.ofMeasurable borel target).toMeasurable)
    (sfinite : Kernel.IsSFinite kernel) :
    ∃ laws : Carrier → Law (Space.ofMeasurable borel target),
      Random (Space.ofMeasurable borel target) laws ∧ ∀ seed, (laws seed).val = kernel seed := by
  have identity : MeasurableMap (Space.ofMeasurable borel target).toMeasurable target
      (fun point => point) := Space.identity_measurable_of_standardBorel_real presentation
  let standard : Carrier → Presentation.{u, u} (Space.ofMeasurable borel target) := fun seed =>
    { toGenerator := identityGenerator presentation
      sourceMeasure := (kernel seed).map (fun point => point) identity
      sfinite := (sfinite.measure seed).map (fun point => point) identity }
  let family : Family.{u, u} (Space.ofMeasurable borel target) (fun seed => (standard seed).toLaw) :=
    { toGenerator := identityGenerator presentation
      kernel := kernel.map (fun point => point) identity
      sfinite := sfinite.map (fun point => point) identity
      law := fun _ => rfl }
  exact ⟨fun seed => (standard seed).toLaw, ⟨family.toPartial⟩, fun seed =>
    identity_roundTrip presentation (kernel seed)⟩

/-- Corollary 2: on a standard-Borel carrier a family of laws is accepted
exactly when one s-finite kernel carries it. -/
theorem random_iff_kernel (presentation : StandardBorel target)
    (laws : Carrier → Law (Space.ofMeasurable borel target)) :
    Random (Space.ofMeasurable borel target) laws ↔
      ∃ kernel : Kernel borel (Space.ofMeasurable borel target).toMeasurable,
        Nonempty (Kernel.IsSFinite kernel) ∧ ∀ seed, kernel seed = (laws seed).val := by
  constructor
  · rintro ⟨family⟩
    exact ⟨family.toKernel, ⟨family.toKernelSFinite⟩, family.toKernel_apply⟩
  · rintro ⟨kernel, ⟨sfinite⟩, carries⟩
    rcases random_of_kernel presentation kernel sfinite with ⟨carried, accepted, equal⟩
    have same : carried = laws :=
      funext fun seed => Law.ext ((equal seed).trans (carries seed))
    exact same ▸ accepted

end

end Probability.QuasiBorel.SFinite.Standard
