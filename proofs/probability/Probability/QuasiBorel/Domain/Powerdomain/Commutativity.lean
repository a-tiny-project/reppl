module

public import Probability.QuasiBorel.Domain.Powerdomain.Laws
import Probability.Measure.Kernel.Product

/-!
# Commutativity of the statistical powerdomain

Independent draws commute (§2.6), with no finite-mass premise. For generated
randomizations both iterated expectations integrate one jointly lifted test
against Lebesgue measure in the two seeds, and Tonelli's theorem for s-finite
measures exchanges the order. Both sides preserve chain suprema in each
point, so density of the randomizations extends the exchange to every pair of
points. The monadic form `bind_comm` follows by reading both binds through
their functionals.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Powerdomain

public section

open Probability.Domain
open Probability.Measure hiding Space
open Probability.Measure.Real (borel Carrier volume volumeSFinite)
open Probability.Measure.StandardBorel (RealPair.encode RealPair.decode)
open Probability.Real (ENNReal)
open Probability.QuasiBorel.SFinite (realSource)
open Probability.QuasiBorel.Domain.Predomain

universe v w x

variable {D : Predomain.{0, v} realSource} {E : Predomain.{0, w} realSource}
  {F : Predomain.{0, x} realSource}

/-- A test on `D × E` extended strictly to both lifts: zero when either
coordinate fails. -/
noncomputable def liftedTest (test : Hom (product D E) weight) :
    Hom (product (lift D) (lift E)) weight :=
  uncurry (extend (pointedExponential (lift E) weight weightPointed)
    (Hom.comp (extension E weight weightPointed) (curry test)))

/-- The lifted test read along two randomizations is jointly measurable in
the two seeds. -/
theorem liftedTest_measurable (test : Hom (product D E) weight) (left : Hom line (lift D))
    (right : Hom line (lift E)) :
    ENNRealMeasurable (Probability.Measure.Space.product borel borel)
      (fun seeds : Carrier × Carrier => liftedTest test (left seeds.1, right seeds.2)) := by
  have firstMeasurable : realSource.Measurable (fun code => (RealPair.decode code).1) :=
    MeasurableMap.comp (Probability.Measure.Space.first_measurable borel borel)
      StandardBorel.RealPair.decode_measurable
  have secondMeasurable : realSource.Measurable (fun code => (RealPair.decode code).2) :=
    MeasurableMap.comp (Probability.Measure.Space.second_measurable borel borel)
      StandardBorel.RealPair.decode_measurable
  have coded : ENNRealMeasurable borel (fun code =>
      liftedTest test (left (RealPair.decode code).1, right (RealPair.decode code).2)) :=
    ENNRealMeasurable.of_measurableMap ((liftedTest test).val.map_random
      (random := fun code => (left (RealPair.decode code).1, right (RealPair.decode code).2))
      ⟨left.val.map_random firstMeasurable, right.val.map_random secondMeasurable⟩)
  have same : (fun seeds : Carrier × Carrier => liftedTest test (left seeds.1, right seeds.2)) =
      fun seeds => liftedTest test
        (left (RealPair.decode (RealPair.encode seeds)).1,
          right (RealPair.decode (RealPair.encode seeds)).2) := by
    funext seeds
    rw [StandardBorel.RealPair.decode_encode]
  rw [same]
  exact ENNRealMeasurable.comp
    (map := fun code =>
      liftedTest test (left (RealPair.decode code).1, right (RealPair.decode code).2))
    (before := RealPair.encode) coded StandardBorel.RealPair.encode_measurable

/-- Fubini for two generated randomizations. -/
theorem fubini_generate (left : Hom line (lift D)) (right : Hom line (lift E))
    (test : Hom (product D E) weight) :
    functional (generate D left) (Hom.comp (functional (generate E right)) (curry test)) =
      functional (generate E right)
        (Hom.comp (functional (generate D left)) (curry (Hom.comp test (swap E D)))) := by
  rw [functional_generate, functional_generate]
  have outer : ∀ seed, extend weightPointed
      (Hom.comp (functional (generate E right)) (curry test)) (left seed) =
      lintegral volume (fun other => liftedTest test (left seed, right other)) := by
    intro seed
    generalize left seed = point
    cases point with
    | inl _ => exact (lintegral_zero volume).symm
    | inr first =>
        refine (functional_generate right (curry test first)).trans
          (lintegral_congr volume (fun other => ?_))
        generalize right other = point
        cases point <;> rfl
  have inner : ∀ other, extend weightPointed
      (Hom.comp (functional (generate D left)) (curry (Hom.comp test (swap E D)))) (right other) =
      lintegral volume (fun seed => liftedTest test (left seed, right other)) := by
    intro other
    generalize right other = point
    cases point with
    | inl _ =>
        refine (lintegral_zero volume).symm.trans (lintegral_congr volume (fun seed => ?_))
        generalize left seed = point
        cases point <;> rfl
    | inr second =>
        refine (functional_generate left (curry (Hom.comp test (swap E D)) second)).trans
          (lintegral_congr volume (fun seed => ?_))
        generalize left seed = point
        cases point <;> rfl
  rw [lintegral_congr volume outer, lintegral_congr volume inner]
  exact lintegral_lintegral_swap volume volume volumeSFinite volumeSFinite
    (function := fun seeds => liftedTest test (left seeds.1, right seeds.2))
    (liftedTest_measurable test left right)

/-- A point integrating the functionals of a chain read through a fixed map
integrates their supremum. -/
theorem functional_comp_sup (point : (powerdomain E).space.Carrier)
    (chain : Nat → (powerdomain D).space.Carrier) (increasing : (powerdomain D).order.Chain chain)
    (tests : Hom E (exponential D weight)) :
    functional point (Hom.comp (functional ((powerdomain D).order.sup chain increasing)) tests) =
      ENNReal.iSup (fun index => functional point (Hom.comp (functional (chain index)) tests)) :=
  (congrArg (functional point)
    (Hom.ext (fun _ => rfl) :
      Hom.comp (functional ((powerdomain D).order.sup chain increasing)) tests =
        (exponential E weight).order.sup (fun index => Hom.comp (functional (chain index)) tests)
          (fun first second order other => increasing first second order (tests other)))).trans
    ((functional point).property.preserves _ _)

/-- Fubini (§2.6): integrating a test against two points in either order
gives the same weight. -/
theorem fubini (left : (powerdomain D).space.Carrier) (right : (powerdomain E).space.Carrier)
    (test : Hom (product D E) weight) :
    functional left (Hom.comp (functional right) (curry test)) =
      functional right (Hom.comp (functional left) (curry (Hom.comp test (swap E D)))) := by
  refine induction (fun left => functional left (Hom.comp (functional right) (curry test)) =
      functional right (Hom.comp (functional left) (curry (Hom.comp test (swap E D)))))
    ?_ ?_ left
  · intro random
    refine induction (fun right =>
        functional (generate D random) (Hom.comp (functional right) (curry test)) =
          functional right
            (Hom.comp (functional (generate D random)) (curry (Hom.comp test (swap E D)))))
      ?_ ?_ right
    · intro other
      exact fubini_generate random other test
    · intro chain increasing previous
      exact (functional_comp_sup (generate D random) chain increasing (curry test)).trans
        ((congrArg ENNReal.iSup (funext previous)).trans
          (functional_sup chain increasing _).symm)
  · intro chain increasing previous
    exact (functional_sup chain increasing _).trans
      ((congrArg ENNReal.iSup (funext previous)).trans
        (functional_comp_sup right chain increasing _).symm)

/-- Commutativity of independent draws, in monadic form. -/
theorem bind_comm (left : (powerdomain D).space.Carrier) (right : (powerdomain E).space.Carrier)
    (continuation : Hom (product D E) (powerdomain F)) :
    bind D F (left, Hom.comp (bind E F)
        (pair (Hom.constant D (powerdomain E) right) (curry continuation))) =
      bind E F (right, Hom.comp (bind D F)
        (pair (Hom.constant E (powerdomain D) left)
          (curry (Hom.comp continuation (swap E D))))) :=
  ext (fun test => (functional_bind left _ test).trans
    ((congrArg (functional left)
      (Hom.ext (fun first => (functional_bind right (curry continuation first) test).trans
        (congrArg (functional right) (Hom.ext (fun _ => rfl)))) :
        throughTest (Hom.comp (bind E F)
            (pair (Hom.constant D (powerdomain E) right) (curry continuation))) test =
          Hom.comp (functional right) (curry (throughTest continuation test)))).trans
      ((fubini left right (throughTest continuation test)).trans
        ((congrArg (functional right)
          (Hom.ext (fun second =>
            (functional_bind left (curry (Hom.comp continuation (swap E D)) second) test).trans
              (congrArg (functional left) (Hom.ext (fun _ => rfl)))) :
            throughTest (Hom.comp (bind D F)
                (pair (Hom.constant E (powerdomain D) left)
                  (curry (Hom.comp continuation (swap E D))))) test =
              Hom.comp (functional left)
                (curry (Hom.comp (throughTest continuation test) (swap E D))))).symm.trans
          (functional_bind right _ test).symm))))

end

end Probability.QuasiBorel.Domain.Powerdomain
