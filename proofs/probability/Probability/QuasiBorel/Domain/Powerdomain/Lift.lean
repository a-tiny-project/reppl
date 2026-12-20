module

public import Probability.QuasiBorel.Domain.Powerdomain.Laws

/-!
# The strong monad morphism `lift → T`

`ofLift D : lift D → T D` is the strict extension of `pure` into the pointed
predomain `T D`: failure goes to zero and a defined point to its point mass.
It respects the units, Kleisli extension, the functor actions and the
strengths of the two monads, so it is a strong monad morphism. Read through a
test it is the test extended by zero on failure, the integrand of
`functional_generate`.

Local continuity needs no separate statement: postcomposition with any
morphism, `ofLift D` included, preserves chain suprema of maps
(`(Predomain.totalCategory realSource).comp_continuous_right (ofLift D)`, with
`OrderCategory.comp_sup` as the chain form).

There is no `lift → P`: `lift Empty` has a point and `P Empty` has none.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Powerdomain

public section

open Probability.Domain
open Probability.QuasiBorel.SFinite (realSource)
open Probability.QuasiBorel.Domain.Predomain hiding kleisli strength

universe v w

variable {D : Predomain.{0, v} realSource} {E : Predomain.{0, w} realSource}

/-- The strong monad morphism `lift D → T D`: failure goes to zero and a
defined point to its point mass. -/
noncomputable def ofLift (D : Predomain.{0, v} realSource) : Hom (lift D) (powerdomain D) :=
  extend (pointed D) (pure D)

/-! ### Values and freeness -/

theorem ofLift_up (D : Predomain.{0, v} realSource) (point : D.space.Carrier) :
    ofLift D (up D point) = pure D point :=
  extend_up (pointed D) (pure D) point

theorem ofLift_failure (D : Predomain.{0, v} realSource) :
    ofLift D (liftPointed D).bottom = zero D :=
  (extend_failure (pointed D) (pure D)).trans pointed_bottom

/-- Read through a test, `ofLift` is the test extended by zero on failure. -/
theorem functional_ofLift (D : Predomain.{0, v} realSource) (point : (lift D).space.Carrier)
    (test : Hom D weight) :
    functional (ofLift D point) test = extend weightPointed test point := by
  cases point with
  | inl failed =>
      cases failed
      refine (congrArg (fun point => functional point test) (ofLift_failure D)).trans ?_
      exact (functional_zero test).trans (extend_failure weightPointed test).symm
  | inr value =>
      exact (congrArg (fun point => functional point test) (ofLift_up D value)).trans
        ((functional_pure value test).trans (extend_up weightPointed test value).symm)

/-- `ofLift` is the only strict map out of `lift D` restricting to `pure`. -/
theorem ofLift_unique (D : Predomain.{0, v} realSource) (other : Hom (lift D) (powerdomain D))
    (strict : other (liftPointed D).bottom = zero D)
    (restricts : ∀ point, other (up D point) = pure D point) :
    other = ofLift D :=
  extend_unique (pointed D) (pure D) other (strict.trans pointed_bottom.symm) restricts

/-! ### Strong monad morphism -/

/-- Units. -/
theorem ofLift_comp_up (D : Predomain.{0, v} realSource) :
    Hom.comp (ofLift D) (up D) = pure D :=
  Hom.ext (fun point => ofLift_up D point)

/-- Kleisli extension. -/
theorem ofLift_kleisli (morphism : Hom D (lift E)) :
    Hom.comp (ofLift E) (Predomain.kleisli morphism) =
      Hom.comp (kleisli (Hom.comp (ofLift E) morphism)) (ofLift D) :=
  Hom.ext (fun point => by
    cases point with
    | inl failed =>
        cases failed
        change ofLift E (Predomain.kleisli morphism (liftPointed D).bottom) =
          kleisli (Hom.comp (ofLift E) morphism) (ofLift D (liftPointed D).bottom)
        rw [Predomain.kleisli, extend_failure, ofLift_failure, ofLift_failure]
        exact (zero_bind _).symm
    | inr value =>
        change ofLift E (Predomain.kleisli morphism (up D value)) =
          kleisli (Hom.comp (ofLift E) morphism) (ofLift D (up D value))
        rw [Predomain.kleisli, extend_up, ofLift_up]
        exact (pure_bind value (Hom.comp (ofLift E) morphism)).symm)

/-- The functor actions. -/
theorem ofLift_liftMap (morphism : Hom D E) :
    Hom.comp (ofLift E) (liftMap morphism) = Hom.comp (map morphism) (ofLift D) :=
  (ofLift_kleisli (Hom.comp (up E) morphism)).trans
    (congrArg (fun continuation => Hom.comp (kleisli continuation) (ofLift D))
      (Hom.ext (fun point => ofLift_up E (morphism point)) :
        Hom.comp (ofLift E) (Hom.comp (up E) morphism) = Hom.comp (pure E) morphism))

/-- Strengths. -/
theorem ofLift_strength (D : Predomain.{0, v} realSource) (E : Predomain.{0, w} realSource) :
    Hom.comp (ofLift (product D E)) (Predomain.strength D E) =
      Hom.comp (strength D E)
        (pair (Predomain.first D (lift E)) (Hom.comp (ofLift E) (second D (lift E)))) :=
  Hom.ext (fun point => by
    obtain ⟨first, lifted⟩ := point
    cases lifted with
    | inl failed =>
        cases failed
        change ofLift (product D E) (Predomain.strength D E (first, (liftPointed E).bottom)) =
          strength D E (first, ofLift E (liftPointed E).bottom)
        rw [Predomain.strength_bottom, ofLift_failure, ofLift_failure, strength_zero]
    | inr value =>
        change ofLift (product D E) (Predomain.strength D E (first, up E value)) =
          strength D E (first, ofLift E (up E value))
        exact (congrArg (fun lifted => ofLift (product D E) lifted)
            (Predomain.strength_up D E first value)).trans
          ((ofLift_up (product D E) (first, value)).trans
            ((strength_pure first value).symm.trans
              (congrArg (fun point => strength D E (first, point)) (ofLift_up E value).symm))))

end

end Probability.QuasiBorel.Domain.Powerdomain
