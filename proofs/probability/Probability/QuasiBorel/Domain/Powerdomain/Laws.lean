module

public import Probability.QuasiBorel.Domain.Powerdomain.Operations
public import Probability.Real.Series.Ratio

/-!
# Laws of the statistical powerdomain

Bind is continuous jointly in its source and its continuation (7), so Kleisli
extension is continuous in the continuation and `T` is continuous on maps
(`map_continuous`, Pro's (A10)). `T` is a strong monad (8). Every law is an equation of points of `T`, so it is proved
by (5): both sides read the same functional at every test. Pointwise reading
reduces each law to an identity of tests, except for `bind_zero` and
`bind_sum`, which use countable linearity of points in the test. The
zero-functional lemma, that a point of mass zero is zero, goes by induction over
the generated points instead (`eq_zero_of_mass_zero`).
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Powerdomain

public section

open Probability.Domain
open Probability.Real (ENNReal)
open Probability.QuasiBorel.SFinite (realSource)
open Probability.QuasiBorel.Domain.Predomain hiding kleisli strength

universe v w x y

variable {D : Predomain.{0, v} realSource} {E : Predomain.{0, w} realSource}
  {F : Predomain.{0, x} realSource}

/-! ### Continuity of bind (7) -/

/-- (7): bind preserves suprema of chains of sources and continuations together. -/
theorem functional_bind_sup (points : Nat → (powerdomain D).space.Carrier)
    (pointsChain : (powerdomain D).order.Chain points)
    (continuations : Nat → Hom D (powerdomain E))
    (continuationsChain : (exponential D (powerdomain E)).order.Chain continuations)
    (test : Hom E weight) :
    functional (bind D E ((powerdomain D).order.sup points pointsChain,
        (exponential D (powerdomain E)).order.sup continuations continuationsChain)) test =
      ENNReal.iSup (fun index => functional (bind D E (points index, continuations index)) test) :=
  congrArg (fun point => functional point test)
    ((bind D E).property.preserves (fun index => (points index, continuations index))
      (fun first second order => ⟨pointsChain first second order, continuationsChain first second order⟩))

/-- Kleisli extension is continuous in the continuation: it is the curried
bind. -/
theorem kleisli_continuous (D : Predomain.{0, v} realSource) (E : Predomain.{0, w} realSource) :
    (exponential D (powerdomain E)).order.Continuous
      (exponential (powerdomain D) (powerdomain E)).order
      (fun continuation : Hom D (powerdomain E) => kleisli continuation) := by
  let joint : Hom (exponential D (powerdomain E)) (exponential (powerdomain D) (powerdomain E)) :=
    curry (Hom.comp (bind D E) (pair (second _ _) (first _ _)))
  have same : (fun continuation : Hom D (powerdomain E) => kleisli continuation) =
      fun continuation => (joint.val.toFun continuation :
        Hom (powerdomain D) (powerdomain E)) :=
    funext (fun _ => Hom.ext (fun _ => rfl))
  rw [same]
  exact joint.property

/-- (A10): `T` is continuous on maps, `T (⊔ fₙ) = ⊔ T fₙ`. Postcomposition
with `pure` is continuous, and `map f` is the Kleisli extension of `pure ∘ f`. -/
theorem map_continuous (D : Predomain.{0, v} realSource) (E : Predomain.{0, w} realSource) :
    (exponential D E).order.Continuous (exponential (powerdomain D) (powerdomain E)).order
      (fun function : Hom D E => map function) :=
  (kleisli_continuous D E).comp
    (f := fun function : Hom D E => Hom.comp (pure E) function)
    ⟨fun below point => (pure E).property.monotone (below point),
      fun _ _ => Hom.ext (fun _ => (pure E).property.preserves _ _)⟩

/-! ### The monad laws (8), pointwise -/

theorem pure_bind (point : D.space.Carrier) (continuation : Hom D (powerdomain E)) :
    bind D E (pure D point, continuation) = continuation point :=
  ext (fun test => functional_bind (pure D point) continuation test)

theorem bind_pure (point : (powerdomain D).space.Carrier) :
    bind D D (point, pure D) = point :=
  ext (fun test => (functional_bind point (pure D) test).trans
    (congrArg (functional point) (Hom.ext (fun _ => rfl))))

theorem bind_assoc (point : (powerdomain D).space.Carrier) (first : Hom D (powerdomain E))
    (second : Hom E (powerdomain F)) :
    bind E F (bind D E (point, first), second) =
      bind D F (point, Hom.comp (kleisli second) first) :=
  ext (fun test => (functional_bind _ second test).trans
    ((functional_bind point first _).trans
      ((congrArg (functional point)
        (Hom.ext (fun middle => (functional_kleisli second (first middle) test).symm))).trans
        (functional_bind point _ test).symm)))

theorem zero_bind (continuation : Hom D (powerdomain E)) :
    bind D E (zero D, continuation) = zero E :=
  ext (fun test => (functional_bind (zero D) continuation test).trans
    ((functional_zero _).trans (functional_zero test).symm))

theorem bind_zero (point : (powerdomain D).space.Carrier) :
    bind D E (point, Hom.constant D (powerdomain E) (zero E)) = zero E :=
  ext (fun test => (functional_bind point _ test).trans
    ((congrArg (functional point) (Hom.ext (fun _ => functional_zero test))).trans
      (((functional_constant point ENNReal.zero).trans (ENNReal.zero_mul _)).trans
        (functional_zero test).symm)))

theorem scale_bind (factor : ENNReal) (point : (powerdomain D).space.Carrier)
    (continuation : Hom D (powerdomain E)) :
    bind D E (scale D (factor, point), continuation) =
      scale E (factor, bind D E (point, continuation)) :=
  ext (fun test => (functional_bind _ continuation test).trans
    (congrArg (ENNReal.mul factor) (functional_bind point continuation test).symm))

theorem sum_bind (points : Nat → (powerdomain D).space.Carrier)
    (continuation : Hom D (powerdomain E)) :
    bind D E (sum D points, continuation) =
      sum E (fun index => bind D E (points index, continuation)) :=
  ext (fun test => (functional_bind _ continuation test).trans
    (congrArg ENNReal.tsum
      (funext (fun index => (functional_bind (points index) continuation test).symm))))

theorem bind_sum (point : (powerdomain D).space.Carrier)
    (continuations : Nat → Hom D (powerdomain E)) :
    bind D E (point, Hom.comp (sum E) (tuple continuations)) =
      sum E (fun index => bind D E (point, continuations index)) :=
  ext (fun test => (functional_bind point _ test).trans
    ((congrArg (functional point)
      (Hom.ext (fun _ => rfl) :
        throughTest (Hom.comp (sum E) (tuple continuations)) test =
          sumTest (fun index => throughTest (continuations index) test))).trans
      ((functional_sumTest point _).trans
        (congrArg ENNReal.tsum
          (funext (fun index => (functional_bind point (continuations index) test).symm))))))

theorem scale_scale (first second : ENNReal) (point : (powerdomain D).space.Carrier) :
    scale D (first, scale D (second, point)) = scale D (ENNReal.mul first second, point) :=
  ext (fun test => (ENNReal.mul_assoc first second (functional point test)).symm)

theorem scale_one (point : (powerdomain D).space.Carrier) :
    scale D (ENNReal.one, point) = point :=
  ext (fun test => ENNReal.one_mul (functional point test))

section ZeroFunctional

open Probability.Measure hiding Space
open Probability.Measure.Real (volume)

/-- A point of mass zero is zero. At a generated point, every test is below
`∞ · 1` on success and zero on failure; the predicate is chain-closed. -/
theorem eq_zero_of_mass_zero :
    ∀ point : (powerdomain D).space.Carrier, mass D point = ENNReal.zero → point = zero D := by
  refine induction (fun point => mass D point = ENNReal.zero → point = zero D) ?_ ?_
  · intro (random : Hom line (lift D)) empty
    apply ext
    intro (test : Hom D weight)
    refine (functional_generate random test).trans (Eq.trans ?_ (functional_zero test).symm)
    have total : lintegral volume (fun seed =>
        extend weightPointed (Hom.constant D weight ENNReal.one) (random seed)) = ENNReal.zero :=
      (functional_generate random (Hom.constant D weight ENNReal.one)).symm.trans empty
    have bound : ∀ value : (lift D).space.Carrier,
        ENNReal.le (extend weightPointed test value)
          (ENNReal.mul ENNReal.top
            (extend weightPointed (Hom.constant D weight ENNReal.one) value)) := by
      intro value
      cases value with
      | inl _ =>
          show ENNReal.le ENNReal.zero (ENNReal.mul ENNReal.top ENNReal.zero)
          rw [ENNReal.mul_zero]
          exact ENNReal.le_refl _
      | inr value =>
          show ENNReal.le (test value) (ENNReal.mul ENNReal.top ENNReal.one)
          rw [ENNReal.mul_one]
          exact ENNReal.le_top _
    apply ENNReal.le_antisymm _ (ENNReal.zero_le _)
    refine ENNReal.le_trans (lintegral_mono volume (fun seed => bound (random seed))) ?_
    rw [lintegral_smul volume ENNReal.top (along_measurable random _), total, ENNReal.mul_zero]
    exact ENNReal.le_refl _
  · intro chain increasing previous empty
    have each : ∀ index, chain index = zero D := fun index =>
      previous index (ENNReal.le_antisymm
        (empty ▸ (mass D).property.monotone
          ((powerdomain D).order.below_sup chain increasing index))
        (ENNReal.zero_le _))
    exact (CPO.sup_congr _ increasing (fun _ _ _ => (powerdomain D).order.refl _)
      (funext each)).trans (CPO.sup_const _ _)

theorem scale_densityRatio {weight : ENNReal} (finite : ENNReal.Finite weight)
    (nonzero : weight ≠ ENNReal.zero) (point : (powerdomain D).space.Carrier) :
    scale D (weight, scale D (ENNReal.densityRatio ENNReal.one weight, point)) = point := by
  rw [scale_scale, ENNReal.mul_comm, ENNReal.densityRatio_one_mul finite nonzero, scale_one]

end ZeroFunctional

/-- The mass of a bind integrates the continuation's mass. -/
theorem mass_bind (point : (powerdomain D).space.Carrier) (continuation : Hom D (powerdomain E)) :
    mass E (bind D E (point, continuation)) = functional point (Hom.comp (mass E) continuation) :=
  (functional_bind point continuation (Hom.constant E weight ENNReal.one)).trans
    (congrArg (functional point) (Hom.ext (fun _ => rfl) :
      throughTest continuation (Hom.constant E weight ENNReal.one) =
        Hom.comp (mass E) continuation))

/-- Binding a probability law to probability continuations keeps mass one. -/
theorem mass_bind_of_probability (point : (powerdomain D).space.Carrier)
    (continuation : Hom D (powerdomain E)) (probability : mass D point = ENNReal.one)
    (each : ∀ value, mass E (continuation value) = ENNReal.one) :
    mass E (bind D E (point, continuation)) = ENNReal.one := by
  have constant : Hom.comp (mass E) continuation = Hom.constant D weight ENNReal.one :=
    Hom.ext each
  rw [mass_bind, constant]
  exact probability

/-- Tail absorption: if `a_n ↑ t` and `a_n ≤ t_m` for `n ≤ m`, adding `δ_t` to
`Σ δ_{t_m}` changes nothing. A test positive at `t` is positive at some `a_N`,
so it is at least that at every later `t_m`, and its sum over the `t_m` is
infinite. -/
theorem sum_pure_absorbs (points approximants : Nat → D.space.Carrier)
    (increasing : D.order.Chain approximants)
    (below : ∀ first second, first ≤ second → D.order.le (approximants first) (points second)) :
    sum D (fun index => pure D (points index)) =
      sum D (fun index => Nat.casesOn (motive := fun _ => (powerdomain D).space.Carrier) index
        (pure D (D.order.sup approximants increasing)) (fun previous => pure D (points previous))) := by
  apply ext
  intro (test : Hom D weight)
  rw [functional_sum, functional_sum]
  let values : Nat → ENNReal := fun index => test (points index)
  let shifted : Nat → ENNReal := fun index =>
    functional (Nat.casesOn (motive := fun _ => (powerdomain D).space.Carrier) index
      (pure D (D.order.sup approximants increasing)) (fun previous => pure D (points previous))) test
  have split : ENNReal.tsum shifted =
      ENNReal.add (test (D.order.sup approximants increasing)) (ENNReal.tsum values) := by
    refine (ENNReal.partialSum_add_tail shifted 1).symm.trans ?_
    have head : ENNReal.partialSum shifted 1 = test (D.order.sup approximants increasing) :=
      ENNReal.zero_add _
    have tail : (fun index => shifted (1 + index)) = values :=
      funext (fun index => by rw [Nat.add_comm]; rfl)
    rw [head, tail]
  show ENNReal.tsum values = ENNReal.tsum shifted
  rw [split]
  by_cases vanishes : test (D.order.sup approximants increasing) = ENNReal.zero
  · rw [vanishes, ENNReal.zero_add]
  · have reached : ∃ stage, test (approximants stage) ≠ ENNReal.zero := by
      refine Classical.byContradiction (fun none => vanishes ?_)
      refine (test.property.preserves approximants increasing).trans ?_
      show ENNReal.iSup (fun index => test (approximants index)) = ENNReal.zero
      rw [funext (fun index => Classical.byContradiction (fun nonzero => none ⟨index, nonzero⟩))]
      exact ENNReal.iSup_const ENNReal.zero
    obtain ⟨stage, positive⟩ := reached
    have infinite : ENNReal.tsum values = ENNReal.top := by
      refine ENNReal.le_antisymm (ENNReal.le_top _) ?_
      rw [← ENNReal.tsum_const_of_ne_zero positive]
      refine ENNReal.le_trans (ENNReal.tsum_le_tsum (fun index => ?_)) (ENNReal.tail_le_tsum values stage)
      exact test.property.monotone (below stage (stage + index) (Nat.le_add_right stage index))
    rw [infinite, ENNReal.add_top]

/-! ### The monad laws (8), as morphisms -/

theorem kleisli_comp_pure (continuation : Hom D (powerdomain E)) :
    Hom.comp (kleisli continuation) (pure D) = continuation :=
  Hom.ext (fun point => pure_bind point continuation)

theorem kleisli_pure : kleisli (pure D) = Hom.identity (powerdomain D) :=
  Hom.ext (fun point => bind_pure point)

theorem kleisli_comp (first : Hom D (powerdomain E)) (second : Hom E (powerdomain F)) :
    Hom.comp (kleisli second) (kleisli first) = kleisli (Hom.comp (kleisli second) first) :=
  Hom.ext (fun point => bind_assoc point first second)

theorem map_identity : map (Hom.identity D) = Hom.identity (powerdomain D) :=
  Hom.ext (fun point => ext (fun test => functional_map (Hom.identity D) point test))

theorem map_comp (first : Hom D E) (second : Hom E F) :
    map (Hom.comp second first) = Hom.comp (map second) (map first) :=
  Hom.ext (fun point => ext (fun test =>
    (functional_map (Hom.comp second first) point test).trans
      ((functional_map first point (Hom.comp test second)).trans
        (functional_map second (map first point) test).symm)))

theorem map_comp_pure (function : Hom D E) :
    Hom.comp (map function) (pure D) = Hom.comp (pure E) function :=
  Hom.ext (fun point => ext (fun test => functional_map function (pure D point) test))

/-- `(>>= k) ∘ T f = (>>= k ∘ f)`. -/
theorem kleisli_comp_map (function : Hom D E) (continuation : Hom E (powerdomain F)) :
    Hom.comp (kleisli continuation) (map function) = kleisli (Hom.comp continuation function) := by
  show Hom.comp (kleisli continuation) (kleisli (Hom.comp (pure E) function)) = _
  rw [kleisli_comp, ← Hom.comp_assoc, kleisli_comp_pure]

/-! ### Strength -/

theorem map_second_strength (first : D.space.Carrier) (point : (powerdomain E).space.Carrier) :
    map (second D E) (strength D E (first, point)) = point :=
  ext (fun test => (functional_map (second D E) _ test).trans
    ((functional_strength first point _).trans
      (congrArg (functional point) (Hom.ext (fun _ => rfl)))))

theorem strength_pure (first : D.space.Carrier) (other : E.space.Carrier) :
    strength D E (first, pure E other) = pure (product D E) (first, other) :=
  ext (fun test => functional_strength first (pure E other) test)

theorem strength_zero (first : D.space.Carrier) :
    strength D E (first, zero E) = zero (product D E) :=
  ext (fun test => (functional_strength first (zero E) test).trans
    ((functional_zero _).trans (functional_zero test).symm))

theorem strength_bind (first : D.space.Carrier) (point : (powerdomain E).space.Carrier)
    (continuation : Hom E (powerdomain F)) :
    strength D F (first, bind E F (point, continuation)) =
      bind E (product D F) (point,
        Hom.comp (strength D F) (pair (Hom.constant E D first) continuation)) :=
  ext (fun test => (functional_strength first _ test).trans
    ((functional_bind point continuation _).trans
      ((congrArg (functional point)
        (Hom.ext (fun middle => (functional_strength first (continuation middle) test).symm))).trans
        (functional_bind point _ test).symm)))

theorem strength_natural {D' : Predomain.{0, x} realSource} {E' : Predomain.{0, y} realSource}
    (left : Hom D D') (right : Hom E E') (first : D.space.Carrier)
    (point : (powerdomain E).space.Carrier) :
    strength D' E' (left first, map right point) =
      map (pair (Hom.comp left (Predomain.first D E)) (Hom.comp right (second D E)))
        (strength D E (first, point)) :=
  ext (fun test => (functional_strength (left first) (map right point) test).trans
    ((functional_map right point _).trans
      ((congrArg (functional point)
        (Hom.ext (fun _ => rfl) :
          Hom.comp (sectionTest (left first) test) right =
            sectionTest first (Hom.comp test
              (pair (Hom.comp left (Predomain.first D E)) (Hom.comp right (second D E)))))).trans
        ((functional_strength first point _).symm.trans
          (functional_map _ (strength D E (first, point)) test).symm))))

/-- Reading a test of `D × (E × F)` along the reassociation at a fixed
`(first, middle)` is reading it at `first`, then at `middle`. -/
theorem sectionTest_associate (first : D.space.Carrier) (middle : E.space.Carrier)
    (test : Hom (product D (product E F)) weight) :
    sectionTest (E := F) (D := product D E) (first, middle) (Hom.comp test
        (pair (Hom.comp (Predomain.first D E) (Predomain.first (product D E) F))
          (pair (Hom.comp (second D E) (Predomain.first (product D E) F))
            (second (product D E) F)))) =
      sectionTest middle (sectionTest first test) :=
  Hom.ext (fun _ => rfl)

theorem strength_associate (first : D.space.Carrier) (middle : E.space.Carrier)
    (point : (powerdomain F).space.Carrier) :
    map (pair (Hom.comp (Predomain.first D E) (Predomain.first (product D E) F))
          (pair (Hom.comp (second D E) (Predomain.first (product D E) F))
            (second (product D E) F)))
        (strength (product D E) F ((first, middle), point)) =
      strength D (product E F) (first, strength E F (middle, point)) :=
  ext (fun test =>
    (functional_map _ (strength (product D E) F ((first, middle), point)) test).trans
      ((functional_strength (D := product D E) (first, middle) point _).trans
        ((congrArg (functional point) (sectionTest_associate first middle test)).trans
          ((functional_strength middle point (sectionTest first test)).symm.trans
            (functional_strength first (strength E F (middle, point)) test).symm))))

end

end Probability.QuasiBorel.Domain.Powerdomain
