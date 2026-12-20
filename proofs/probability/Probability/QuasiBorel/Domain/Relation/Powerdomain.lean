module

public import Probability.QuasiBorel.Domain.Relation.Admissible
public import Probability.QuasiBorel.Domain.Powerdomain.Operations
public import Probability.QuasiBorel.Domain.Relation.FixedPoint
public import Probability.QuasiBorel.Domain.Powerdomain.Probability

/-!
# The relational lifting of the statistical powerdomain

A law in `T D` is known only through its expectations of continuous tests
`D ⇒ W`. To relate a law on `D` to a law on `E` along a relation `R`, compare
expectations of tests that cannot tell related points apart. These are the
pairs `R^⊥` (`orthogonal`): `(f, g)` with `f a = g b` whenever `R a b`. Two
laws are related by `T_R` (`powerdomain`) when their expectations agree on
every such pair (Pro, types report §4.4).

The monad operations preserve `T_R`, each through its expectation equation:
- `pure`: a related pair gives related point masses. The point masses of `a`
  and `b` are related exactly when `(a, b)` lies in the biorthogonal closure
  `R^⊥⊥` (`powerdomain_pure_iff`).
- `bind`: related laws and continuations that send related points to related
  laws. The continuations turn an `S`-compatible pair of tests into an
  `R`-compatible one.
- suprema, zero, scaling and countable sums.

The zero laws are related, so least fixed points on `State ⇒ T Result` of
related bodies are related (`powerdomain_fix_related`).

Constant tests, the same constant on both sides, are compatible with every
relation, so related laws have equal mass, and the probability relation
restricts `T_R` to the mass-one laws. `T` of the equality relation is
equality of laws, on every predomain: the diagonal pairs are the compatible
ones, and laws are equal when their expectations agree.

The biorthogonal closure contains the admissible closure
(`closure_le_biorthogonal`) and can be strictly larger, so the
coproduct-over-codes clause uses the admissible closure.

Not claimed: the language's fundamental lemma or representation independence.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Relation

public section

open Probability.Domain
open Probability.Real (ENNReal)
open Probability.QuasiBorel.SFinite (realSource)
open Probability.QuasiBorel.Domain.Predomain (weight)
open Probability.QuasiBorel.Domain.Powerdomain
  (functional functional_zero functional_bind functional_scale functional_sum mass_apply
    throughTest pure bind scale sum mass)

universe v w x y

variable {D : Predomain.{0, v} realSource} {E : Predomain.{0, w} realSource}

/-- `R^⊥`: pairs of continuous tests that agree on related points. -/
@[expose] def orthogonal (predicate : (Predomain.product D E).space.Carrier → Prop) :
    Relation (Predomain.exponential D weight) (Predomain.exponential E weight) where
  holds := fun pair => ∀ a b, predicate (a, b) → pair.1.val.toFun a = pair.2.val.toFun b
  closed := fun chain _ inside a b related => by
    show ENNReal.iSup _ = ENNReal.iSup _
    exact congrArg ENNReal.iSup (funext fun index => inside index a b related)

theorem orthogonal_holds (predicate : (Predomain.product D E).space.Carrier → Prop)
    (f : Hom D weight) (g : Hom E weight) :
    (orthogonal predicate).holds (f, g) ↔ ∀ a b, predicate (a, b) → f a = g b := Iff.rfl

/-- `R^⊥⊥`: points on which every `R`-compatible pair of tests agrees. -/
@[expose] def biorthogonal (predicate : (Predomain.product D E).space.Carrier → Prop) :
    Relation D E where
  holds := fun pair => ∀ (f : Hom D weight) (g : Hom E weight),
    (orthogonal predicate).holds (f, g) → f pair.1 = g pair.2
  closed := fun chain increasing inside f g compatible => by
    show f (D.order.sup _ _) = g (E.order.sup _ _)
    rw [f.property.preserves, g.property.preserves]
    show ENNReal.iSup _ = ENNReal.iSup _
    exact congrArg ENNReal.iSup (funext fun index => inside index f g compatible)

theorem biorthogonal_holds (predicate : (Predomain.product D E).space.Carrier → Prop)
    (a : D.space.Carrier) (b : E.space.Carrier) :
    (biorthogonal predicate).holds (a, b) ↔
      ∀ (f : Hom D weight) (g : Hom E weight), (orthogonal predicate).holds (f, g) → f a = g b :=
  Iff.rfl

/-- The admissible closure lies inside the biorthogonal closure. -/
theorem closure_le_biorthogonal (predicate : (Predomain.product D E).space.Carrier → Prop)
    (pair : (Predomain.product D E).space.Carrier)
    (related : (Refinement.closure predicate).holds pair) : (biorthogonal predicate).holds pair :=
  (Refinement.closure_least predicate (biorthogonal predicate)
    (fun ⟨a, b⟩ inside _ _ compatible => compatible a b inside) :
      ∀ point, (Refinement.closure predicate).holds point → (biorthogonal predicate).holds point)
    pair related

/-- `T_R`: laws whose expectations agree on every pair of `R`-compatible tests. -/
@[expose] noncomputable def powerdomain (R : Relation D E) :
    Relation (Predomain.powerdomain D) (Predomain.powerdomain E) where
  holds := fun pair => ∀ (f : Hom D weight) (g : Hom E weight),
    (orthogonal R.holds).holds (f, g) → functional pair.1 f = functional pair.2 g
  closed := fun _ _ inside f g compatible => by
    show ENNReal.iSup _ = ENNReal.iSup _
    exact congrArg ENNReal.iSup (funext fun index => inside index f g compatible)

theorem powerdomain_holds (R : Relation D E) (μ : (Predomain.powerdomain D).space.Carrier)
    (ν : (Predomain.powerdomain E).space.Carrier) :
    (powerdomain R).holds (μ, ν) ↔
      ∀ (f : Hom D weight) (g : Hom E weight),
        (orthogonal R.holds).holds (f, g) → functional μ f = functional ν g :=
  Iff.rfl

theorem powerdomain_pure (R : Relation D E) (a : D.space.Carrier) (b : E.space.Carrier)
    (related : R.holds (a, b)) : (powerdomain R).holds (pure D a, pure E b) :=
  fun _ _ compatible => compatible a b related

/-- Related point masses are exactly the biorthogonal closure. -/
theorem powerdomain_pure_iff (R : Relation D E) (a : D.space.Carrier) (b : E.space.Carrier) :
    (powerdomain R).holds (pure D a, pure E b) ↔ (biorthogonal R.holds).holds (a, b) :=
  Iff.rfl

theorem powerdomain_bind {D' : Predomain.{0, x} realSource} {E' : Predomain.{0, y} realSource}
    (R : Relation D E) (S : Relation D' E')
    (μ : (Predomain.powerdomain D).space.Carrier) (ν : (Predomain.powerdomain E).space.Carrier)
    (k : Hom D (Predomain.powerdomain D')) (l : Hom E (Predomain.powerdomain E'))
    (sources : (powerdomain R).holds (μ, ν))
    (continuations : (exponential R (powerdomain S)).holds (k, l)) :
    (powerdomain S).holds (bind D D' (μ, k), bind E E' (ν, l)) := by
  intro f g compatible
  rw [functional_bind, functional_bind]
  exact sources (throughTest k f) (throughTest l g)
    (fun a b related => continuations a b related f g compatible)

theorem powerdomain_sup (R : Relation D E)
    (μ : Nat → (Predomain.powerdomain D).space.Carrier)
    (ν : Nat → (Predomain.powerdomain E).space.Carrier)
    (μChain : (Predomain.powerdomain D).order.Chain μ)
    (νChain : (Predomain.powerdomain E).order.Chain ν)
    (related : ∀ n, (powerdomain R).holds (μ n, ν n)) :
    (powerdomain R).holds ((Predomain.powerdomain D).order.sup μ μChain,
      (Predomain.powerdomain E).order.sup ν νChain) :=
  (powerdomain R).closed (fun n => (μ n, ν n)) (fun low high order => ⟨μChain low high order,
    νChain low high order⟩) related

theorem powerdomain_zero (R : Relation D E) :
    (powerdomain R).holds (Powerdomain.zero D, Powerdomain.zero E) := by
  intro f g _
  rw [functional_zero, functional_zero]

theorem powerdomain_scale (R : Relation D E) (factor : ENNReal)
    (μ : (Predomain.powerdomain D).space.Carrier) (ν : (Predomain.powerdomain E).space.Carrier)
    (related : (powerdomain R).holds (μ, ν)) :
    (powerdomain R).holds (scale D (factor, μ), scale E (factor, ν)) := by
  intro f g compatible
  rw [functional_scale, functional_scale, related f g compatible]

theorem powerdomain_sum (R : Relation D E)
    (μ : Nat → (Predomain.powerdomain D).space.Carrier)
    (ν : Nat → (Predomain.powerdomain E).space.Carrier)
    (related : ∀ n, (powerdomain R).holds (μ n, ν n)) :
    (powerdomain R).holds (sum D μ, sum E ν) := by
  intro f g compatible
  rw [functional_sum, functional_sum]
  exact congrArg ENNReal.tsum (funext fun index => related index f g compatible)

/-- Constant tests, the same constant on both sides, are compatible with every
relation, so related laws have equal mass. -/
theorem powerdomain_mass (R : Relation D E)
    (μ : (Predomain.powerdomain D).space.Carrier) (ν : (Predomain.powerdomain E).space.Carrier)
    (related : (powerdomain R).holds (μ, ν)) : mass D μ = mass E ν := by
  rw [mass_apply, mass_apply]
  exact related _ _ (fun _ _ _ => rfl)

/-- `T` of the equality relation is equality of laws, on every predomain. -/
theorem powerdomain_equality (μ ν : (Predomain.powerdomain D).space.Carrier) :
    (powerdomain (equality D)).holds (μ, ν) ↔ μ = ν := by
  constructor
  · intro related
    exact Powerdomain.ext (fun f => related f f (fun _ _ equal => congrArg f.val.toFun equal))
  · rintro rfl f g compatible
    have equal : f = g := Hom.ext (fun a => compatible a a rfl)
    rw [equal]

/-- Recursive probabilistic programs: on `State ⇒ T Result`, pointed by the
constant zero law, least fixed points of bodies related at
`(R ⇒ T_S) ⇒ (R ⇒ T_S)` are related at `R ⇒ T_S`. This is `fix_related` at
`T`, where the zero laws are related (`powerdomain_zero`). -/
theorem powerdomain_fix_related {State : Predomain.{0, v} realSource}
    {State' : Predomain.{0, w} realSource} {Result : Predomain.{0, x} realSource}
    {Result' : Predomain.{0, y} realSource} (R : Relation State State')
    (S : Relation Result Result') :
    (exponential (exponential (exponential R (powerdomain S)) (exponential R (powerdomain S)))
      (exponential R (powerdomain S))).holds
      (Predomain.fix (Predomain.exponential State (Predomain.powerdomain Result))
        (Predomain.pointedExponential State (Predomain.powerdomain Result)
          (Powerdomain.pointed Result)),
       Predomain.fix (Predomain.exponential State' (Predomain.powerdomain Result'))
        (Predomain.pointedExponential State' (Predomain.powerdomain Result')
          (Powerdomain.pointed Result'))) :=
  fix_related _ _ _ _ (exponential R (powerdomain S)) (fun _ _ _ => powerdomain_zero S)

/-- The probability relation: `T_R` restricted to the mass-one carriers. -/
noncomputable def probability (R : Relation D E) :
    Relation (Predomain.probability D) (Predomain.probability E) :=
  refine (Powerdomain.massOne D) (Powerdomain.massOne E) (powerdomain R)

theorem probability_holds (R : Relation D E)
    (μ : (Predomain.probability D).space.Carrier)
    (ν : (Predomain.probability E).space.Carrier) :
    (probability R).holds (μ, ν) ↔ (powerdomain R).holds (μ.val, ν.val) :=
  Iff.rfl

/-- A related pair is mass-one on both sides or on neither. -/
theorem powerdomain_massOne (R : Relation D E)
    (μ : (Predomain.powerdomain D).space.Carrier) (ν : (Predomain.powerdomain E).space.Carrier)
    (related : (powerdomain R).holds (μ, ν)) :
    (Powerdomain.massOne D).holds μ ↔ (Powerdomain.massOne E).holds ν := by
  rw [Powerdomain.massOne_holds, Powerdomain.massOne_holds, powerdomain_mass R μ ν related]

end

end Probability.QuasiBorel.Domain.Relation
