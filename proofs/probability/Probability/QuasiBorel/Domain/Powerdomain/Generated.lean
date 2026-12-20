module

public import Probability.QuasiBorel.Domain.Factorization
public import Probability.QuasiBorel.Domain.Randomization

/-!
# The generated statistical powerdomain

A randomization of a predomain `D` turns Lebesgue volume on the real line into
a weighted collection of points of `D`. Its expectation is a continuous
functional in the continuation object `J D = (D ⇒ W) ⇒ W`. The statistical
powerdomain `T D` of Vákár, Kammar and Staton keeps exactly the functionals
that these expectations generate. It is the least set that contains every
expectation and is closed under suprema of increasing sequences, ordered and
with suprema as in `J D`.

The random families of `T D` are generated alongside the points:
expectations of accepted random families of randomizations, constants at
generated points, measurable reparameterization, countable measurable
assembly, and pointwise increasing suprema. Generating them, instead of taking
every `J D` plot whose values lie in `T D`, keeps the random structure that the
monad and comparison proofs use. Randomizations are not quotiented: increasing
classes need not have increasing representatives, so a point is a functional
and not a class of randomizations. Points are equal when their expectations
agree at every continuous test.

The interface is `functional`, `embed`, `generate`, `ext`, `le_iff`,
`functional_sup`, `induction` and `randomInduction`. The representation behind
it is the point closure and the random closure of the expectation map
`randomExpectationMap D : R D → J D` (`Factorization.PointClosure`,
`RandomClosure` at `Factorization.ImageFamily`), with the subtype carrier.

Witnesses: the randomization that always fails generates `zero`, the zero
functional. A constant family at a generated point lies in the random closure
(`Factorization.PointClosure.constant_closure`).

Not claimed: that the inclusion `T D → J D` reflects random families, the
operations and laws of `T D`, and that continuous tests separate the laws of
any other model.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Predomain

public section

open Probability.Domain
open Probability.Measure hiding Space
open Probability.Measure.Real (borel Carrier volume)
open Probability.Real (ENNReal)
open Probability.QuasiBorel.SFinite (realSource weightSpace)
open Probability.QuasiBorel.Domain.Factorization

universe v

variable {D : Predomain.{0, v} realSource}

/-- The quasi-Borel space of generated points with generated random families.
The generated points are the point closure of the expectation map: the
expectations of randomizations, closed under suprema of increasing sequences.
The generated families are its random closure: the expectation families of
accepted random randomizations, closed under measurable reparameterization,
countable measurable assembly and pointwise increasing suprema. -/
@[expose] noncomputable def powerdomainSpace (D : Predomain.{0, v} realSource) :
    Space realSource where
  Carrier := {point : (continuation D).space.Carrier // PointClosure (randomExpectationMap D) point}
  Random := fun family => RandomClosure realSource (continuation D).order
    (ImageFamily (randomExpectationMap D)) (fun seed => (family seed).val)
  constant := fun point => PointClosure.constant_closure point.property
  reparam := fun measurable generated =>
    RandomClosure.reparam (source := realSource) measurable generated
  piecewise := fun measurable generated =>
    RandomClosure.piecewise (source := realSource) measurable generated

/-- The statistical powerdomain `T D`, ordered and with suprema as in `J D`. -/
@[expose] noncomputable def powerdomain (D : Predomain.{0, v} realSource) :
    Predomain realSource where
  space := powerdomainSpace D
  order := (continuation D).order.subtype (PointClosure (randomExpectationMap D))
    (fun chain increasing generated => PointClosure.sup chain increasing generated)
  random_sup := fun _ increasing generated =>
    RandomClosure.sup (source := realSource) (order := (continuation D).order) increasing generated

end

end Probability.QuasiBorel.Domain.Predomain

namespace Probability.QuasiBorel.Domain.Powerdomain

public section

open Probability.Domain
open Probability.Measure hiding Space
open Probability.Measure.Real (borel Carrier volume)
open Probability.Real (ENNReal)
open Probability.QuasiBorel.SFinite (realSource weightSpace)
open Probability.QuasiBorel.Domain.Predomain
open Probability.QuasiBorel.Domain.Factorization

universe v

variable {D : Predomain.{0, v} realSource}

/-- A point's expectation functional `(D ⇒ W) → W`. -/
@[expose] def functional (point : (powerdomain D).space.Carrier) :
    Hom (exponential D weight) weight :=
  point.val

/-- The zero functional, the expectation of the randomization that always fails. -/
@[expose] noncomputable def zero (D : Predomain.{0, v} realSource) :
    (powerdomain D).space.Carrier :=
  ⟨randomExpectationMap D (failing D),
    PointClosure.image (epi := randomExpectationMap D) (failing D)⟩

theorem functional_zero (test : Hom D weight) : functional (zero D) test = ENNReal.zero :=
  randomExpectation_failing test

/-- The inclusion `T D → J D`, a continuous map. -/
@[expose] noncomputable def embed (D : Predomain.{0, v} realSource) :
    Hom (powerdomain D) (continuation D) :=
  ⟨{ toFun := fun point => point.val
     map_random := fun generated => RandomClosure.image_random generated },
   { monotone := fun below => below
     preserves := fun _ _ => rfl }⟩

theorem embed_apply (point : (powerdomain D).space.Carrier) :
    (embed D point : Hom (exponential D weight) weight) = functional point := rfl

/-- Randomizations generate `T D`: expectation, corestricted. -/
noncomputable def generate (D : Predomain.{0, v} realSource) :
    Hom (randomizations D) (powerdomain D) :=
  ⟨{ toFun := fun random => ⟨randomExpectationMap D random,
       PointClosure.image (epi := randomExpectationMap D) random⟩
     map_random := fun accepted => RandomClosure.generator (ImageFamily.image accepted) },
   { monotone := fun below => (randomExpectationMap D).property.monotone below
     preserves := fun chain increasing =>
       Subtype.ext ((randomExpectationMap D).property.preserves chain increasing) }⟩

theorem embed_generate : Hom.comp (embed D) (generate D) = randomExpectationMap D :=
  Hom.ext (fun _ => rfl)

theorem functional_generate (random : Hom line (lift D)) (test : Hom D weight) :
    functional (generate D random) test =
      lintegral volume (fun seed => extend weightPointed test (random seed)) :=
  randomExpectation_apply random test

/-- (5): points are equal when their expectations agree at every continuous test. -/
theorem ext {left right : (powerdomain D).space.Carrier}
    (equal : ∀ test, functional left test = functional right test) : left = right :=
  Subtype.ext (Hom.ext equal)

theorem le_iff (left right : (powerdomain D).space.Carrier) :
    (powerdomain D).order.le left right ↔
      ∀ test, ENNReal.le (functional left test) (functional right test) :=
  Iff.rfl

theorem functional_sup (chain : Nat → (powerdomain D).space.Carrier)
    (increasing : (powerdomain D).order.Chain chain) (test : Hom D weight) :
    functional ((powerdomain D).order.sup chain increasing) test =
      ENNReal.iSup (fun index => functional (chain index) test) :=
  rfl

/-- Density of the generated points: an admissible predicate that holds at
every generated randomization holds everywhere. -/
theorem induction (predicate : (powerdomain D).space.Carrier → Prop)
    (fromGenerate : ∀ random, predicate (generate D random))
    (admissible : (powerdomain D).order.Admissible predicate) :
    ∀ point, predicate point := by
  intro ⟨value, generated⟩
  induction generated with
  | image random => exact fromGenerate random
  | sup chain increasing generated previous =>
      exact admissible (fun index => ⟨chain index, generated index⟩) increasing previous

/-- Density of the generated random families: a predicate on random families
closed under the generating operations holds at every random family. -/
theorem randomInduction (predicate : (Carrier → (powerdomain D).space.Carrier) → Prop)
    (fromGenerate : ∀ random, (randomizations D).space.Random random →
      predicate (fun seed => generate D (random seed)))
    (fromReparam : ∀ (reparam : Carrier → Carrier) family, realSource.Measurable reparam →
      (powerdomain D).space.Random family → predicate family →
      predicate (fun seed => family (reparam seed)))
    (fromPiecewise : ∀ (partition : Carrier → Nat)
      (branches : Nat → Carrier → (powerdomain D).space.Carrier),
      realSource.Partition partition → (∀ index, (powerdomain D).space.Random (branches index)) →
      (∀ index, predicate (branches index)) →
      predicate (fun seed => branches (partition seed) seed))
    (fromSup : ∀ (chain : Nat → Carrier → (powerdomain D).space.Carrier)
      (increasing : ∀ seed, (powerdomain D).order.Chain (fun index => chain index seed)),
      (∀ index, (powerdomain D).space.Random (chain index)) →
      (∀ index, predicate (chain index)) →
      predicate (fun seed => (powerdomain D).order.sup (fun index => chain index seed)
        (increasing seed))) :
    ∀ family, (powerdomain D).space.Random family → predicate family := by
  intro family generated
  suffices key : ∀ (values : Carrier → (continuation D).space.Carrier)
      (accepted : RandomClosure realSource (continuation D).order
        (ImageFamily (randomExpectationMap D)) values),
      predicate (fun seed => ⟨values seed, accepted.image_point seed⟩) from
    key _ generated
  intro values accepted
  induction accepted with
  | generator generated =>
      cases generated with
      | @image random accepted => exact fromGenerate random accepted
  | @reparam reparam values measurable generated previous =>
      exact fromReparam reparam (fun seed => ⟨values seed, generated.image_point seed⟩)
        measurable generated previous
  | @piecewise partition branches measurable generated previous =>
      exact fromPiecewise partition
        (fun index seed => ⟨branches index seed, (generated index).image_point seed⟩)
        measurable generated previous
  | @sup chain increasing generated previous =>
      exact fromSup (fun index seed => ⟨chain index seed, (generated index).image_point seed⟩)
        increasing generated previous

end

end Probability.QuasiBorel.Domain.Powerdomain
