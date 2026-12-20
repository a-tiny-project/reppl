module

public import Probability.QuasiBorel.Domain.Powerdomain.Closure

/-!
# Operations of the statistical powerdomain

The continuation monad on `J D = (D ⇒ W) ⇒ W` restricts to `T D`. Each
operation is first built on `J` from evaluation and currying, so continuity and
the quasi-Borel property come from the cartesian closed structure. It is then
corestricted to `T` by a closure theorem that says it sends generated families
to generated families:

- `pure`: a point mass is a randomization (`randomizable`).
- `bind`: density under products reduces to an expectation source. Its
  continuation, extended strictly to the lift, is read along the randomization
  on encoded seeds, which is density under lifting, and integrated against
  Lebesgue on the second coordinate, which is density under real-source
  exponentials.
- `scale`: integration against a weighted Dirac kernel.
- `sum`: density under countable sums.
- `strength`: `bind` against `pure`.

The defining equations (6) hold by definition: each operation reads its
functional through the corresponding operation on tests. Countable linearity in
the test is proved by induction on generated points.

Random families of `T D` are the generated ones, by name (`random_iff`).
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Powerdomain

public section

open Probability.Domain
open Probability.Measure hiding Space
open Probability.Measure.Real (borel Carrier volume)
open Probability.Measure.StandardBorel (RealPair.encode RealPair.decode)
open Probability.Real (ENNReal)
open Probability.QuasiBorel.SFinite (realSource weightSpace)
open Probability.QuasiBorel.Domain.Predomain hiding kleisli strength
open Probability.QuasiBorel.Domain.Factorization

universe v w

variable {D : Predomain.{0, v} realSource} {E : Predomain.{0, w} realSource}

/-! ### Random families -/

/-- The random families of `T D` are exactly the generated families. -/
theorem random_iff (family : Carrier → (powerdomain D).space.Carrier) :
    (powerdomain D).space.Random family ↔
      RandomClosure realSource (continuation D).order (ImageFamily (randomExpectationMap D))
        (fun seed => (family seed).val) :=
  Iff.rfl

/-! ### The continuation monad on `J` -/

/-- `a ↦ (h ↦ h a)`. -/
@[expose] noncomputable def pureMap (D : Predomain.{0, v} realSource) :
    Hom D (continuation D) :=
  curry (Hom.comp (evaluate D weight)
    (pair (second D (exponential D weight)) (first D (exponential D weight))))

theorem read_pure (point : D.space.Carrier) (test : Hom D weight) :
    read (pureMap D point) test = test point :=
  rfl

/-- `(k, h) ↦ (a ↦ k a h)`: a test read through a continuation. -/
@[expose] noncomputable def throughMap (D : Predomain.{0, v} realSource)
    (E : Predomain.{0, w} realSource) :
    Hom (product (exponential D (continuation E)) (exponential E weight)) (exponential D weight) :=
  curry (Hom.comp (evaluate (exponential E weight) weight)
    (pair
      (Hom.comp (evaluate D (continuation E))
        (pair
          (Hom.comp (first (exponential D (continuation E)) (exponential E weight))
            (first (product (exponential D (continuation E)) (exponential E weight)) D))
          (second (product (exponential D (continuation E)) (exponential E weight)) D)))
      (Hom.comp (second (exponential D (continuation E)) (exponential E weight))
        (first (product (exponential D (continuation E)) (exponential E weight)) D))))

theorem throughMap_apply (continuation : Hom D (continuation E)) (test : Hom E weight)
    (point : D.space.Carrier) :
    (throughMap D E (continuation, test)).val.toFun point = read (continuation point) test :=
  rfl

/-- Continuation bind on `J`: `(u, k) ↦ (h ↦ u (a ↦ k a h))`. -/
@[expose] noncomputable def bindMap (D : Predomain.{0, v} realSource)
    (E : Predomain.{0, w} realSource) :
    Hom (product (continuation D) (exponential D (continuation E))) (continuation E) :=
  curry (Hom.comp (evaluate (exponential D weight) weight)
    (pair
      (Hom.comp (first (continuation D) (exponential D (continuation E)))
        (first (product (continuation D) (exponential D (continuation E))) (exponential E weight)))
      (Hom.comp (throughMap D E)
        (pair
          (Hom.comp (second (continuation D) (exponential D (continuation E)))
            (first (product (continuation D) (exponential D (continuation E)))
              (exponential E weight)))
          (second (product (continuation D) (exponential D (continuation E)))
            (exponential E weight))))))

theorem read_bind (point : (continuation D).space.Carrier)
    (continuation : Hom D (continuation E)) (test : Hom E weight) :
    read (bindMap D E (point, continuation)) test =
      read point (throughMap D E (continuation, test)) :=
  rfl

/-- Scaling on `J`: `(c, u) ↦ (h ↦ c · u h)`. -/
@[expose] noncomputable def scaleMap (D : Predomain.{0, v} realSource) :
    Hom (product weight (continuation D)) (continuation D) :=
  curry (Hom.comp weightMul
    (pair
      (Hom.comp (first weight (continuation D))
        (first (product weight (continuation D)) (exponential D weight)))
      (Hom.comp (evaluate (exponential D weight) weight)
        (pair
          (Hom.comp (second weight (continuation D))
            (first (product weight (continuation D)) (exponential D weight)))
          (second (product weight (continuation D)) (exponential D weight))))))

theorem read_scale (factor : ENNReal) (point : (continuation D).space.Carrier)
    (test : Hom D weight) :
    read (scaleMap D (factor, point)) test = ENNReal.mul factor (read point test) :=
  rfl

/-- Postcomposition with the inclusion `T E → J E`. -/
@[expose] noncomputable def postEmbed (D : Predomain.{0, v} realSource)
    (E : Predomain.{0, w} realSource) :
    Hom (exponential D (powerdomain E)) (exponential D (continuation E)) :=
  curry (Hom.comp (embed E) (evaluate D (powerdomain E)))

/-! ### Closure of the operations -/

/-- Expectations of an accepted family of laws are generated: `randomizable`
gives one random randomization with the same expectations. -/
theorem expectation_generated {laws : Carrier → SFinite.Law D.space}
    (accepted : (SFinite.object D.space).Random laws) :
    RandomClosure realSource (continuation D).order (ImageFamily (randomExpectationMap D))
      (fun seed => expectationMap D (laws seed)) := by
  rcases randomizable accepted with ⟨random, randomAccepted, equal⟩
  have same : (fun seed => expectationMap D (laws seed)) =
      fun seed => randomExpectationMap D (random seed) := by
    funext seed
    apply continuation_ext
    intro test
    show expectation (laws seed) test = randomExpectation (random seed) test
    rw [equal seed]
  rw [same]
  exact RandomClosure.generator (ImageFamily.image randomAccepted)

/-- Point masses are generated: each is the expectation of a Dirac law. -/
theorem pure_generated {points : Carrier → D.space.Carrier} (accepted : D.space.Random points) :
    RandomClosure realSource (continuation D).order (ImageFamily (randomExpectationMap D))
        (fun seed => pureMap D (points seed)) := by
  have same : (fun seed => pureMap D (points seed)) =
      fun seed => expectationMap D (SFinite.pure D.space (points seed)) := by
    funext seed
    apply continuation_ext
    intro test
    show test (points seed) = expectation (SFinite.pure D.space (points seed)) test
    rw [expectation_apply, lintegral_pure]
  rw [same]
  exact expectation_generated ((SFinite.unit D.space).map_random accepted)

/-- The bind of an expectation family is generated. The continuation, extended
strictly to the lift, read along the randomization on encoded seeds is generated
(density under lifting), and integrating it against Lebesgue on the second
coordinate keeps it generated (density under real-source exponentials). -/
theorem bind_expectation_generated {continuations : Carrier → Hom D (powerdomain E)}
    (accepted : (exponential D (powerdomain E)).space.Random continuations)
    {random : Carrier → Hom line (lift D)} (randomAccepted : (randomizations D).space.Random random) :
    RandomClosure realSource (continuation E).order (ImageFamily (randomExpectationMap E))
        (fun seed => bindMap D E
          (randomExpectationMap D (random seed), postEmbed D E (continuations seed))) := by
  have firstMeasurable : realSource.Measurable (fun code => (RealPair.decode code).1) :=
    MeasurableMap.comp (Probability.Measure.Space.first_measurable borel borel)
      StandardBorel.RealPair.decode_measurable
  have pointsAccepted : (lift D).space.Random
      (fun code => random (RealPair.decode code).1 (RealPair.decode code).2) :=
    randomAccepted (randomPair := fun code => RealPair.decode code)
      ⟨firstMeasurable,
        MeasurableMap.comp (Probability.Measure.Space.second_measurable borel borel)
          StandardBorel.RealPair.decode_measurable⟩
  have extendedGenerated :
      RandomClosure realSource (continuation E).order (ImageFamily (randomExpectationMap E))
        (fun code =>
          (extendMap D (powerdomain E) (pointed E) (continuations (RealPair.decode code).1,
            random (RealPair.decode code).1 (RealPair.decode code).2)).val) :=
    extendMap_random
      (@Space.reparam _ _ (exponential D (powerdomain E)).space _ _ firstMeasurable @accepted)
      pointsAccepted
  have same : (fun seed => bindMap D E (randomExpectationMap D (random seed),
      postEmbed D E (continuations seed))) =
      integrate pairKernel pairKernelSFinite extendedGenerated := by
    funext seed
    apply continuation_ext
    intro test
    refine Eq.trans ?_ ((read_integrate _ _ extendedGenerated seed test).trans
      (lintegral_pairKernel seed (read_measurable extendedGenerated.image_random test))).symm
    refine (randomExpectation_apply (random seed)
      (throughMap D E (postEmbed D E (continuations seed), test))).trans ?_
    apply lintegral_congr
    intro inner
    rw [StandardBorel.RealPair.decode_encode]
    generalize random seed inner = point
    cases point with
    | inl failed =>
        cases failed
        exact (functional_zero test).symm
    | inr _ => rfl
  rw [same]
  exact integrate_generated extendedGenerated pairKernel pairKernelSFinite

/-- Closure under bind: a generated family bound to a random family of
continuations into `T E` is generated. -/
theorem bind_generated {family : Carrier → (continuation D).space.Carrier}
    (generated : RandomClosure realSource (continuation D).order
      (ImageFamily (randomExpectationMap D)) family)
    {continuations : Carrier → Hom D (powerdomain E)}
    (accepted : (exponential D (powerdomain E)).space.Random continuations) :
    RandomClosure realSource (continuation E).order (ImageFamily (randomExpectationMap E))
        (fun seed => bindMap D E (family seed, postEmbed D E (continuations seed))) :=
  closure (P := exponential D (powerdomain E))
    (Hom.comp (bindMap D E) (pair (second (exponential D (powerdomain E)) (continuation D))
      (Hom.comp (postEmbed D E) (first (exponential D (powerdomain E)) (continuation D)))))
    (fun _ _ parameterAccepted randomAccepted =>
      bind_expectation_generated @parameterAccepted randomAccepted)
    @accepted generated

/-- A Dirac kernel at the parameter reweighted by a measurable factor. -/
noncomputable def scaledDirac {weights : Carrier → ENNReal}
    (measurable : ENNRealMeasurable borel weights) : Kernel borel borel :=
  (Kernel.deterministic (fun seed => seed) (MeasurableMap.identity borel)).withDensity
    (Kernel.IsSFinite.deterministic _ _) (fun input _ => weights input)
    (ENNRealMeasurable.comp measurable (Probability.Measure.Space.first_measurable borel borel))

/-- The reweighted Dirac kernel is s-finite. -/
noncomputable def scaledDiracSFinite {weights : Carrier → ENNReal}
    (measurable : ENNRealMeasurable borel weights) : Kernel.IsSFinite (scaledDirac measurable) :=
  (Kernel.IsSFinite.deterministic _ _).withDensity (fun input _ => weights input)
    (ENNRealMeasurable.comp measurable (Probability.Measure.Space.first_measurable borel borel))

/-- Closure under scaling: scaling a generated family by a measurable weight is
integration against a reweighted Dirac kernel. -/
theorem scale_generated {weights : Carrier → ENNReal} (weightsAccepted : weight.space.Random weights)
    {family : Carrier → (continuation D).space.Carrier}
    (generated : RandomClosure realSource (continuation D).order
      (ImageFamily (randomExpectationMap D)) family) :
    RandomClosure realSource (continuation D).order (ImageFamily (randomExpectationMap D))
        (fun seed => scaleMap D (weights seed, family seed)) := by
  have measurable : ENNRealMeasurable borel weights :=
    ENNRealMeasurable.of_measurableMap weightsAccepted
  have same : (fun seed => scaleMap D (weights seed, family seed)) =
      integrate (scaledDirac measurable) (scaledDiracSFinite measurable) generated := by
    funext seed
    apply continuation_ext
    intro test
    refine Eq.symm ((read_integrate _ _ generated seed test).trans ?_)
    rw [scaledDirac,
      Kernel.lintegral_withDensity _ _ _ seed (read_measurable generated.image_random test),
      Kernel.deterministic_apply,
      lintegral_dirac borel seed
        (ENNRealMeasurable.const_mul (weights seed) (read_measurable generated.image_random test))]
    rfl
  rw [same]
  exact integrate_generated generated _ _

/-! ### The operations on `T` -/

/-- The unit `η : D → T D`, the point mass. -/
@[expose] noncomputable def pure (D : Predomain.{0, v} realSource) : Hom D (powerdomain D) :=
  corestrict (pureMap D) (fun accepted => pure_generated accepted)

/-- Bind `T D × (D ⇒ T E) → T E`. -/
@[expose] noncomputable def bind (D : Predomain.{0, v} realSource)
    (E : Predomain.{0, w} realSource) :
    Hom (product (powerdomain D) (exponential D (powerdomain E))) (powerdomain E) :=
  corestrict
    (Hom.comp (bindMap D E)
      (pair (Hom.comp (embed D) (first (powerdomain D) (exponential D (powerdomain E))))
        (Hom.comp (postEmbed D E) (second (powerdomain D) (exponential D (powerdomain E))))))
    (fun accepted => bind_generated accepted.1 (@And.right _ _ accepted))

/-- Scaling `W × T D → T D`, with `0 · ∞ = 0`. -/
@[expose] noncomputable def scale (D : Predomain.{0, v} realSource) :
    Hom (product weight (powerdomain D)) (powerdomain D) :=
  corestrict
    (Hom.comp (scaleMap D)
      (pair (first weight (powerdomain D)) (Hom.comp (embed D) (second weight (powerdomain D)))))
    (fun accepted => scale_generated accepted.1 accepted.2)

/-- Countable sums `Π_ℕ T D → T D`. -/
@[expose] noncomputable def sum (D : Predomain.{0, v} realSource) :
    Hom (pi (fun _ : Nat => powerdomain D)) (powerdomain D) :=
  corestrict
    (Hom.comp (sumMap D)
      (tuple (fun index => Hom.comp (embed D) (project (fun _ : Nat => powerdomain D) index))))
    (fun accepted => sum_generated (fun index => accepted index))

/-- Binary sums `T D × T D → T D`: the countable sum of the pair and zeros. -/
@[expose] noncomputable def add (D : Predomain.{0, v} realSource) :
    Hom (product (powerdomain D) (powerdomain D)) (powerdomain D) :=
  Hom.comp (sum D) (tuple (fun index =>
    Nat.casesOn (motive := fun _ => Hom (product (powerdomain D) (powerdomain D)) (powerdomain D))
      index (first (powerdomain D) (powerdomain D))
      (fun rest => Nat.casesOn
        (motive := fun _ => Hom (product (powerdomain D) (powerdomain D)) (powerdomain D))
        rest (second (powerdomain D) (powerdomain D))
        (fun _ => Hom.constant _ (powerdomain D) (zero D)))))

/-- Strength `D × T E → T (D × E)`, the bind of `b ↦ η (a, b)`. -/
noncomputable def strength (D : Predomain.{0, v} realSource)
    (E : Predomain.{0, w} realSource) :
    Hom (product D (powerdomain E)) (powerdomain (product D E)) :=
  Hom.comp (bind E (product D E))
    (pair (second D (powerdomain E))
      (Hom.comp (curry (pure (product D E))) (first D (powerdomain E))))

/-- Total mass, the functional at the constant test one. -/
@[expose] noncomputable def mass (D : Predomain.{0, v} realSource) :
    Hom (powerdomain D) weight :=
  Hom.comp (evaluate (exponential D weight) weight)
    (pair (embed D) (Hom.constant (powerdomain D) (exponential D weight)
      (Hom.constant D weight ENNReal.one)))

/-! ### Derived operations -/

/-- The Kleisli extension of a continuation. -/
@[expose] noncomputable def kleisli (continuation : Hom D (powerdomain E)) :
    Hom (powerdomain D) (powerdomain E) :=
  Hom.comp (bind D E)
    (pair (Hom.identity (powerdomain D))
      (Hom.constant (powerdomain D) (exponential D (powerdomain E)) continuation))

/-- The functorial action of `T`. -/
@[expose] noncomputable def map (function : Hom D E) : Hom (powerdomain D) (powerdomain E) :=
  kleisli (Hom.comp (pure E) function)

/-- The test `a ↦ ∫ h d(k a)` read through a continuation. -/
@[expose] noncomputable def throughTest (continuation : Hom D (powerdomain E))
    (test : Hom E weight) : Hom D weight :=
  Hom.comp (evaluate (exponential E weight) weight)
    (pair (Hom.comp (embed E) continuation) (Hom.constant D (exponential E weight) test))

/-- The test `b ↦ h (a, b)` at a fixed first coordinate. -/
@[expose] noncomputable def sectionTest (point : D.space.Carrier)
    (test : Hom (product D E) weight) : Hom E weight :=
  Hom.comp test (pair (Hom.constant E D point) (Hom.identity E))

/-- The countable sum of tests. -/
@[expose] noncomputable def sumTest (tests : Nat → Hom D weight) : Hom D weight :=
  Hom.comp weightSum (tuple tests)

/-- A test scaled by a weight. -/
@[expose] noncomputable def scaleTest (factor : ENNReal) (test : Hom D weight) : Hom D weight :=
  Hom.comp weightMul (pair (Hom.constant D weight factor) test)

/-! ### The equations (6) -/

theorem functional_pure (point : D.space.Carrier) (test : Hom D weight) :
    functional (pure D point) test = test point :=
  rfl

theorem functional_bind (point : (powerdomain D).space.Carrier)
    (continuation : Hom D (powerdomain E)) (test : Hom E weight) :
    functional (bind D E (point, continuation)) test =
      functional point (throughTest continuation test) := by
  show functional point (throughMap D E (postEmbed D E continuation, test)) = _
  exact congrArg (fun current => functional point current) (Hom.ext (fun _ => rfl))

theorem functional_kleisli (continuation : Hom D (powerdomain E))
    (point : (powerdomain D).space.Carrier) (test : Hom E weight) :
    functional (kleisli continuation point) test =
      functional point (throughTest continuation test) :=
  functional_bind point continuation test

theorem functional_map (function : Hom D E) (point : (powerdomain D).space.Carrier)
    (test : Hom E weight) :
    functional (map function point) test = functional point (Hom.comp test function) := by
  refine (functional_kleisli (Hom.comp (pure E) function) point test).trans ?_
  exact congrArg (fun current => functional point current) (Hom.ext (fun _ => rfl))

theorem functional_scale (factor : ENNReal) (point : (powerdomain D).space.Carrier)
    (test : Hom D weight) :
    functional (scale D (factor, point)) test = ENNReal.mul factor (functional point test) :=
  rfl

theorem functional_sum (points : Nat → (powerdomain D).space.Carrier) (test : Hom D weight) :
    functional (sum D points) test = ENNReal.tsum (fun index => functional (points index) test) :=
  rfl

theorem functional_strength (first : D.space.Carrier) (point : (powerdomain E).space.Carrier)
    (test : Hom (product D E) weight) :
    functional (strength D E (first, point)) test = functional point (sectionTest first test) := by
  refine (functional_bind point (curry (pure (product D E)) first) test).trans ?_
  exact congrArg (fun current => functional point current) (Hom.ext (fun _ => rfl))

theorem mass_apply (point : (powerdomain D).space.Carrier) :
    mass D point = functional point (Hom.constant D weight ENNReal.one) :=
  rfl

theorem mass_pure (point : D.space.Carrier) : mass D (pure D point) = ENNReal.one :=
  rfl

theorem mass_zero : mass D (zero D) = ENNReal.zero :=
  functional_zero _

/-- A binary sum of laws integrates each test as the sum of the two integrals. -/
theorem functional_add (left right : (powerdomain D).space.Carrier) (test : Hom D weight) :
    functional (add D (left, right)) test =
      ENNReal.add (functional left test) (functional right test) := by
  refine (congrArg ENNReal.tsum (funext (fun index => ?_))).trans
    (ENNReal.tsum_pair (functional left test) (functional right test))
  match index with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => exact functional_zero test

/-- Pushing a point forward keeps its mass. -/
theorem mass_map (function : Hom D E) (point : (powerdomain D).space.Carrier) :
    mass E (map function point) = mass D point :=
  (mass_apply (map function point)).trans
    ((functional_map function point (Hom.constant E weight ENNReal.one)).trans
      ((congrArg (functional point) (Hom.ext (fun _ => rfl) :
        Hom.comp (Hom.constant E weight ENNReal.one) function =
          Hom.constant D weight ENNReal.one)).trans (mass_apply point).symm))

/-- Scaling multiplies mass. -/
theorem mass_scale (factor : ENNReal) (point : (powerdomain D).space.Carrier) :
    mass D (scale D (factor, point)) = ENNReal.mul factor (mass D point) :=
  rfl

theorem pointed_bottom : (pointed D).bottom = zero D :=
  rfl

/-! ### Countable linearity in the test -/

/-- Points of `T D` integrate countable sums of tests term by term. -/
theorem functional_sumTest (point : (powerdomain D).space.Carrier) (tests : Nat → Hom D weight) :
    functional point (sumTest tests) =
      ENNReal.tsum (fun index => functional point (tests index)) := by
  refine induction (fun point => functional point (sumTest tests) =
      ENNReal.tsum (fun index => functional point (tests index))) ?_ ?_ point
  · intro random
    refine (functional_generate random (sumTest tests)).trans ?_
    have pointwise : ∀ seed, extend weightPointed (sumTest tests) (random.val.toFun seed) =
        ENNReal.tsum (fun index => extend weightPointed (tests index) (random.val.toFun seed)) := by
      intro seed
      cases random.val.toFun seed with
      | inl _ => exact ENNReal.tsum_zero.symm
      | inr _ => rfl
    refine (lintegral_congr volume pointwise).trans ?_
    refine (lintegral_tsum volume _ (fun index => along_measurable random (tests index))).trans ?_
    exact congrArg ENNReal.tsum (funext (fun index => (functional_generate random (tests index)).symm))
  · intro chain increasing previous
    rw [functional_sup]
    refine (congrArg ENNReal.iSup (funext previous)).trans ?_
    refine (ENNReal.tsum_iSup (fun stage index => functional (chain stage) (tests index))
      (fun stage index => increasing stage (stage + 1) (Nat.le_succ stage) (tests index))).symm.trans ?_
    exact congrArg ENNReal.tsum (funext (fun index => (functional_sup chain increasing (tests index)).symm))

/-- Points of `T D` commute with scaling of tests. -/
theorem functional_scaleTest (point : (powerdomain D).space.Carrier) (factor : ENNReal)
    (test : Hom D weight) :
    functional point (scaleTest factor test) = ENNReal.mul factor (functional point test) := by
  refine induction (fun point => functional point (scaleTest factor test) =
      ENNReal.mul factor (functional point test)) ?_ ?_ point
  · intro random
    refine (functional_generate random (scaleTest factor test)).trans ?_
    have pointwise : ∀ seed, extend weightPointed (scaleTest factor test) (random.val.toFun seed) =
        ENNReal.mul factor (extend weightPointed test (random.val.toFun seed)) := by
      intro seed
      cases random.val.toFun seed with
      | inl _ => exact (ENNReal.mul_zero factor).symm
      | inr _ => rfl
    refine (lintegral_congr volume pointwise).trans ?_
    refine (lintegral_smul volume factor (along_measurable random test)).trans ?_
    exact congrArg (ENNReal.mul factor) (functional_generate random test).symm
  · intro chain increasing previous
    rw [functional_sup, functional_sup, ENNReal.mul_iSup]
    exact congrArg ENNReal.iSup (funext previous)

/-- A constant test integrates to the constant times the mass. -/
theorem functional_constant (point : (powerdomain D).space.Carrier) (value : ENNReal) :
    functional point (Hom.constant D weight value) = ENNReal.mul value (mass D point) := by
  have same : Hom.constant D weight value = scaleTest value (Hom.constant D weight ENNReal.one) :=
    Hom.ext (fun _ => (ENNReal.mul_one value).symm)
  rw [same, functional_scaleTest, mass_apply]

/-- Points of `T D` integrate a binary sum of tests as the sum of the two
integrals. -/
theorem functional_weightAdd (point : (powerdomain D).space.Carrier) (left right : Hom D weight) :
    functional point (Hom.comp weightAdd (pair left right)) =
      ENNReal.add (functional point left) (functional point right) := by
  let tests : Nat → Hom D weight := fun index =>
    Nat.casesOn (motive := fun _ => Hom D weight) index left
      (fun rest => Nat.casesOn (motive := fun _ => Hom D weight) rest right
        (fun _ => Hom.constant D weight ENNReal.zero))
  have same : Hom.comp weightAdd (pair left right) = sumTest tests :=
    Hom.ext (fun value => ((congrArg ENNReal.tsum (funext (fun index => by
      match index with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => rfl))).trans (ENNReal.tsum_pair (left value) (right value))).symm)
  rw [same, functional_sumTest]
  refine (congrArg ENNReal.tsum (funext (fun index => ?_))).trans
    (ENNReal.tsum_pair (functional point left) (functional point right))
  match index with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => exact (functional_constant point ENNReal.zero).trans (ENNReal.zero_mul _)

end

end Probability.QuasiBorel.Domain.Powerdomain
