module

public import Probability.QuasiBorel.Domain.Powerdomain.Generated
public import Probability.Measure.Kernel.Composition
public import Probability.Measure.Kernel.Density
public import Probability.Measure.Kernel.Measurable
public import Probability.Measure.Kernel.Product.Basic
public import Probability.Measure.StandardBorel.Pair
public import Probability.QuasiBorel.Measurable.Family

/-!
# Closure of the generated powerdomain under continuous operations

An operation on `J D` restricts to `T D` once it sends generated families to
generated families. This module proves that from the operation's action on
expectations of randomizations alone. The proof is the concrete form of the
dense-image factorization of `E : R D → J D` in Vákár, Kammar and Staton:
randomizations are dense in `T D`, and the dense maps it needs survive
products with a random parameter, integration against s-finite kernels on the
real line, and lifting.

`closure` is density under products: a continuous operation `P × J D → J E`
that sends every pair of a random parameter and an expectation family into
generated families sends every generated family there. Its induction carries
an arbitrary measurable reparameterization, which is what lets the
reparameterization and countable-assembly cases go through.

`corestrict` turns a continuous map into `J E` whose random families are
generated into a continuous map into `T E`.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Powerdomain

public section

open Probability.Domain
open Probability.Measure hiding Space
open Probability.Measure.Real (borel Carrier volume volumeSFinite)
open Probability.Measure.StandardBorel (RealPair.encode RealPair.decode)
open Probability.Real (ENNReal)
open Probability.QuasiBorel.SFinite (realSource weightSpace)
open Probability.QuasiBorel.Domain.Predomain
open Probability.QuasiBorel.Domain.Factorization

universe v w y

variable {D : Predomain.{0, v} realSource} {E : Predomain.{0, w} realSource}

/-! ### Reading functionals -/

/-- A functional of `J D` read at a test. -/
@[expose] def read (point : (continuation D).space.Carrier) (test : Hom D weight) : ENNReal :=
  point.val.toFun test

theorem continuation_ext {left right : (continuation D).space.Carrier}
    (equal : ∀ test, read left test = read right test) : left = right :=
  Hom.ext equal

theorem read_sup (chain : Nat → (continuation D).space.Carrier)
    (increasing : (continuation D).order.Chain chain) (test : Hom D weight) :
    read ((continuation D).order.sup chain increasing) test =
      ENNReal.iSup (fun index => read (chain index) test) :=
  rfl

theorem read_le {left right : (continuation D).space.Carrier}
    (below : (continuation D).order.le left right) (test : Hom D weight) :
    ENNReal.le (read left test) (read right test) :=
  below test

theorem read_expectation (random : Hom line (lift D)) (test : Hom D weight) :
    read (randomExpectationMap D random) test =
      lintegral volume (fun seed => extend weightPointed test (random seed)) :=
  randomExpectation_apply random test

/-- A random family of functionals is measurable at each fixed test. -/
theorem read_measurable {family : Carrier → (continuation D).space.Carrier}
    (accepted : (continuation D).space.Random family) (test : Hom D weight) :
    ENNRealMeasurable borel (fun seed => read (family seed) test) :=
  ENNRealMeasurable.of_measurableMap
    (accepted (randomPair := fun seed => (seed, test))
      ⟨realSource.identity, (exponential D weight).space.constant test⟩)

/-! ### Density under products -/

/-- A continuous map of a pair preserves suprema in its second argument. -/
theorem second_sup {P : Predomain.{0, y} realSource} {X : Predomain.{0, v} realSource}
    {Y : Predomain.{0, w} realSource} (operation : Hom (product P X) Y)
    (first : P.space.Carrier) (chain : Nat → X.space.Carrier) (increasing : X.order.Chain chain) :
    operation (first, X.order.sup chain increasing) =
      Y.order.sup (fun index => operation (first, chain index))
        (fun before after order =>
          operation.property.monotone ⟨P.order.refl first, increasing before after order⟩) := by
  have preserved := operation.property.preserves (fun index => (first, chain index))
    (fun before after order => ⟨P.order.refl first, increasing before after order⟩)
  simpa only [product, CPO.product, P.order.sup_const] using preserved

/-- Density under products with a random parameter: a continuous operation
that sends every random parameter and expectation family into generated
families sends every generated family there. -/
theorem closure {P : Predomain.{0, y} realSource}
    (operation : Hom (product P (continuation D)) (continuation E))
    (base : ∀ (parameter : Carrier → P.space.Carrier) (random : Carrier → Hom line (lift D)),
      P.space.Random parameter → (randomizations D).space.Random random →
      RandomClosure realSource (continuation E).order (ImageFamily (randomExpectationMap E))
        (fun seed => operation (parameter seed, randomExpectationMap D (random seed))))
    {parameter : Carrier → P.space.Carrier} {family : Carrier → (continuation D).space.Carrier}
    (accepted : P.space.Random parameter)
    (generated : RandomClosure realSource (continuation D).order
      (ImageFamily (randomExpectationMap D)) family) :
    RandomClosure realSource (continuation E).order (ImageFamily (randomExpectationMap E))
        (fun seed => operation (parameter seed, family seed)) := by
  have supremum : ∀ (parameter : Carrier → P.space.Carrier)
      (chain : Nat → Carrier → (continuation D).space.Carrier)
      (increasing : ∀ seed, (continuation D).order.Chain (fun index => chain index seed)),
      (∀ index,
        RandomClosure realSource (continuation E).order (ImageFamily (randomExpectationMap E))
          (fun seed => operation (parameter seed, chain index seed))) →
      RandomClosure realSource (continuation E).order (ImageFamily (randomExpectationMap E))
        (fun seed => operation (parameter seed,
        (continuation D).order.sup (fun index => chain index seed) (increasing seed))) := by
    intro parameter chain increasing previous
    have equal : (fun seed => operation (parameter seed,
        (continuation D).order.sup (fun index => chain index seed) (increasing seed))) =
        fun seed => (continuation E).order.sup
          (fun index => operation (parameter seed, chain index seed))
          (fun before after order => operation.property.monotone
            ⟨P.order.refl (parameter seed), increasing seed before after order⟩) :=
      funext (fun seed => second_sup operation (parameter seed) _ (increasing seed))
    rw [equal]
    exact RandomClosure.sup _ previous
  suffices key : ∀ (reparam : Carrier → Carrier), realSource.Measurable reparam →
      ∀ parameter : Carrier → P.space.Carrier, P.space.Random parameter →
      RandomClosure realSource (continuation E).order (ImageFamily (randomExpectationMap E))
        (fun seed => operation (parameter seed, family (reparam seed))) from
    key (fun seed => seed) realSource.identity parameter accepted
  clear accepted parameter
  induction generated with
  | generator generated =>
      cases generated with
      | @image random randomAccepted =>
          intro reparam measurable parameter parameterAccepted
          exact base parameter (fun seed => random (reparam seed)) parameterAccepted
            ((randomizations D).space.reparam measurable randomAccepted)
  | @reparam inner _ innerMeasurable _ previous =>
      intro reparam measurable parameter parameterAccepted
      exact previous (fun seed => inner (reparam seed))
        (realSource.comp measurable innerMeasurable) parameter parameterAccepted
  | @piecewise partition branches partitionMeasurable _ previous =>
      intro reparam measurable parameter parameterAccepted
      exact RandomClosure.piecewise
        (branches := fun index seed => operation (parameter seed, branches index (reparam seed)))
        (realSource.partition_reparam partitionMeasurable measurable)
        (fun index => previous index reparam measurable parameter parameterAccepted)
  | @sup chain increasing _ previous =>
      intro reparam measurable parameter parameterAccepted
      exact supremum parameter (fun index seed => chain index (reparam seed))
        (fun seed => increasing (reparam seed))
        (fun index => previous index reparam measurable parameter parameterAccepted)

/-! ### Corestriction -/

/-- A continuous map into `J E` whose random families are generated, as a
continuous map into `T E`. -/
@[expose] noncomputable def corestrict {X : Predomain.{0, y} realSource}
    (function : Hom X (continuation E))
    (generated : ∀ {family : Carrier → X.space.Carrier}, X.space.Random family →
      RandomClosure realSource (continuation E).order (ImageFamily (randomExpectationMap E))
        (fun seed => function (family seed))) :
    Hom X (powerdomain E) :=
  ⟨{ toFun := fun point => ⟨function point,
       (generated (X.space.constant point)).image_point Probability.Real.Construction.Dedekind.zero⟩
     map_random := fun accepted => generated accepted },
   { monotone := fun below => function.property.monotone below
     preserves := fun chain increasing =>
       Subtype.ext (function.property.preserves chain increasing) }⟩

theorem embed_corestrict {X : Predomain.{0, y} realSource} (function : Hom X (continuation E))
    (generated : ∀ {family : Carrier → X.space.Carrier}, X.space.Random family →
      RandomClosure realSource (continuation E).order (ImageFamily (randomExpectationMap E))
        (fun seed => function (family seed))) :
    Hom.comp (embed E) (corestrict function generated) = function :=
  Hom.ext (fun _ => rfl)

/-- The factorization diagonal is unique: `embed` is a monomorphism. -/
theorem corestrict_unique {X : Predomain.{0, y} realSource} (function : Hom X (continuation E))
    (generated : ∀ {family : Carrier → X.space.Carrier}, X.space.Random family →
      RandomClosure realSource (continuation E).order (ImageFamily (randomExpectationMap E))
        (fun seed => function (family seed)))
    (lift : Hom X (powerdomain E)) (equal : Hom.comp (embed E) lift = function) :
    lift = corestrict function generated :=
  Hom.ext (fun point => Subtype.ext
    (congrArg (fun current : Hom X (continuation E) => current point) equal))

theorem functional_corestrict {X : Predomain.{0, y} realSource}
    (function : Hom X (continuation E))
    (generated : ∀ {family : Carrier → X.space.Carrier}, X.space.Random family →
      RandomClosure realSource (continuation E).order (ImageFamily (randomExpectationMap E))
        (fun seed => function (family seed)))
    (point : X.space.Carrier) (test : Hom E weight) :
    functional (corestrict function generated point) test = read (function point) test :=
  rfl

/-! ### Arithmetic on `J D` -/

/-- Pointwise addition of functionals. -/
@[expose] noncomputable def addMap (D : Predomain.{0, v} realSource) :
    Hom (product (continuation D) (continuation D)) (continuation D) :=
  curry (Hom.comp weightAdd (pair
    (Hom.comp (evaluate (exponential D weight) weight)
      (pair (Hom.comp (first (continuation D) (continuation D))
          (first (product (continuation D) (continuation D)) (exponential D weight)))
        (second (product (continuation D) (continuation D)) (exponential D weight))))
    (Hom.comp (evaluate (exponential D weight) weight)
      (pair (Hom.comp (second (continuation D) (continuation D))
          (first (product (continuation D) (continuation D)) (exponential D weight)))
        (second (product (continuation D) (continuation D)) (exponential D weight))))))

theorem read_add (left right : (continuation D).space.Carrier) (test : Hom D weight) :
    read (addMap D (left, right)) test = ENNReal.add (read left test) (read right test) :=
  rfl

/-- Pointwise countable sums of functionals. -/
@[expose] noncomputable def sumMap (D : Predomain.{0, v} realSource) :
    Hom (pi (fun _ : Nat => continuation D)) (continuation D) :=
  curry (Hom.comp weightSum (tuple (fun index =>
    Hom.comp (evaluate (exponential D weight) weight)
      (pair (Hom.comp (project (fun _ : Nat => continuation D) index)
          (first (pi (fun _ : Nat => continuation D)) (exponential D weight)))
        (second (pi (fun _ : Nat => continuation D)) (exponential D weight))))))

theorem read_sum (values : Nat → (continuation D).space.Carrier) (test : Hom D weight) :
    read (sumMap D values) test = ENNReal.tsum (fun index => read (values index) test) :=
  rfl

/-! ### The raw splitter

Every operation below reduces at the level of randomizations to one fact: a
randomization family run on the partial Lebesgue randomizer of an s-finite
kernel has, as its expectation, the kernel integral of the family's
expectations. No representative is selected per parameter; the randomizer is
built from the kernel itself. -/

/-- Lebesgue volume on the second coordinate at each first coordinate, encoded
into the line. -/
noncomputable def pairKernel : Kernel borel borel :=
  (Kernel.attach (Kernel.const borel volume) (Kernel.IsSFinite.const borel volumeSFinite)).map
    RealPair.encode StandardBorel.RealPair.encode_measurable

/-- The encoded Lebesgue kernel is s-finite. -/
noncomputable def pairKernelSFinite : Kernel.IsSFinite pairKernel :=
  (Kernel.IsSFinite.attach (Kernel.IsSFinite.const borel volumeSFinite)).map
    RealPair.encode StandardBorel.RealPair.encode_measurable

theorem lintegral_pairKernel (point : Carrier) {function : Carrier → ENNReal}
    (measurable : ENNRealMeasurable borel function) :
    lintegral (pairKernel point) function =
      lintegral volume (fun seed => function (RealPair.encode (point, seed))) := by
  rw [pairKernel, Kernel.map_apply,
    lintegral_map _ RealPair.encode StandardBorel.RealPair.encode_measurable measurable,
    Kernel.attach_apply,
    lintegral_map _ _ (Kernel.pair_left_measurable point)
      (ENNRealMeasurable.comp measurable StandardBorel.RealPair.encode_measurable),
    Kernel.const_apply]

/-- A generator into the lift run on the partial randomizer of an s-finite
kernel: its expectation integrates the generator's zero-extended tests against
the kernel. -/
theorem randomizable_kernel (kernel : Kernel borel borel) (sfinite : Kernel.IsSFinite kernel)
    {generator : Carrier → (lift D).space.Carrier} (accepted : (lift D).space.Random generator) :
    ∃ random : Carrier → Hom line (lift D), (randomizations D).space.Random random ∧
      ∀ seed (test : Hom D weight), randomExpectation (random seed) test =
        lintegral (kernel seed) (fun code => extend weightPointed test (generator code)) := by
  let presentation : Carrier → SFinite.Presentation D.space := fun seed =>
    { random := generator, accepted := accepted, sourceMeasure := kernel seed,
      sfinite := sfinite.measure seed }
  let family : SFinite.Family D.space (fun seed => (presentation seed).toLaw) :=
    { random := generator, accepted := accepted, kernel := kernel, sfinite := sfinite,
      law := fun _ => rfl }
  rcases randomizable ⟨family⟩ with ⟨random, randomAccepted, equal⟩
  refine ⟨random, randomAccepted, fun seed test => ?_⟩
  have measurable : MeasurableMap borel (lift D).space.toMeasurable generator :=
    Space.random_measurable accepted
  have extended : ENNRealMeasurable (lift D).space.toMeasurable (extend weightPointed test) :=
    SFinite.weight_measurable (extend weightPointed test).val
  have zeroOutside : ∀ point : (lift D).space.Carrier, ¬Set.range Sum.inr point →
      extend weightPointed test point = ENNReal.zero := by
    intro point outside
    cases point with
    | inl _ => rfl
    | inr value => exact False.elim (outside ⟨value, rfl⟩)
  rw [equal seed, expectation_apply]
  calc lintegral ((presentation seed).toLaw).val test.val
      = lintegral (((kernel seed).map generator measurable).comap
          (Space.inrEmbedding (Space.terminal realSource) D.space)) (fun point => test point) :=
        rfl
    _ = lintegral ((kernel seed).map generator measurable) (extend weightPointed test) :=
        lintegral_comap_of_zero_outside _ _ extended zeroOutside
    _ = lintegral (kernel seed) (fun code => extend weightPointed test (generator code)) :=
        lintegral_map (kernel seed) generator measurable extended

/-- The raw splitter: integrating a randomization family's expectations against
an s-finite kernel gives the expectations of one randomization family. -/
theorem rawIntegration (kernel : Kernel borel borel) (sfinite : Kernel.IsSFinite kernel)
    {random : Carrier → Hom line (lift D)} (accepted : (randomizations D).space.Random random) :
    ∃ integrated : Carrier → Hom line (lift D),
      (randomizations D).space.Random integrated ∧
      ∀ seed (test : Hom D weight), randomExpectation (integrated seed) test =
        lintegral (kernel seed) (fun point => randomExpectation (random point) test) := by
  have generatorAccepted : (lift D).space.Random
      (fun code => random (RealPair.decode code).1 (RealPair.decode code).2) :=
    accepted (randomPair := fun code => RealPair.decode code)
      ⟨MeasurableMap.comp (Probability.Measure.Space.first_measurable borel borel)
          StandardBorel.RealPair.decode_measurable,
        MeasurableMap.comp (Probability.Measure.Space.second_measurable borel borel)
          StandardBorel.RealPair.decode_measurable⟩
  rcases randomizable_kernel (kernel.comp pairKernel) (sfinite.comp pairKernelSFinite)
      generatorAccepted with ⟨integrated, integratedAccepted, equal⟩
  refine ⟨integrated, integratedAccepted, fun seed test => ?_⟩
  have extended : ENNRealMeasurable borel (fun code =>
      extend weightPointed test (random (RealPair.decode code).1 (RealPair.decode code).2)) :=
    ENNRealMeasurable.of_measurableMap ((extend weightPointed test).val.map_random generatorAccepted)
  rw [equal seed test, Kernel.lintegral_comp kernel pairKernel seed extended]
  apply lintegral_congr
  intro point
  rw [lintegral_pairKernel point extended, randomExpectation_apply]
  apply lintegral_congr
  intro inner
  rw [StandardBorel.RealPair.decode_encode]

/-- Raw countable sums of randomization families. -/
theorem rawSum {randoms : Nat → Carrier → Hom line (lift D)}
    (accepted : ∀ index, (randomizations D).space.Random (randoms index)) :
    ∃ summed : Carrier → Hom line (lift D), (randomizations D).space.Random summed ∧
      ∀ seed (test : Hom D weight), randomExpectation (summed seed) test =
        ENNReal.tsum (fun index => randomExpectation (randoms index seed) test) := by
  have sfinite : Kernel.IsSFinite (Kernel.sum (fun index =>
      Kernel.deterministic (RandomFamily.select index) (RandomFamily.select_measurable index))) :=
    Kernel.IsSFinite.sum _ (fun index => Kernel.IsSFinite.deterministic
      (RandomFamily.select index) (RandomFamily.select_measurable index))
  have joined : (randomizations D).space.Random (RandomFamily.join randoms) :=
    RandomFamily.join_random (space := (randomizations D).space) accepted
  rcases rawIntegration _ sfinite joined with ⟨summed, summedAccepted, equal⟩
  refine ⟨summed, summedAccepted, fun seed test => ?_⟩
  rw [equal seed test, Kernel.sum_apply, lintegral_sum_measure]
  apply congrArg ENNReal.tsum
  funext index
  have measurable : ENNRealMeasurable borel
      (fun point => randomExpectation (RandomFamily.join randoms point) test) :=
    read_measurable ((randomExpectationMap D).val.map_random joined) test
  rw [Kernel.deterministic_apply]
  exact (lintegral_dirac borel _ measurable).trans
    (congrArg (fun random => randomExpectation random test)
      (RandomFamily.join_select randoms index seed))

/-- Two randomization families padded by failure into a sequence. -/
noncomputable def pairRandoms (left right : Carrier → Hom line (lift D)) :
    Nat → Carrier → Hom line (lift D)
  | 0 => left
  | 1 => right
  | _ + 2 => fun _ => failing D

/-- Raw binary sums of randomization families. -/
theorem rawAdd {left right : Carrier → Hom line (lift D)}
    (leftAccepted : (randomizations D).space.Random left)
    (rightAccepted : (randomizations D).space.Random right) :
    ∃ summed : Carrier → Hom line (lift D), (randomizations D).space.Random summed ∧
      ∀ seed (test : Hom D weight), randomExpectation (summed seed) test =
        ENNReal.add (randomExpectation (left seed) test) (randomExpectation (right seed) test) := by
  have accepted : ∀ index, (randomizations D).space.Random (pairRandoms left right index) := by
    intro index
    match index with
    | 0 => exact @leftAccepted
    | 1 => exact @rightAccepted
    | _ + 2 => exact @Space.constant _ _ (randomizations D).space (failing D)
  rcases rawSum accepted with ⟨summed, summedAccepted, equal⟩
  refine ⟨summed, summedAccepted, fun seed test => ?_⟩
  rw [equal seed test, ← ENNReal.tsum_pair]
  apply congrArg ENNReal.tsum
  funext index
  match index with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => exact randomExpectation_failing test

/-! ### Density under countable sums -/

/-- An expectation family added to a generated family is generated. -/
theorem add_expectation_generated {random : Carrier → Hom line (lift D)}
    (accepted : (randomizations D).space.Random random)
    {family : Carrier → (continuation D).space.Carrier}
    (generated : RandomClosure realSource (continuation D).order
      (ImageFamily (randomExpectationMap D)) family) :
    RandomClosure realSource (continuation D).order (ImageFamily (randomExpectationMap D))
        (fun seed => addMap D (family seed, randomExpectationMap D (random seed))) :=
  closure (P := randomizations D)
    (Hom.comp (addMap D) (pair (second (randomizations D) (continuation D))
      (Hom.comp (randomExpectationMap D) (first (randomizations D) (continuation D)))))
    (fun parameter base parameterAccepted baseAccepted => by
      rcases rawAdd baseAccepted parameterAccepted with ⟨summed, summedAccepted, equal⟩
      have same : (fun seed => addMap D (randomExpectationMap D (base seed),
          randomExpectationMap D (parameter seed))) =
          fun seed => randomExpectationMap D (summed seed) :=
        funext (fun seed => continuation_ext (fun test => (equal seed test).symm))
      show RandomClosure realSource (continuation D).order (ImageFamily (randomExpectationMap D))
        (fun seed => addMap D (randomExpectationMap D (base seed),
        randomExpectationMap D (parameter seed)))
      rw [same]
      exact RandomClosure.generator (ImageFamily.image summedAccepted))
    accepted generated

/-- Generated families are closed under binary sums. -/
theorem add_generated {left right : Carrier → (continuation D).space.Carrier}
    (leftGenerated : RandomClosure realSource (continuation D).order
      (ImageFamily (randomExpectationMap D)) left)
    (rightGenerated : RandomClosure realSource (continuation D).order
      (ImageFamily (randomExpectationMap D)) right) :
    RandomClosure realSource (continuation D).order (ImageFamily (randomExpectationMap D))
        (fun seed => addMap D (left seed, right seed)) :=
  closure (P := powerdomain D)
    (Hom.comp (addMap D) (pair (Hom.comp (embed D) (first (powerdomain D) (continuation D)))
      (second (powerdomain D) (continuation D))))
    (fun _ _ parameterAccepted randomAccepted =>
      add_expectation_generated randomAccepted parameterAccepted)
    (parameter := fun seed => ⟨left seed, leftGenerated.image_point seed⟩)
    leftGenerated rightGenerated

/-- Finite partial sums of a sequence of functionals. -/
noncomputable def partialSumPoint (values : Nat → (continuation D).space.Carrier) :
    Nat → (continuation D).space.Carrier
  | 0 => (zero D).val
  | count + 1 => addMap D (partialSumPoint values count, values count)

theorem read_partialSumPoint (values : Nat → (continuation D).space.Carrier)
    (test : Hom D weight) (count : Nat) :
    read (partialSumPoint values count) test =
      ENNReal.partialSum (fun index => read (values index) test) count := by
  induction count with
  | zero => exact functional_zero test
  | succ count previous =>
      show ENNReal.add (read (partialSumPoint values count) test) (read (values count) test) = _
      rw [previous]
      rfl

/-- Density under countable sums: generated families are closed under
countable sums, as suprema of finite partial sums. -/
theorem sum_generated {families : Nat → Carrier → (continuation D).space.Carrier}
    (generated : ∀ index,
      RandomClosure realSource (continuation D).order (ImageFamily (randomExpectationMap D))
        (families index)) :
    RandomClosure realSource (continuation D).order (ImageFamily (randomExpectationMap D))
        (fun seed => sumMap D (fun index => families index seed)) := by
  have partials : ∀ count,
      RandomClosure realSource (continuation D).order (ImageFamily (randomExpectationMap D))
      (fun seed => partialSumPoint (fun index => families index seed) count) := by
    intro count
    induction count with
    | zero => exact PointClosure.constant_closure (zero D).property
    | succ count previous => exact add_generated previous (generated count)
  have increasing : ∀ seed, (continuation D).order.Chain
      (fun count => partialSumPoint (fun index => families index seed) count) := by
    intro seed before after order test
    exact (congr (congrArg ENNReal.le (read_partialSumPoint _ test before))
      (read_partialSumPoint _ test after)).mpr (ENNReal.partialSum_monotone _ order)
  have equal : (fun seed => sumMap D (fun index => families index seed)) = fun seed =>
      (continuation D).order.sup
        (fun count => partialSumPoint (fun index => families index seed) count)
        (increasing seed) := by
    funext seed
    apply continuation_ext
    intro test
    show ENNReal.tsum (fun index => read (families index seed) test) =
      ENNReal.iSup (fun count => read (partialSumPoint (fun index => families index seed) count) test)
    exact congrArg ENNReal.iSup
      (funext (fun count => (read_partialSumPoint _ test count).symm))
  rw [equal]
  exact RandomClosure.sup _ partials

/-! ### Density under real-source exponentials -/

/-- A random family of functionals read at a random family of tests is jointly
measurable in the test parameter and the functional parameter. -/
theorem read_measurable_joint {family : Carrier → (continuation D).space.Carrier}
    (accepted : (continuation D).space.Random family) {tests : Carrier → Hom D weight}
    (testsAccepted : (exponential D weight).space.Random tests) :
    ENNRealMeasurable (Probability.Measure.Space.product borel borel)
      (fun pair => read (family pair.2) (tests pair.1)) := by
  have coded : ENNRealMeasurable borel (fun code =>
      read (family (RealPair.decode code).2) (tests (RealPair.decode code).1)) :=
    ENNRealMeasurable.of_measurableMap
      (accepted (randomPair := fun code =>
          ((RealPair.decode code).2, tests (RealPair.decode code).1))
        ⟨MeasurableMap.comp (Probability.Measure.Space.second_measurable borel borel)
            StandardBorel.RealPair.decode_measurable,
          (exponential D weight).space.reparam
            (MeasurableMap.comp (Probability.Measure.Space.first_measurable borel borel)
              StandardBorel.RealPair.decode_measurable)
            testsAccepted⟩)
  have encoded := ENNRealMeasurable.comp coded StandardBorel.RealPair.encode_measurable
  have equal : (fun pair : Carrier × Carrier =>
      read (family (RealPair.decode (RealPair.encode pair)).2)
        (tests (RealPair.decode (RealPair.encode pair)).1)) =
      fun pair => read (family pair.2) (tests pair.1) :=
    funext (fun pair => by rw [StandardBorel.RealPair.decode_encode])
  rw [← equal]
  exact encoded

/-- Integrating a generated family of functionals against an s-finite kernel
on the line, test by test. -/
@[expose] noncomputable def integrate (kernel : Kernel borel borel)
    (sfinite : Kernel.IsSFinite kernel) {family : Carrier → (continuation D).space.Carrier}
    (generated : RandomClosure realSource (continuation D).order
      (ImageFamily (randomExpectationMap D)) family) (seed : Carrier) :
    (continuation D).space.Carrier :=
  ⟨{ toFun := fun test => lintegral (kernel seed) (fun point => read (family point) test)
     map_random := fun testsAccepted => (Kernel.lintegral_measurable_joint
       (Kernel.const borel (kernel seed)) (Kernel.IsSFinite.const borel (sfinite.measure seed))
       (read_measurable_joint generated.image_random testsAccepted)).measurableMap },
   { monotone := fun below => lintegral_mono (kernel seed)
       (fun point => (family point).property.monotone below)
     preserves := fun tests increasing => by
       have pointwise : ∀ point,
           read (family point) ((exponential D weight).order.sup tests increasing) =
             ENNReal.iSup (fun index => read (family point) (tests index)) :=
         fun point => (family point).property.preserves tests increasing
       refine (lintegral_congr (kernel seed) pointwise).trans ?_
       exact lintegral_iSup (kernel seed) (fun index point => read (family point) (tests index))
         (fun index => read_measurable generated.image_random (tests index))
         (fun stage point => (family point).property.monotone
           (increasing stage (stage + 1) (Nat.le_succ stage))) }⟩

theorem read_integrate (kernel : Kernel borel borel) (sfinite : Kernel.IsSFinite kernel)
    {family : Carrier → (continuation D).space.Carrier}
    (generated : RandomClosure realSource (continuation D).order
      (ImageFamily (randomExpectationMap D)) family)
    (seed : Carrier) (test : Hom D weight) :
    read (integrate kernel sfinite generated seed) test =
      lintegral (kernel seed) (fun point => read (family point) test) :=
  rfl

/-- Integrating expectation families is the raw splitter. -/
theorem integrate_expectation (kernel : Kernel borel borel) (sfinite : Kernel.IsSFinite kernel)
    {random : Carrier → Hom line (lift D)} (randomAccepted : (randomizations D).space.Random random) :
    RandomClosure realSource (continuation D).order (ImageFamily (randomExpectationMap D))
        (integrate kernel sfinite
          (RandomClosure.generator (ImageFamily.image randomAccepted))) := by
  rcases rawIntegration kernel sfinite randomAccepted with ⟨integrated, integratedAccepted, equal⟩
  have same :
      integrate kernel sfinite (RandomClosure.generator (ImageFamily.image randomAccepted)) =
      fun seed => randomExpectationMap D (integrated seed) :=
    funext (fun seed => continuation_ext (fun test => (equal seed test).symm))
  rw [same]
  exact RandomClosure.generator (ImageFamily.image integratedAccepted)

/-- Integration commutes with suprema of chains of families, by monotone
convergence. -/
theorem integrate_sup (kernel : Kernel borel borel) (sfinite : Kernel.IsSFinite kernel)
    {chain : Nat → Carrier → (continuation D).space.Carrier}
    (increasing : ∀ seed, (continuation D).order.Chain (fun index => chain index seed))
    (chainGenerated : ∀ index,
      RandomClosure realSource (continuation D).order (ImageFamily (randomExpectationMap D))
        (chain index))
    (previous : ∀ index,
      RandomClosure realSource (continuation D).order (ImageFamily (randomExpectationMap D))
        (integrate kernel sfinite (chainGenerated index))) :
    RandomClosure realSource (continuation D).order (ImageFamily (randomExpectationMap D))
        (integrate kernel sfinite (RandomClosure.sup increasing chainGenerated)) := by
  have increasingIntegrals : ∀ seed, (continuation D).order.Chain
      (fun index => integrate kernel sfinite (chainGenerated index) seed) :=
    fun seed before after order test => lintegral_mono (kernel seed)
      (fun point => increasing point before after order test)
  have equal : integrate kernel sfinite (RandomClosure.sup increasing chainGenerated) =
      fun seed => (continuation D).order.sup
        (fun index => integrate kernel sfinite (chainGenerated index) seed)
        (increasingIntegrals seed) := by
    funext seed
    apply continuation_ext
    intro test
    show lintegral (kernel seed)
        (fun point => ENNReal.iSup (fun index => read (chain index point) test)) =
      ENNReal.iSup (fun index => lintegral (kernel seed) (fun point => read (chain index point) test))
    exact lintegral_iSup (kernel seed) (fun index point => read (chain index point) test)
      (fun index => read_measurable (chainGenerated index).image_random test)
      (fun stage point => increasing point stage (stage + 1) (Nat.le_succ stage) test)
  rw [equal]
  exact RandomClosure.sup _ previous

/-- Restricting a kernel to one cell of a measurable countable partition. -/
noncomputable def cellDensity (partition : Carrier → Nat) (index : Nat) :
    Carrier → Carrier → ENNReal :=
  fun _ point => ennrealIndicator (fun point => partition point = index) (fun _ => ENNReal.one) point

theorem cellDensity_measurable {partition : Carrier → Nat}
    (partitionMeasurable : realSource.Partition partition) (index : Nat) :
    ENNRealMeasurable (Probability.Measure.Space.product borel borel)
      (fun pair => cellDensity partition index pair.1 pair.2) :=
  ENNRealMeasurable.comp
    (ENNRealMeasurable.indicator (partitionMeasurable index)
      (ENNRealMeasurable.constant borel ENNReal.one))
    (Probability.Measure.Space.second_measurable borel borel)

/-- Reading a piecewise family is the countable sum of its cells. -/
theorem read_piecewise (partition : Carrier → Nat)
    (branches : Nat → Carrier → (continuation D).space.Carrier) (point : Carrier)
    (test : Hom D weight) :
    read (branches (partition point) point) test =
      ENNReal.tsum (fun index =>
        ENNReal.mul (cellDensity partition index point point) (read (branches index point) test)) := by
  rw [ENNReal.tsum_eq_of_at_most_one_nonzero _ (partition point) (fun index different => by
    rw [cellDensity, ennrealIndicator_of_not_mem (fun equal => different equal.symm),
      ENNReal.zero_mul])]
  rw [cellDensity, ennrealIndicator_of_mem (region := fun current => partition current =
    partition point) rfl, ENNReal.one_mul]

/-- Density under real-source exponentials: integrating a generated family
against an s-finite kernel on the line gives a generated family. -/
theorem integrate_generated {family : Carrier → (continuation D).space.Carrier}
    (generated : RandomClosure realSource (continuation D).order
      (ImageFamily (randomExpectationMap D)) family) :
    ∀ (kernel : Kernel borel borel) (sfinite : Kernel.IsSFinite kernel),
      RandomClosure realSource (continuation D).order (ImageFamily (randomExpectationMap D))
        (integrate kernel sfinite generated) := by
  induction generated with
  | generator generated =>
      cases generated with
      | image randomAccepted =>
          intro kernel sfinite
          exact integrate_expectation kernel sfinite randomAccepted
  | @reparam inner innerFamily innerMeasurable innerGenerated previous =>
      intro kernel sfinite
      have equal : integrate kernel sfinite (RandomClosure.reparam innerMeasurable innerGenerated) =
          integrate (kernel.map inner innerMeasurable) (sfinite.map inner innerMeasurable)
            innerGenerated := by
        funext seed
        apply continuation_ext
        intro test
        exact (lintegral_map (kernel seed) inner innerMeasurable
          (read_measurable innerGenerated.image_random test)).symm
      rw [equal]
      exact previous _ _
  | @piecewise partition branches partitionMeasurable branchesGenerated previous =>
      intro kernel sfinite
      have equal : integrate kernel sfinite
          (RandomClosure.piecewise partitionMeasurable branchesGenerated) =
          fun seed => sumMap D (fun index =>
            integrate (kernel.withDensity sfinite (cellDensity partition index)
                (cellDensity_measurable partitionMeasurable index))
              (sfinite.withDensity (cellDensity partition index)
                (cellDensity_measurable partitionMeasurable index))
              (branchesGenerated index) seed) := by
        funext seed
        apply continuation_ext
        intro test
        rw [read_integrate, read_sum]
        refine (lintegral_congr (kernel seed)
          (fun point => read_piecewise partition branches point test)).trans ?_
        refine (lintegral_tsum (kernel seed) (fun index point =>
          ENNReal.mul (cellDensity partition index point point) (read (branches index point) test))
          (fun index => ENNRealMeasurable.mul
            (ENNRealMeasurable.indicator (partitionMeasurable index)
              (ENNRealMeasurable.constant borel ENNReal.one))
            (read_measurable (branchesGenerated index).image_random test))).trans ?_
        apply congrArg ENNReal.tsum
        funext index
        rw [read_integrate, Kernel.lintegral_withDensity kernel sfinite
          (cellDensity_measurable partitionMeasurable index) seed
          (read_measurable (branchesGenerated index).image_random test)]
        rfl
      rw [equal]
      exact sum_generated (fun index => previous index _ _)
  | @sup chain increasing chainGenerated previous =>
      intro kernel sfinite
      exact integrate_sup kernel sfinite increasing chainGenerated
        (fun index => previous index kernel sfinite)

/-! ### Density under lifting -/

/-- `T D` is pointed by the zero functional. -/
@[expose] noncomputable def pointed (D : Predomain.{0, v} realSource) :
    Pointed (powerdomain D).order where
  bottom := zero D
  below := fun point test => Eq.mpr
    (congrArg (fun value => ENNReal.le value (functional point test)) (functional_zero test))
    (ENNReal.zero_le _)

/-- Density under lifting: a random family of continuations into `T E`, extended
strictly to `lift D` and read along a random family of lifted points, is a
generated family. The strict extension is a morphism jointly in the
continuation and the point. -/
theorem extendMap_random {continuations : Carrier → Hom D (powerdomain E)}
    (accepted : (exponential D (powerdomain E)).space.Random continuations)
    {points : Carrier → (lift D).space.Carrier} (pointsAccepted : (lift D).space.Random points) :
    RandomClosure realSource (continuation E).order (ImageFamily (randomExpectationMap E))
        (fun seed =>
          (extendMap D (powerdomain E) (pointed E) (continuations seed, points seed)).val) :=
  (extendMap D (powerdomain E) (pointed E)).val.map_random
    (random := fun seed => (continuations seed, points seed)) ⟨accepted, pointsAccepted⟩

end

end Probability.QuasiBorel.Domain.Powerdomain
