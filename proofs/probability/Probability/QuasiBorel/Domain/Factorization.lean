module

public import Probability.QuasiBorel.Domain.Free
public import Probability.QuasiBorel.Domain.Refinement

/-!
# Dense and full-mono factorizations of predomain morphisms

A full mono reflects the order (Vákár, Kammar and Staton, §4.3). A dense
morphism `e : A → X` reaches every random family of `X` from the families
`e ∘ α`, `α` random in `A`, by measurable reparameterization, countable
measurable piecewise assembly and pointwise suprema of chains. There is no
constant constructor, so the points of `X` are pinned down too: with a seed,
every point is a chain supremum over the image.

Dense morphisms contain VKS's densely strong epis, read in the `ω`-chain-lub
sense of Kammar and McDermott (MFPS 2018, Example 2.3), in which VKS build
`T X`. (The topological Scott-closure reading would admit `⊤ : 1 → Σ` into the
two-point predomain, which has no diagonal against the full mono `⊤ : 1 → Σ`.)

A dense morphism lifts uniquely against a full mono (`diagonal`, VKS Lemma
4.2), so two (dense, full mono) factorizations of one morphism are related by
exactly one compatible isomorphism (`factorization_unique`).

The diagonal needs a seed. Over an empty source there is one family `Ω → X`,
the image of the empty family, so every morphism is dense.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Factorization

public section

open Probability.Domain

universe u v w y z

variable {Ω : Type u} {source : Source Ω}

/-- A full mono: a morphism that reflects the order. -/
@[expose] def FullMono {Y : Predomain.{u, v} source} {Z : Predomain.{u, w} source}
    (mono : Hom Y Z) : Prop :=
  ∀ left right, Z.order.le (mono left) (mono right) → Y.order.le left right

theorem FullMono.injective {Y : Predomain.{u, v} source} {Z : Predomain.{u, w} source}
    {mono : Hom Y Z} (full : FullMono mono) (left right : Y.space.Carrier)
    (equal : mono left = mono right) : left = right :=
  Y.order.antisymm (full left right (equal ▸ Z.order.refl _))
    (full right left (equal ▸ Z.order.refl _))

/-- The inclusion of a refinement is a full mono. -/
theorem forget_fullMono (A : Predomain.{u, v} source) (r : Refinement A) :
    FullMono (Predomain.forget A r) :=
  fun left right below => (Predomain.refine_le_iff left right).mpr below

/-- The image families `e ∘ α`, `α` random in `A`. Their random closure is
the random families of `X` reached from them by measurable reparameterization,
countable measurable piecewise assembly and pointwise suprema of chains; it has
no constant constructor. -/
inductive ImageFamily {A : Predomain.{u, v} source} {X : Predomain.{u, w} source}
    (epi : Hom A X) : (Ω → X.space.Carrier) → Prop
  | image {random : Ω → A.space.Carrier} :
      A.space.Random random → ImageFamily epi (fun seed => epi (random seed))

/-- A dense morphism: every random family of the codomain lies in the closure
of the image families. Density is read in the `ω`-chain-lub sense: the
smallest `ω`-chain-closed superset of the image (Kammar and McDermott,
_Factorisation systems for logical relations and monadic lifting in
type-and-effect system semantics_, MFPS 2018, Example 2.3), the sense in which
VKS build `T X`. VKS's densely strong epis are dense in this sense. -/
@[expose] def Dense {A : Predomain.{u, v} source} {X : Predomain.{u, w} source}
    (epi : Hom A X) : Prop :=
  ∀ family, X.space.Random family → RandomClosure source X.order (ImageFamily epi) family

/-- The points reached from the image by suprema of chains. -/
inductive PointClosure {A : Predomain.{u, v} source} {X : Predomain.{u, w} source}
    (epi : Hom A X) : X.space.Carrier → Prop
  | image (point : A.space.Carrier) : PointClosure epi (epi point)
  | sup (chain : Nat → X.space.Carrier) (increasing : X.order.Chain chain) :
      (∀ index, PointClosure epi (chain index)) →
        PointClosure epi (X.order.sup chain increasing)

variable {A : Predomain.{u, v} source} {X : Predomain.{u, w} source}
  {Y : Predomain.{u, y} source} {Z : Predomain.{u, z} source}

/-- Every value of a family in the closure of the image lies in the point
closure. -/
theorem _root_.Probability.QuasiBorel.Domain.RandomClosure.image_point {epi : Hom A X}
    {family : Ω → X.space.Carrier}
    (closed : RandomClosure source X.order (ImageFamily epi) family) (seed : Ω) :
    PointClosure epi (family seed) :=
  RandomClosure.pointwise
    (fun chain increasing previous => PointClosure.sup chain increasing previous)
    (fun _ generated seed => by
      cases generated with
      | image _ => exact PointClosure.image _)
    closed seed

/-- Every family in the closure of the image is random in `X`. -/
theorem _root_.Probability.QuasiBorel.Domain.RandomClosure.image_random {epi : Hom A X}
    {family : Ω → X.space.Carrier}
    (closed : RandomClosure source X.order (ImageFamily epi) family) : X.space.Random family :=
  RandomClosure.lift X (CPO.Continuous.identity X.order)
    (fun _ generated => by
      cases generated with
      | image accepted => exact epi.val.map_random accepted)
    closed

/-- The constant family at a point of the point closure lies in the closure of
the image. -/
theorem PointClosure.constant_closure {epi : Hom A X} {point : X.space.Carrier}
    (closed : PointClosure epi point) :
    RandomClosure source X.order (ImageFamily epi) (fun _ => point) := by
  induction closed with
  | image point =>
      exact RandomClosure.generator (ImageFamily.image (random := fun _ => point)
        (A.space.constant point))
  | sup chain increasing _ previous =>
      exact RandomClosure.sup (chain := fun index _ => chain index) (fun _ => increasing) previous

/-- Point density, derived: with a seed, every point lies in the sup-closure of
the image. -/
theorem Dense.point {epi : Hom A X} (dense : Dense epi) (seed : Ω) (point : X.space.Carrier) :
    PointClosure epi point :=
  (dense (fun _ => point) (X.space.constant point)).image_point seed

/-- Through a full mono, every point of a dense codomain has a preimage of its
image under the bottom map. -/
theorem diagonal_exists [Nonempty Ω] {epi : Hom A X} {mono : Hom Y Z} {top : Hom A Y}
    {bottom : Hom X Z} (dense : Dense epi) (full : FullMono mono)
    (commutes : Hom.comp mono top = Hom.comp bottom epi) (point : X.space.Carrier) :
    ∃ value, mono value = bottom point := by
  have closed := dense.point (Classical.choice ‹Nonempty Ω›) point
  induction closed with
  | image point => exact ⟨top point, congrArg (fun morphism : Hom A Z => morphism point) commutes⟩
  | sup chain increasing _ previous =>
      have valuesSpec : ∀ index, mono (Classical.choose (previous index)) = bottom (chain index) :=
        fun index => Classical.choose_spec (previous index)
      have valuesChain : Y.order.Chain (fun index => Classical.choose (previous index)) :=
        fun first second order => full _ _ (by
          rw [valuesSpec first, valuesSpec second]
          exact bottom.property.monotone (increasing first second order))
      refine ⟨Y.order.sup _ valuesChain, ?_⟩
      exact (mono.property.preserves _ valuesChain).trans
        ((CPO.sup_congr _ _ _ (funext valuesSpec)).trans
          (bottom.property.preserves chain increasing).symm)

/-- Orthogonality (VKS Lemma 4.2): a dense morphism lifts uniquely against a
full mono. -/
theorem diagonal [Nonempty Ω] (epi : Hom A X) (mono : Hom Y Z) (top : Hom A Y)
    (bottom : Hom X Z) (dense : Dense epi) (full : FullMono mono)
    (commutes : Hom.comp mono top = Hom.comp bottom epi) :
    ∃ lift : Hom X Y, (Hom.comp lift epi = top ∧ Hom.comp mono lift = bottom) ∧
      ∀ other : Hom X Y, Hom.comp other epi = top → Hom.comp mono other = bottom →
        other = lift := by
  let lift := fun point => Classical.choose (diagonal_exists dense full commutes point)
  have liftSpec : ∀ point, mono (lift point) = bottom point :=
    fun point => Classical.choose_spec (diagonal_exists dense full commutes point)
  have liftEq : ∀ value point, mono value = bottom point → value = lift point :=
    fun value point equal => full.injective _ _ (equal.trans (liftSpec point).symm)
  have liftImage : ∀ point, lift (epi point) = top point := fun point =>
    (liftEq (top point) (epi point)
      (congrArg (fun morphism : Hom A Z => morphism point) commutes)).symm
  have continuous : X.order.Continuous Y.order lift := by
    refine { monotone := ?_, preserves := ?_ }
    · intro left right below
      apply full
      rw [liftSpec, liftSpec]
      exact bottom.property.monotone below
    · intro chain increasing
      have valuesChain : Y.order.Chain (fun index => lift (chain index)) :=
        fun first second order => full _ _ (by
          rw [liftSpec, liftSpec]
          exact bottom.property.monotone (increasing first second order))
      refine (liftEq _ _ ?_).symm
      exact (mono.property.preserves _ valuesChain).trans
        ((CPO.sup_congr _ _ _ (funext (fun index => liftSpec (chain index)))).trans
          (bottom.property.preserves chain increasing).symm)
  have random : ∀ {family : Ω → X.space.Carrier}, X.space.Random family →
      Y.space.Random (fun seed => lift (family seed)) := by
    intro family accepted
    have closed := dense family accepted
    clear accepted
    induction closed with
    | generator generated =>
        cases generated with
        | @image random accepted =>
            rw [show (fun seed => lift (epi (random seed))) = fun seed => top (random seed) from
              funext (fun seed => liftImage (random seed))]
            exact top.val.map_random accepted
    | reparam measurable _ previous => exact Y.space.reparam measurable previous
    | piecewise partition _ previous => exact Y.space.piecewise partition previous
    | @sup chain increasing _ previous =>
        rw [show (fun seed => lift (X.order.sup (fun index => chain index seed) (increasing seed))) =
            fun seed => Y.order.sup (fun index => lift (chain index seed))
              (fun first second order => continuous.monotone (increasing seed first second order)) from
          funext (fun seed => continuous.preserves _ (increasing seed))]
        exact Y.random_sup _ _ previous
  refine ⟨⟨⟨lift, random⟩, continuous⟩, ⟨Hom.ext liftImage, Hom.ext liftSpec⟩, ?_⟩
  intro other _ below
  exact Hom.ext (fun point =>
    liftEq _ _ (congrArg (fun morphism : Hom X Z => morphism point) below))

/-- Two (dense, full mono) factorizations of one morphism are related by
exactly one compatible isomorphism, given as a pair of inverse morphisms. -/
theorem factorization_unique [Nonempty Ω] {X' : Predomain.{u, y} source}
    (epi : Hom A X) (mono : Hom X Z) (epi' : Hom A X') (mono' : Hom X' Z)
    (dense : Dense epi) (full : FullMono mono) (dense' : Dense epi') (full' : FullMono mono')
    (equal : Hom.comp mono epi = Hom.comp mono' epi') :
    ∃ (forward : Hom X X') (backward : Hom X' X),
      Hom.comp backward forward = Hom.identity X ∧
      Hom.comp forward backward = Hom.identity X' ∧
      Hom.comp forward epi = epi' ∧ Hom.comp mono' forward = mono ∧
      ∀ other : Hom X X', Hom.comp other epi = epi' → Hom.comp mono' other = mono →
        other = forward := by
  obtain ⟨forward, ⟨forwardEpi, forwardMono⟩, _⟩ :=
    diagonal epi mono' epi' mono dense full' equal.symm
  obtain ⟨backward, ⟨_, backwardMono⟩, _⟩ :=
    diagonal epi' mono epi mono' dense' full equal
  have atForward := fun point => congrArg (fun morphism : Hom X Z => morphism point) forwardMono
  have atBackward := fun point => congrArg (fun morphism : Hom X' Z => morphism point) backwardMono
  refine ⟨forward, backward, ?_, ?_, forwardEpi, forwardMono, ?_⟩
  · exact Hom.ext (fun point => full.injective _ _
      ((atBackward (forward point)).trans (atForward point)))
  · exact Hom.ext (fun point => full'.injective _ _
      ((atForward (backward point)).trans (atBackward point)))
  · intro other _ otherMono
    exact Hom.ext (fun point => full'.injective _ _
      ((congrArg (fun morphism : Hom X Z => morphism point) otherMono).trans (atForward point).symm))

end

end Probability.QuasiBorel.Domain.Factorization
