module

public import Probability.QuasiBorel.Domain.Sum
public import Probability.QuasiBorel.Domain.Refinement
public import Probability.QuasiBorel.Initial

/-!
# Predomain families over quasi-Borel indices

This module constructs split predomain families over a quasi-Borel index `I`
(Pro §5.3). A family has a CPO in each fibre and random sections along random
indices, closed under the family forms of the quasi-Borel and predomain laws.
Separate quasi-Borel structures on the fibres would not determine these
jointly varying sections.

The total space `Σ_I A` pairs an index with a fibre value, ordered by the
same-tag order of `CPO.sigma`, and projects continuously to the
equality-ordered index. Reindexing along a quasi-Borel morphism is
precomposition, with strict identity and composition laws. Over the
QBS-discrete index of an external type, `ofExternal` turns a family of
predomains into a predomain family whose total space is `Predomain.sigma`.

The section predomain `Π_I A` refines the exponential `discrete I ⇒ Σ_I A` to
the maps that send each index into its own fibre. Its order and suprema are
pointwise in the fibres, its random families are the joint random sections,
and evaluation, currying and uncurrying lie over the index.

Every construction holds over an arbitrary source. Recovering a fibre's own
random elements from an external family needs an inhabited source
(`ofExternal_fibre_random_iff`), and the empty source refutes it without one
(`ofExternal_fibre_random_needs_inhabitant`). The same premise sits on
`sectionsToPi`, the half of `Π_I A ≅ Predomain.pi A` that reads those fibres;
`piToSections` needs none.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain

public section

universe u v w x y z

open Probability.Domain

variable {Ω : Type u} {source : Source Ω}

/-- A predomain family over a quasi-Borel index (Pro §5.3): a CPO in each
fibre, and random sections along random indices, closed under the family
forms of the quasi-Borel and predomain laws. -/
structure PredomainFamily (I : Space.{u, w} source) where
  Carrier : I.Carrier → Type v
  order : ∀ index, CPO (Carrier index)
  Random : (index : Ω → I.Carrier) → ((seed : Ω) → Carrier (index seed)) → Prop
  base_random : ∀ {index values}, Random index values → I.Random index
  constant : ∀ (index : I.Carrier) (value : Carrier index),
    Random (fun _ => index) (fun _ => value)
  reparam : ∀ {parameter : Ω → Ω} {index values}, source.Measurable parameter →
    Random index values →
      Random (fun seed => index (parameter seed)) (fun seed => values (parameter seed))
  piecewise : ∀ {partition : Ω → Nat} {index : Nat → Ω → I.Carrier}
    {values : ∀ branch seed, Carrier (index branch seed)},
    source.Partition partition → (∀ branch, Random (index branch) (values branch)) →
      Random (fun seed => index (partition seed) seed)
        (fun seed => values (partition seed) seed)
  random_sup : ∀ {index : Ω → I.Carrier} (chain : Nat → (seed : Ω) → Carrier (index seed))
    (increasing : ∀ seed, (order (index seed)).Chain (fun n => chain n seed)),
    (∀ n, Random index (chain n)) →
    Random index (fun seed => (order (index seed)).sup (fun n => chain n seed) (increasing seed))

namespace PredomainFamily

variable {I : Space.{u, w} source}

/-- A section along a random index is a section along any pointwise equal index. -/
theorem random_transport (A : PredomainFamily.{u, v, w} I) {index other : Ω → I.Carrier}
    {values : (seed : Ω) → A.Carrier (index seed)} (accepted : A.Random index values)
    (equal : ∀ seed, index seed = other seed) :
    A.Random other (fun seed => cast (congrArg A.Carrier (equal seed)) (values seed)) := by
  have functions : index = other := funext equal
  subst functions
  simpa using accepted

/-- The fibre of a family at one index, with the sections along the constant index. -/
@[expose] def fibre (A : PredomainFamily.{u, v, w} I) (index : I.Carrier) :
    Predomain.{u, v} source where
  space :=
    { Carrier := A.Carrier index
      Random := A.Random (fun _ => index)
      constant := A.constant index
      reparam := fun measurable accepted => A.reparam measurable accepted
      piecewise := fun partition accepted => A.piecewise partition accepted }
  order := A.order index
  random_sup := fun chain increasing accepted => A.random_sup chain increasing accepted

/-- The total space `Σ_I A`: pairs, with the plots whose payloads form a
random section along their random index. -/
@[expose] def totalSpace (A : PredomainFamily.{u, v, w} I) : Space source where
  Carrier := Σ index, A.Carrier index
  Random := fun random => A.Random (fun seed => (random seed).1) (fun seed => (random seed).2)
  constant := fun point => A.constant point.1 point.2
  reparam := fun measurable accepted => A.reparam measurable accepted
  piecewise := fun partition accepted => A.piecewise partition accepted

/-- The random-supremum law of the same-tag order on the total space. Every
chain stays over its stage-zero index, so the family law along that index
proves it. -/
theorem total_random_sup (A : PredomainFamily.{u, v, w} I)
    (chain : Nat → Ω → Σ index, A.Carrier index)
    (increasing : ∀ seed, (CPO.sigma A.order).Chain (fun n => chain n seed))
    (accepted : ∀ n, A.totalSpace.Random (chain n)) :
    A.totalSpace.Random (fun seed =>
      (CPO.sigma A.order).sup (fun n => chain n seed) (increasing seed)) :=
  A.random_sup (index := fun seed => (chain 0 seed).1)
    (fun n seed => CPO.sigmaFibre A.order (fun n => chain n seed) (increasing seed) n)
    (fun seed => CPO.sigmaFibre_chain A.order (fun n => chain n seed) (increasing seed))
    (fun n => A.random_transport (accepted n)
      (fun seed => CPO.sigma_chain_tag A.order (fun n => chain n seed) (increasing seed) n))

/-- The total predomain `Σ_I A` with the same-tag order. -/
@[expose] def total (A : PredomainFamily.{u, v, w} I) : Predomain source where
  space := A.totalSpace
  order := CPO.sigma A.order
  random_sup := A.total_random_sup

/-- The random families of `Σ_I A` by name: a plot is random exactly when its
payloads form a random section along its index. -/
theorem total_random_iff (A : PredomainFamily.{u, v, w} I)
    (random : Ω → Σ index, A.Carrier index) :
    A.total.space.Random random ↔
      A.Random (fun seed => (random seed).1) (fun seed => (random seed).2) :=
  Iff.rfl

/-- The continuous projection `Σ_I A → I`, into the equality-ordered index. -/
@[expose] def project (A : PredomainFamily.{u, v, w} I) : Hom A.total (Predomain.discrete I) :=
  ⟨{ toFun := fun point => point.1
     map_random := fun accepted => A.base_random accepted },
   { monotone := fun {x y} h => CPO.SigmaLe.tag (D := A.order) (x := x) (y := y) h
     preserves := fun _ _ => rfl }⟩

/-- The inclusion of one fibre into the total space. -/
@[expose] def fibreMk (A : PredomainFamily.{u, v, w} I) (index : I.Carrier) :
    Hom (A.fibre index) A.total :=
  ⟨{ toFun := fun value => ⟨index, value⟩
     map_random := fun accepted => accepted },
   CPO.continuous_sigmaMk A.order index⟩

@[simp] theorem project_fibreMk (A : PredomainFamily.{u, v, w} I) (index : I.Carrier)
    (value : A.Carrier index) : A.project (A.fibreMk index value) = index := rfl

/-- Reindexing `h^* A` along a quasi-Borel morphism, by precomposition (Pro §5.3).
A section along a `J`-plot `α` is a section of `A` along `h ∘ α`. -/
@[expose] def reindex {J : Space.{u, x} source} (h : QuasiBorel.Hom J I)
    (A : PredomainFamily.{u, v, w} I) : PredomainFamily.{u, v, x} J where
  Carrier := fun index => A.Carrier (h index)
  order := fun index => A.order (h index)
  Random := fun index values => J.Random index ∧ A.Random (fun seed => h (index seed)) values
  base_random := fun accepted => accepted.1
  constant := fun index value => ⟨J.constant index, A.constant (h index) value⟩
  reparam := fun measurable accepted =>
    ⟨J.reparam measurable accepted.1, A.reparam measurable accepted.2⟩
  piecewise := fun partition accepted =>
    ⟨J.piecewise partition (fun branch => (accepted branch).1),
     A.piecewise partition (fun branch => (accepted branch).2)⟩
  random_sup := fun chain increasing accepted =>
    ⟨(accepted 0).1, A.random_sup chain increasing (fun n => (accepted n).2)⟩

/-- Identity law of reindexing. It is strict: the fibres are literally `A i`,
and a section of `A` already has a random index. -/
theorem reindex_identity (A : PredomainFamily.{u, v, w} I) :
    A.reindex (QuasiBorel.Hom.identity I) = A := by
  cases A with
  | mk Carrier order Random baseRandom constant reparam piecewise randomSup =>
      simp only [reindex, QuasiBorel.Hom.identity_apply, mk.injEq, heq_eq_eq, true_and]
      funext index values
      exact propext ⟨fun accepted => accepted.2,
        fun accepted => ⟨baseRandom accepted, accepted⟩⟩

/-- Composition law of reindexing. It is strict: both sides have fibres
`A (h (k i))`, and their sections agree because `k` preserves random elements. -/
theorem reindex_comp {J : Space.{u, x} source} {K : Space.{u, y} source}
    (A : PredomainFamily.{u, v, w} I) (h : QuasiBorel.Hom J I) (k : QuasiBorel.Hom K J) :
    A.reindex (QuasiBorel.Hom.comp h k) = (A.reindex h).reindex k := by
  simp only [reindex, QuasiBorel.Hom.comp_apply, mk.injEq, heq_eq_eq, true_and]
  funext index values
  exact propext ⟨fun accepted => ⟨accepted.1, k.map_random accepted.1, accepted.2⟩,
    fun accepted => ⟨accepted.1, accepted.2.2⟩⟩

/-- The comparison `Σ_J h^* A → Σ_I A`, `⟨j, a⟩ ↦ ⟨h j, a⟩`, over `h`. -/
@[expose] def reindexTotal {J : Space.{u, x} source} (h : QuasiBorel.Hom J I)
    (A : PredomainFamily.{u, v, w} I) : Hom (A.reindex h).total A.total :=
  ⟨{ toFun := fun point => ⟨h point.1, point.2⟩
     map_random := fun accepted => accepted.2 },
   { monotone := by
       intro first second le
       obtain ⟨i, a⟩ := first
       obtain ⟨j, b⟩ := second
       obtain ⟨e, le⟩ : CPO.SigmaLe (A.reindex h).order ⟨i, a⟩ ⟨j, b⟩ := le
       simp only at e
       subst e
       exact (CPO.sigmaLe_transport A.order (x := ⟨h i, a⟩) (y := ⟨h i, b⟩) rfl rfl).mpr le
     preserves := fun _ _ => rfl }⟩

theorem project_reindexTotal {J : Space.{u, x} source} (h : QuasiBorel.Hom J I)
    (A : PredomainFamily.{u, v, w} I) (point : (A.reindex h).total.space.Carrier) :
    A.project (A.reindexTotal h point) = h ((A.reindex h).project point) := rfl

/-- A random `J`-plot together with a random plot of `Σ_I A` over `h ∘ α` is a
random plot of `Σ_J h^* A`. This lifts random elements along the comparison;
it is not a universal property of a pullback. -/
theorem reindexTotal_lift_random {J : Space.{u, x} source} (h : QuasiBorel.Hom J I)
    (A : PredomainFamily.{u, v, w} I) (index : Ω → J.Carrier)
    (random : Ω → Σ index, A.Carrier index) (over : ∀ seed, (random seed).1 = h (index seed))
    (indexRandom : J.Random index) (accepted : A.total.space.Random random) :
    (A.reindex h).total.space.Random (fun seed =>
      ⟨index seed, cast (congrArg A.Carrier (over seed)) (random seed).2⟩) :=
  ⟨indexRandom, A.random_transport accepted over⟩

/-- The family of an external family of predomains over its QBS-discrete index. -/
@[expose] def ofExternal {ι : Type w} (A : ι → Predomain.{u, v} source) :
    PredomainFamily.{u, v, w} (Space.tags source ι) where
  Carrier := fun index => (A index).space.Carrier
  order := fun index => (A index).order
  Random := fun index values =>
    SigmaRandom (fun index => (A index).space) (fun seed => ⟨index seed, values seed⟩)
  base_random := fun accepted =>
    (Space.sigmaCopair (fun index =>
      QuasiBorel.Hom.constant (A index).space (Space.sigma (fun _ : ι => Space.terminal source))
        ⟨index, ()⟩)).map_random accepted
  constant := fun index value => SigmaRandom.mk index ((A index).space.constant value)
  reparam := fun measurable accepted => SigmaRandom.reparam measurable accepted
  piecewise := fun partition accepted => SigmaRandom.piecewise partition accepted
  random_sup := fun {index} chain increasing accepted =>
    Predomain.sigma_random_sup A (fun n seed => ⟨index seed, chain n seed⟩)
      (fun seed i j le => (CPO.sigma_mk_le_mk (fun index => (A index).order) (index seed)
        (chain i seed) (chain j seed)).mpr (increasing seed i j le))
      accepted

/-- For a QBS-discrete index, `Σ_I A` is item 1's coproduct, as the same predomain. -/
theorem total_ofExternal {ι : Type w} (A : ι → Predomain.{u, v} source) :
    (ofExternal A).total = Predomain.sigma A := rfl

/-- Over an inhabited source, the fibres of `ofExternal A` have exactly the
random elements of `A i`. -/
theorem ofExternal_fibre_random_iff {ι : Type w} (A : ι → Predomain.{u, v} source)
    (inhabited : Nonempty Ω) (index : ι) (random : Ω → (A index).space.Carrier) :
    ((ofExternal A).fibre index).space.Random random ↔ (A index).space.Random random := by
  classical
  constructor
  · intro accepted
    obtain ⟨seed⟩ := inhabited
    simpa using SigmaRandom.elim accepted index (random seed)
  · intro accepted
    exact SigmaRandom.mk index accepted

/-- Over the empty source, the tag-`true` generator accepts the empty plot at
tag `false`, whose fibre is initial and accepts no plot. -/
theorem ofExternal_fibre_random_needs_inhabitant :
    let A : Bool → Predomain.{u, 0} (Source.unrestricted PEmpty.{u + 1}) := fun tag =>
      match tag with
      | true => Predomain.discrete (Space.terminal _)
      | false => Predomain.discrete (Space.initial _)
    ((ofExternal A).fibre false).space.Random (fun seed => seed.elim) ∧
      ¬ (A false).space.Random (fun seed => seed.elim) := by
  intro A
  refine ⟨?_, fun accepted => accepted⟩
  have empty : (fun seed : PEmpty.{u + 1} =>
      (⟨false, seed.elim⟩ : Σ index, (A index).space.Carrier)) = fun _ => ⟨true, ()⟩ :=
    funext fun seed => seed.elim
  change SigmaRandom (fun index => (A index).space) (fun seed => ⟨false, seed.elim⟩)
  rw [empty]
  exact SigmaRandom.mk true True.intro

/-- The section refinement: continuous maps from the equality-ordered index
into the total space that send each index into its own fibre. It is
chain-closed because exponential suprema are pointwise and a chain in the
total space keeps its stage-zero tag. -/
@[expose] def sectionRefinement (A : PredomainFamily.{u, v, w} I) :
    Refinement (Predomain.exponential (Predomain.discrete I) A.total) where
  holds := fun function => ∀ index, (function.val.toFun index).1 = index
  closed := fun _ _ inside index => inside 0 index

/-- The section predomain `Π_I A` (Pro §5.3), an induced refinement of
`discrete I ⇒ Σ_I A`. -/
@[expose] def sections (A : PredomainFamily.{u, v, w} I) : Predomain source :=
  Predomain.Refine (Predomain.exponential (Predomain.discrete I) A.total) A.sectionRefinement

/-- Dependent evaluation of a section at an index, in that index's fibre. -/
@[expose] def sectionAt (A : PredomainFamily.{u, v, w} I) (function : A.sections.space.Carrier)
    (index : I.Carrier) : A.Carrier index :=
  cast (congrArg A.Carrier (function.property index)) (function.val.val.toFun index).2

/-- A section's value at an index is that index paired with its dependent value. -/
theorem section_apply (A : PredomainFamily.{u, v, w} I) (function : A.sections.space.Carrier)
    (index : I.Carrier) :
    function.val.val.toFun index = ⟨index, A.sectionAt function index⟩ := by
  have recast : ∀ (point : Σ index, A.Carrier index) (equal : point.1 = index),
      point = ⟨index, cast (congrArg A.Carrier equal) point.2⟩ := by
    intro point equal
    obtain ⟨tag, value⟩ := point
    simp only at equal
    subst equal
    rfl
  exact recast _ (function.property index)

/-- Sections are equal when their dependent values are. -/
theorem sections_ext (A : PredomainFamily.{u, v, w} I) {first second : A.sections.space.Carrier}
    (equal : ∀ index, A.sectionAt first index = A.sectionAt second index) : first = second :=
  Subtype.ext (Hom.ext fun index => by
    change first.val.val.toFun index = second.val.val.toFun index
    rw [A.section_apply first index, A.section_apply second index, equal index])

/-- The order on sections is pointwise in the fibres. -/
theorem sections_le_iff (A : PredomainFamily.{u, v, w} I)
    (first second : A.sections.space.Carrier) :
    A.sections.order.le first second ↔
      ∀ index, (A.order index).le (A.sectionAt first index) (A.sectionAt second index) :=
  ⟨fun le index => (CPO.sigmaLe_transport A.order (x := first.val.val.toFun index)
      (y := second.val.val.toFun index) (first.property index) (second.property index)).mp
        (le index),
   fun le index => (CPO.sigmaLe_transport A.order (x := first.val.val.toFun index)
      (y := second.val.val.toFun index) (first.property index) (second.property index)).mpr
        (le index)⟩

/-- Suprema of sections are pointwise fibre suprema. -/
theorem sectionAt_sup (A : PredomainFamily.{u, v, w} I) (chain : Nat → A.sections.space.Carrier)
    (increasing : A.sections.order.Chain chain) (index : I.Carrier)
    (fibreIncreasing : (A.order index).Chain (fun n => A.sectionAt (chain n) index)) :
    A.sectionAt (A.sections.order.sup chain increasing) index =
      (A.order index).sup (fun n => A.sectionAt (chain n) index) fibreIncreasing := by
  have unpack : ∀ {point : Σ index, A.Carrier index} {value : A.Carrier index}
      (equal : point.1 = index), point = ⟨index, value⟩ →
        cast (congrArg A.Carrier equal) point.2 = value := by
    intro point value equal same
    subst same
    rfl
  exact unpack ((A.sections.order.sup chain increasing).property index)
    (CPO.sigma_sup_eq A.order (fun n => (chain n).val.val.toFun index)
      (fun i j le => increasing i j le index) index (fun n => (chain n).property index)
      fibreIncreasing)

/-- Random families of sections by name: joint random sections. A family of
sections is random exactly when, along every measurable reparameterization and
every random index, its evaluations form a random section of `A`. -/
theorem sections_random_iff (A : PredomainFamily.{u, v, w} I)
    (family : Ω → A.sections.space.Carrier) :
    A.sections.space.Random family ↔
      ∀ {parameter : Ω → Ω} {index : Ω → I.Carrier}, source.Measurable parameter →
        I.Random index →
          A.Random index (fun seed => A.sectionAt (family (parameter seed)) (index seed)) := by
  constructor
  · intro accepted parameter index measurable indexRandom
    exact A.random_transport
      (accepted (randomPair := fun seed => (parameter seed, index seed))
        ⟨measurable, indexRandom⟩)
      (fun seed => (family (parameter seed)).property (index seed))
  · intro accepted randomPair pairRandom
    have back := A.random_transport (accepted pairRandom.1 pairRandom.2)
      (fun seed => ((family (randomPair seed).1).property (randomPair seed).2).symm)
    simp only [sectionAt, cast_cast, cast_eq] at back
    exact back

/-- Evaluation `Π_I A × I → Σ_I A`. -/
@[expose] def sectionEvaluate (A : PredomainFamily.{u, v, w} I) :
    Hom (Predomain.product A.sections (Predomain.discrete I)) A.total :=
  Hom.comp (Predomain.evaluate (Predomain.discrete I) A.total)
    (Predomain.pair
      (Hom.comp (Predomain.forget _ A.sectionRefinement)
        (Predomain.first A.sections (Predomain.discrete I)))
      (Predomain.second A.sections (Predomain.discrete I)))

theorem sectionEvaluate_apply (A : PredomainFamily.{u, v, w} I)
    (function : A.sections.space.Carrier) (index : I.Carrier) :
    A.sectionEvaluate (function, index) = ⟨index, A.sectionAt function index⟩ :=
  A.section_apply function index

/-- Evaluation lies over the index. -/
theorem project_sectionEvaluate (A : PredomainFamily.{u, v, w} I) :
    Hom.comp A.project A.sectionEvaluate =
      Predomain.second A.sections (Predomain.discrete I) :=
  Hom.ext fun point => point.1.property point.2

/-- Currying for sections: a map over the index in context `Γ` gives a family
of sections. -/
@[expose] def sectionCurry (A : PredomainFamily.{u, v, w} I) {context : Predomain.{u, y} source}
    (function : Hom (Predomain.product context (Predomain.discrete I)) A.total)
    (over : ∀ point index, (function (point, index)).1 = index) :
    Hom context A.sections :=
  Predomain.refine (Predomain.curry function) (fun point index => over point index)

/-- Uncurrying for sections. -/
@[expose] def sectionUncurry (A : PredomainFamily.{u, v, w} I) {context : Predomain.{u, y} source}
    (function : Hom context A.sections) :
    Hom (Predomain.product context (Predomain.discrete I)) A.total :=
  Hom.comp A.sectionEvaluate
    (Predomain.pair (Hom.comp function (Predomain.first context (Predomain.discrete I)))
      (Predomain.second context (Predomain.discrete I)))

theorem sectionUncurry_over (A : PredomainFamily.{u, v, w} I) {context : Predomain.{u, y} source}
    (function : Hom context A.sections) (point : context.space.Carrier) (index : I.Carrier) :
    (A.sectionUncurry function (point, index)).1 = index :=
  (function point).property index

theorem sectionUncurry_sectionCurry (A : PredomainFamily.{u, v, w} I)
    {context : Predomain.{u, y} source}
    (function : Hom (Predomain.product context (Predomain.discrete I)) A.total)
    (over : ∀ point index, (function (point, index)).1 = index) :
    A.sectionUncurry (A.sectionCurry function over) = function :=
  Hom.ext fun _ => rfl

theorem sectionCurry_sectionUncurry (A : PredomainFamily.{u, v, w} I)
    {context : Predomain.{u, y} source} (function : Hom context A.sections)
    (over : ∀ point index, (A.sectionUncurry function (point, index)).1 = index) :
    A.sectionCurry (A.sectionUncurry function) over = function :=
  Hom.ext fun _ => Subtype.ext (Hom.ext fun _ => rfl)

/-- Over an inhabited source, a section of an external family is its tuple of
dependent values in `Predomain.pi`. The inhabitant recovers each fibre's own
random elements (`ofExternal_fibre_random_iff`). -/
@[expose] def sectionsToPi {ι : Type w} (A : ι → Predomain.{u, v} source)
    (inhabited : Nonempty Ω) : Hom (ofExternal A).sections (Predomain.pi A) :=
  ⟨{ toFun := fun function index => (ofExternal A).sectionAt function index
     map_random := fun {family} accepted index =>
       (ofExternal_fibre_random_iff A inhabited index _).mp
         (((ofExternal A).sections_random_iff family).mp accepted source.identity
           ((Space.tags source ι).constant index)) },
   { monotone := fun {first second} le =>
       ((ofExternal A).sections_le_iff first second).mp le
     preserves := fun chain increasing => funext fun index =>
       (ofExternal A).sectionAt_sup chain increasing index _ }⟩

/-- The plots of `piToSections`: along a random tag plot reparameterized by any
measurable map, a random tuple gives a random dependent pair. Induction on the
tag plot's derivation, gluing along `partition ∘ reparam`. -/
theorem piToSections_random {ι : Type w} (A : ι → Predomain.{u, v} source)
    {family : Ω → ∀ index, (A index).space.Carrier}
    (accepted : (Predomain.pi A).space.Random family)
    {parameter : Ω → Ω} (measurable : source.Measurable parameter)
    {tags : Ω → Σ _ : ι, (Space.terminal source).Carrier}
    (tagsRandom : SigmaRandom (fun _ : ι => Space.terminal source) tags)
    {reparam : Ω → Ω} (reparamMeasurable : source.Measurable reparam) :
    SigmaRandom (fun index => (A index).space)
      (fun seed =>
        ⟨(tags (reparam seed)).1, family (parameter seed) (tags (reparam seed)).1⟩) := by
  induction tagsRandom generalizing reparam with
  | mk tag _ => exact SigmaRandom.mk tag ((A tag).space.reparam measurable (accepted tag))
  | reparam inner _ induction => exact induction (source.comp reparamMeasurable inner)
  | piecewise partition _ induction =>
      exact SigmaRandom.piecewise (source.partition_reparam partition reparamMeasurable)
        (fun branch => induction branch reparamMeasurable)

/-- The section of an external family given by a tuple of dependent values.
Its plots along a tag plot copair constant plots, so it needs no premise. -/
@[expose] def piSection {ι : Type w} (A : ι → Predomain.{u, v} source)
    (function : (Predomain.pi A).space.Carrier) : (ofExternal A).sections.space.Carrier :=
  ⟨⟨{ toFun := fun index => ⟨index, function index⟩
      map_random := fun accepted =>
        (Space.sigmaCopair (fun index =>
          QuasiBorel.Hom.constant (Space.terminal source)
            (Space.sigma (fun index => (A index).space)) ⟨index, function index⟩)).map_random
          accepted },
    CPO.continuous_from_discrete _ _⟩,
   fun _ => rfl⟩

/-- A tuple of an external family as a section. Needs no premise on the source. -/
@[expose] def piToSections {ι : Type w} (A : ι → Predomain.{u, v} source) :
    Hom (Predomain.pi A) (ofExternal A).sections :=
  ⟨{ toFun := piSection A
     map_random := fun {family} accepted =>
       ((ofExternal A).sections_random_iff (fun seed => piSection A (family seed))).mpr
         fun measurable tagsRandom =>
           piToSections_random A accepted measurable tagsRandom source.identity },
   { monotone := fun {first second} le =>
       ((ofExternal A).sections_le_iff (piSection A first) (piSection A second)).mpr le
     preserves := fun chain increasing => (ofExternal A).sections_ext fun index =>
       ((ofExternal A).sectionAt_sup (fun n => piSection A (chain n))
         (fun i j le => ((ofExternal A).sections_le_iff _ _).mpr
           fun index => increasing i j le index)
         index (fun i j le => increasing i j le index)).symm }⟩

theorem sectionsToPi_apply {ι : Type w} (A : ι → Predomain.{u, v} source)
    (inhabited : Nonempty Ω) (function : (ofExternal A).sections.space.Carrier) (index : ι) :
    sectionsToPi A inhabited function index = (ofExternal A).sectionAt function index := rfl

theorem sectionAt_piToSections {ι : Type w} (A : ι → Predomain.{u, v} source)
    (function : (Predomain.pi A).space.Carrier) (index : ι) :
    (ofExternal A).sectionAt (piToSections A function) index = function index := rfl

/-- `sectionsToPi` inverts `piToSections`. -/
theorem sectionsToPi_piToSections {ι : Type w} (A : ι → Predomain.{u, v} source)
    (inhabited : Nonempty Ω) :
    Hom.comp (sectionsToPi A inhabited) (piToSections A) = Hom.identity (Predomain.pi A) :=
  Hom.ext fun _ => rfl

/-- `piToSections` inverts `sectionsToPi`, so `Π_I A ≅ Predomain.pi A` for a
QBS-discrete index over an inhabited source. Over the empty source the fibre
recovery behind `sectionsToPi` fails (`ofExternal_fibre_random_needs_inhabitant`). -/
theorem piToSections_sectionsToPi {ι : Type w} (A : ι → Predomain.{u, v} source)
    (inhabited : Nonempty Ω) :
    Hom.comp (piToSections A) (sectionsToPi A inhabited) = Hom.identity (ofExternal A).sections :=
  Hom.ext fun _ => (ofExternal A).sections_ext fun _ => rfl

/-- A section's dependent value is the payload of its value at that index. -/
theorem sectionAt_eq (A : PredomainFamily.{u, v, w} I) (function : A.sections.space.Carrier)
    {index : I.Carrier} {value : A.Carrier index}
    (equal : function.val.val.toFun index = ⟨index, value⟩) : A.sectionAt function index = value :=
  eq_of_heq (Sigma.mk.inj ((A.section_apply function index).symm.trans equal)).2

section External

variable {ι : Type w} {K : Space.{u, x} source} (d : QuasiBorel.Hom K (Space.tags source ι))

/-- Fibrewise maps of an external family, on the total of its reindexing. The
key is kept and each payload is mapped in its own fibre; the sum plot is mapped
by copairing, so no partition is needed. -/
def externalTotalMap {E : ι → Predomain.{u, v} source} {E' : ι → Predomain.{u, y} source}
    (f : ∀ index, Hom (E index) (E' index)) :
    Hom ((ofExternal E).reindex d).total ((ofExternal E').reindex d).total :=
  ⟨{ toFun := fun point => ⟨point.1, f (d point.1) point.2⟩
     map_random := fun accepted => ⟨accepted.1,
       (Space.sigmaCopair fun index => QuasiBorel.Hom.comp
         (Space.sigmaMk (fun index => (E' index).space) index) (f index).val).map_random accepted.2⟩ },
   CPO.continuous_sigmaMap _ _ (fun key => f (d key)) (fun key => (f (d key)).property)⟩

theorem externalTotalMap_apply {E : ι → Predomain.{u, v} source} {E' : ι → Predomain.{u, y} source}
    (f : ∀ index, Hom (E index) (E' index)) (key : K.Carrier) (value : (E (d key)).space.Carrier) :
    externalTotalMap d f ⟨key, value⟩ = ⟨key, f (d key) value⟩ :=
  id rfl

theorem externalTotalMap_identity (E : ι → Predomain.{u, v} source) :
    externalTotalMap d (fun index => Hom.identity (E index)) = Hom.identity _ :=
  Hom.ext fun _ => rfl

theorem externalTotalMap_comp {E : ι → Predomain.{u, v} source} {E' : ι → Predomain.{u, y} source}
    {E'' : ι → Predomain.{u, z} source}
    (f : ∀ index, Hom (E index) (E' index)) (g : ∀ index, Hom (E' index) (E'' index)) :
    externalTotalMap d (fun index => Hom.comp (g index) (f index)) =
      Hom.comp (externalTotalMap d g) (externalTotalMap d f) :=
  Hom.ext fun _ => rfl

/-- The same fibrewise map on sections: postcomposition with `externalTotalMap`. -/
def externalSectionsMap {E : ι → Predomain.{u, v} source}
    {E' : ι → Predomain.{u, y} source} (f : ∀ index, Hom (E index) (E' index)) :
    Hom ((ofExternal E).reindex d).sections ((ofExternal E').reindex d).sections :=
  ((ofExternal E').reindex d).sectionCurry
    (Hom.comp (externalTotalMap d f) ((ofExternal E).reindex d).sectionEvaluate)
    (fun point index => point.property index)

theorem externalSectionsMap_apply {E : ι → Predomain.{u, v} source}
    {E' : ι → Predomain.{u, y} source} (f : ∀ index, Hom (E index) (E' index))
    (function : ((ofExternal E).reindex d).sections.space.Carrier) (key : K.Carrier) :
    ((ofExternal E').reindex d).sectionAt (externalSectionsMap d f function) key =
      f (d key) (((ofExternal E).reindex d).sectionAt function key) :=
  sectionAt_eq _ _ (by
    show externalTotalMap d f (function.val.val.toFun key) = _
    rw [section_apply]
    rfl)

theorem externalSectionsMap_identity (E : ι → Predomain.{u, v} source) :
    externalSectionsMap d (fun index => Hom.identity (E index)) = Hom.identity _ :=
  Hom.ext fun function => sections_ext _ fun key => externalSectionsMap_apply d _ function key

theorem externalSectionsMap_comp {E : ι → Predomain.{u, v} source}
    {E' : ι → Predomain.{u, y} source} {E'' : ι → Predomain.{u, z} source}
    (f : ∀ index, Hom (E index) (E' index)) (g : ∀ index, Hom (E' index) (E'' index)) :
    externalSectionsMap d (fun index => Hom.comp (g index) (f index)) =
      Hom.comp (externalSectionsMap d g) (externalSectionsMap d f) :=
  Hom.ext fun function => sections_ext _ fun key => by
    show _ = ((ofExternal E'').reindex d).sectionAt
      (externalSectionsMap d g (externalSectionsMap d f function)) key
    rw [externalSectionsMap_apply, externalSectionsMap_apply, externalSectionsMap_apply]
    rfl

/-- The identity on values, into the full fibre of the reindexed family, over
any source. -/
def reindexExternalFibreMap (E : ι → Predomain.{u, v} source) (key : K.Carrier) :
    Hom (E (d key)) (((ofExternal E).reindex d).fibre key) :=
  ⟨{ toFun := fun value => value
     map_random := fun accepted => ⟨K.constant key, SigmaRandom.mk (d key) accepted⟩ },
   CPO.Continuous.identity _⟩

theorem reindexExternalFibreMap_apply (E : ι → Predomain.{u, v} source) (key : K.Carrier)
    (value : (E (d key)).space.Carrier) : reindexExternalFibreMap d E key value = value :=
  id rfl

/-- The full fibre of the reindexed family is `E (d k)`. The inverse needs an
inhabited source, as `ofExternal_fibre_random_iff` does. -/
def reindexExternalFibre (inhabited : Nonempty Ω) (E : ι → Predomain.{u, v} source)
    (key : K.Carrier) :
    OrderCategory.Iso (Predomain.totalCategory source) (E (d key)) (((ofExternal E).reindex d).fibre key) where
  hom := reindexExternalFibreMap d E key
  inv := ⟨{ toFun := fun value => value
            map_random := fun accepted =>
              (ofExternal_fibre_random_iff E inhabited (d key) _).mp accepted.2 },
          CPO.Continuous.identity _⟩
  inv_hom := Hom.ext fun _ => rfl
  hom_inv := Hom.ext fun _ => rfl

theorem reindexExternalFibre_hom (inhabited : Nonempty Ω) (E : ι → Predomain.{u, v} source)
    (key : K.Carrier) : (reindexExternalFibre d inhabited E key).hom = reindexExternalFibreMap d E key :=
  id rfl

/-- The section `k ↦ e (d k)` from one value per tag. Its plots are those of
`piSection` along the tag plot `d ∘ κ`, so no partition or inhabitant is needed.
A pointed family's bottom section is the instance at the fibre bottoms. -/
def externalSectionsOf {E : ι → Predomain.{u, v} source}
    (value : ∀ index, (E index).space.Carrier) :
    ((ofExternal E).reindex d).sections.space.Carrier :=
  ⟨⟨{ toFun := fun key => ⟨key, value (d key)⟩
      map_random := fun accepted =>
        ⟨accepted, (piSection E value).val.val.map_random (d.map_random accepted)⟩ },
    CPO.continuous_from_discrete _ _⟩,
   fun _ => rfl⟩

theorem sectionAt_externalSectionsOf {E : ι → Predomain.{u, v} source}
    (value : ∀ index, (E index).space.Carrier) (key : K.Carrier) :
    ((ofExternal E).reindex d).sectionAt (externalSectionsOf d value) key = value (d key) :=
  id rfl

/-- A constant family's total projects onto its fibre. The sum plot is read by
copairing identities. -/
def constantTotal (Y : Predomain.{u, v} source) :
    Hom ((ofExternal (fun _ : ι => Y)).reindex d).total Y :=
  ⟨{ toFun := fun point => point.2
     map_random := fun accepted =>
       (Space.sigmaCopair fun _ : ι => QuasiBorel.Hom.identity Y.space).map_random accepted.2 },
   { monotone := by
       rintro ⟨key, first⟩ ⟨other, second⟩ ⟨same, below⟩
       simp only at same
       subst same
       exact below
     preserves := by
       intro chain increasing
       obtain ⟨key, values, valuesChain, rfl⟩ := CPO.sigma_chain_eq _ chain increasing
       exact congrArg Sigma.snd (CPO.sigma_sup_mk _ key values valuesChain increasing) }⟩

theorem constantTotal_apply (Y : Predomain.{u, v} source) (key : K.Carrier) (value : Y.space.Carrier) :
    constantTotal d Y ⟨key, value⟩ = value :=
  id rfl

end External

end PredomainFamily

end

end Probability.QuasiBorel.Domain
