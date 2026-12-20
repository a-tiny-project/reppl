module

public import Probability.Domain.Open
public import Probability.Domain.Recursive
public import Probability.QuasiBorel.Domain.Bilimit
public import Probability.QuasiBorel.Domain.Lifting
public import Probability.QuasiBorel.Domain.Regional

/-!
# Partial maps of predomains

Predomains here live over any measurable source; regions and their values,
over any source. A partial map `D ⇀ E` is a continuous map `D → lift E`. It is
defined on a region that is Scott-open and measurable along every random
element. Conversely, every Scott-open measurable region with a map from it is
the definedness of exactly one partial map, which fails off the region. Partial
maps compose by Kleisli extension and are ordered pointwise in the lift. With
total maps embedded along `up`, they form an expansion of the total category
(VKS §5.2), and Kleisli extension is a functor from partial to total maps.

The empty predomain is an ep-zero of partial maps. The embedding of a partial
embedding–projection pair is defined everywhere. A chain of partial pairs
lifts to a chain of total pairs between the lifts. Its bilimit is the total
bilimit of the lifted chain, refined to the sequences defined at some stage.
A sequence defined at one stage is defined at every later one, and the
approximations at the defined stages bound it. A mediating map between two
partial bilimits along total components is defined at every point, because
some approximation of the point is defined. So over an inhabited source partial
maps are a bilimit-compact expansion.

Inhabitation is needed. Over an empty source an empty predomain can accept the
empty random element while another rejects it, so an everywhere defined partial
map between them has no total counterpart. Total extraction, restriction, the
mediating maps and the compact expansion carry `Nonempty Ω`. Over an empty
source the mediating-totality condition fails, although the partial category
remains bilimit-compact (`compactExpansion_needs_inhabitant`).

Regional readings extend by the bottom. A region `B` is open over the probes of
a region `T` when its pullback along every probe of `T` is Scott-open and
measurable (`OpenOver`). A reading on `B` with pointed values then extends to
`T`: it is the reading where `B` holds and the bottom elsewhere
(`Regional.extendZero`). Along a probe it classifies the reading on the
pullback and extends strictly from the lift.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Predomain

public section

open Probability.Domain
open Probability.QuasiBorel.SFinite (withFailure)

universe u v w

variable {Ω : Type u}

/-! ### Regions -/

section Region

variable {source : Source Ω} {D : Predomain.{u, v} source}
  {E : Predomain.{u, w} source}

/-- A Scott-open region of `D`, as a refinement. -/
@[expose, reducible] def openRegion (region : D.space.Carrier → Prop)
    (scottOpen : D.order.ScottOpen region) : Refinement D :=
  ⟨region, D.order.scottOpen_admissible scottOpen⟩

open Classical in
/-- The values of a map from a region: the map inside, failure outside. -/
@[expose] noncomputable def classifiedValue (region : D.space.Carrier → Prop)
    (scottOpen : D.order.ScottOpen region)
    (morphism : Hom (Refine D (openRegion region scottOpen)) E) (point : D.space.Carrier) :
    Sum Unit E.space.Carrier :=
  if inside : region point then Sum.inr (morphism ⟨point, inside⟩) else Sum.inl ()

private theorem classifiedValue_inside {region : D.space.Carrier → Prop}
    {scottOpen : D.order.ScottOpen region}
    (morphism : Hom (Refine D (openRegion region scottOpen)) E)
    {point : D.space.Carrier} (inside : region point) :
    classifiedValue region scottOpen morphism point = Sum.inr (morphism ⟨point, inside⟩) :=
  dite_eq_left inside

private theorem classifiedValue_outside {region : D.space.Carrier → Prop}
    {scottOpen : D.order.ScottOpen region}
    (morphism : Hom (Refine D (openRegion region scottOpen)) E)
    {point : D.space.Carrier} (outside : ¬region point) :
    classifiedValue region scottOpen morphism point = Sum.inl () :=
  dite_eq_right outside

end Region

/-! ### Definedness -/

variable {source : Probability.Measure.Space Ω}

/-- The definedness region of a partial map `f : D → lift E`. -/
@[expose] def defined {D : Predomain.{u, v} (Source.ofMeasurable source)}
    {E : Predomain.{u, w} (Source.ofMeasurable source)}
    (morphism : Hom D (lift E)) (point : D.space.Carrier) : Prop :=
  (morphism point).isRight = true

variable {D : Predomain.{u, v} (Source.ofMeasurable source)}
  {E : Predomain.{u, w} (Source.ofMeasurable source)}

/-- Definedness is Scott-open. -/
theorem defined_scottOpen (morphism : Hom D (lift E)) : D.order.ScottOpen (defined morphism) := by
  refine ⟨fun below holds => liftLe_defined (D := E) (morphism.property.monotone below) holds, ?_⟩
  intro chain increasing holds
  refine Classical.byContradiction (fun none => ?_)
  have undefined : ∀ stage, morphism (chain stage) = Sum.inl () := fun stage => by
    cases value : morphism (chain stage) with
    | inl failed => cases failed; rfl
    | inr _ => exact (none ⟨stage, by unfold defined; rw [value]; rfl⟩).elim
  unfold defined at holds
  rw [morphism.property.preserves chain increasing, lift_sup_undefined _ _ undefined] at holds
  cases holds

/-- Definedness is measurable: its preimage under every random element is
measurable in `source`. -/
theorem defined_measurable (morphism : Hom D (lift E)) :
    D.space.toMeasurable.Measurable (defined morphism) :=
  fun accepted => isRight_measurable (morphism.val.map_random accepted)

/-- Over an inhabited source, a partial map defined everywhere is a total map.
An inhabited codomain needs no seed. -/
theorem exists_total [Nonempty Ω] (morphism : Hom D (lift E))
    (total : ∀ point, defined morphism point) :
    ∃ value : Hom D E, Hom.comp (up E) value = morphism := by
  by_cases inhabited : Nonempty E.space.Carrier
  · let read : QuasiBorel.Hom D.space E.space := QuasiBorel.Hom.comp
      (Space.copair (QuasiBorel.Hom.constant _ E.space (Classical.choice inhabited))
        (QuasiBorel.Hom.identity E.space)) morphism.val
    have restore : ∀ point, (Sum.inr (read point) : Sum Unit E.space.Carrier) = morphism point := by
      intro point
      have isDefined := total point
      unfold defined at isDefined
      change Sum.inr (Sum.elim _ (fun image => image) (morphism point)) = morphism point
      cases value : morphism point with
      | inl _ => rw [value] at isDefined; cases isDefined
      | inr _ => rfl
    refine ⟨⟨read, ⟨fun {lower upper} below => ?_, fun chain increasing => ?_⟩⟩, Hom.ext restore⟩
    · have image := morphism.property.monotone below
      rw [← restore lower, ← restore upper] at image
      exact image
    · apply Sum.inr.inj
      rw [restore, morphism.property.preserves chain increasing]
      exact (CPO.sup_congr _ _ _ (funext (fun stage => (restore (chain stage)).symm))).trans
        ((up E).property.preserves _ _).symm
  · have empty : D.space.Carrier → False := fun point =>
      inhabited ⟨definedValue (morphism point) (total point)⟩
    exact ⟨⟨⟨fun point => (empty point).elim,
        @fun random _ => (empty (random Classical.ofNonempty)).elim⟩,
      ⟨fun {lower} _ => (empty lower).elim, fun chain _ => (empty (chain 0)).elim⟩⟩,
      Hom.ext (fun point => (empty point).elim)⟩

/-! ### Classifying partial maps -/

variable {region : D.space.Carrier → Prop} {scottOpen : D.order.ScottOpen region}

/-- On a measurable region, a random element reads as a random partial value:
glue the map along the region with failure off it. -/
theorem classifiedValue_random (measurable : D.space.toMeasurable.Measurable region)
    (morphism : Hom (Refine D (openRegion region scottOpen)) E) {random : Ω → D.space.Carrier}
    (accepted : D.space.Random random) :
    (withFailure E.space).Random
      (fun seed => classifiedValue region scottOpen morphism (random seed)) := by
  classical
  by_cases somewhere : ∃ point, region point
  · obtain ⟨fallback, fallbackInside⟩ := somewhere
    have regionMeasurable : source.Measurable (fun seed => region (random seed)) :=
      measurable accepted
    let partition : Ω → Nat := fun seed => if region (random seed) then 1 else 0
    have partitionMeasurable : (Source.ofMeasurable source).Partition partition := by
      show ∀ index, source.Measurable (fun seed => partition seed = index)
      intro index
      match index with
      | 0 =>
          have equal : (fun seed => partition seed = 0) =
              Probability.Measure.Set.complement (fun seed => region (random seed)) :=
            Probability.Measure.Set.ext (fun seed => by
              by_cases inside : region (random seed) <;>
                simp [partition, inside, Probability.Measure.Set.complement])
          rw [equal]
          exact source.complement regionMeasurable
      | 1 =>
          have equal : (fun seed => partition seed = 1) = fun seed => region (random seed) :=
            Probability.Measure.Set.ext (fun seed => by
              by_cases inside : region (random seed) <;> simp [partition, inside])
          rw [equal]
          exact regionMeasurable
      | stage + 2 =>
          have equal : (fun seed => partition seed = stage + 2) = Probability.Measure.Set.empty :=
            Probability.Measure.Set.ext (fun seed => by
              by_cases inside : region (random seed) <;>
                simp [partition, inside, Probability.Measure.Set.empty])
          rw [equal]
          exact source.empty
    let inner : Ω → (Refine D (openRegion region scottOpen)).space.Carrier := fun seed =>
      if inside : region (random seed) then ⟨random seed, inside⟩ else ⟨fallback, fallbackInside⟩
    have innerRandom : (Refine D (openRegion region scottOpen)).space.Random inner := by
      have equal : (fun seed => (inner seed).val) = fun seed =>
          (fun index => if index = 1 then random else fun _ => fallback) (partition seed) seed := by
        funext seed
        by_cases inside : region (random seed) <;> simp [inner, partition, inside]
      change D.space.Random (fun seed => (inner seed).val)
      rw [equal]
      refine D.space.piecewise
        (branches := fun index => if index = 1 then random else fun _ => fallback)
        partitionMeasurable (fun index => ?_)
      by_cases one : index = 1
      · exact Eq.mpr (congrArg D.space.Random (ite_eq_left one)) accepted
      · exact Eq.mpr (congrArg D.space.Random (ite_eq_right one)) (D.space.constant fallback)
    have equal : (fun seed => classifiedValue region scottOpen morphism (random seed)) = fun seed =>
        (fun index => if index = 1 then (fun seed => Sum.inr (morphism (inner seed)))
          else fun _ => Sum.inl ()) (partition seed) seed := by
      funext seed
      by_cases inside : region (random seed)
      · rw [classifiedValue_inside morphism inside]
        simp [inner, partition, inside]
      · rw [classifiedValue_outside morphism inside]
        simp [partition, inside]
    rw [equal]
    refine (withFailure E.space).piecewise (branches := fun index =>
      if index = 1 then (fun seed => Sum.inr (morphism (inner seed))) else fun _ => Sum.inl ())
      partitionMeasurable (fun index => ?_)
    by_cases one : index = 1
    · exact Eq.mpr (congrArg (withFailure E.space).Random (ite_eq_left one))
        (SumRandom.inr (morphism.val.map_random innerRandom))
    · exact Eq.mpr (congrArg (withFailure E.space).Random (ite_eq_right one))
        ((withFailure E.space).constant (Sum.inl ()))
  · have equal : (fun seed => classifiedValue region scottOpen morphism (random seed)) =
        fun _ => Sum.inl () :=
      funext (fun seed => classifiedValue_outside morphism (fun inside => somewhere ⟨_, inside⟩))
    rw [equal]
    exact (withFailure E.space).constant (Sum.inl ())

/-- A map from a Scott-open region, extended by failure, is continuous: a chain
whose supremum lies in the region lies in it from some stage on. -/
theorem classifiedValue_continuous (morphism : Hom (Refine D (openRegion region scottOpen)) E) :
    D.order.Continuous (lift E).order (classifiedValue region scottOpen morphism) := by
  refine ⟨fun {lower upper} below => ?_, fun chain increasing => ?_⟩
  · by_cases inside : region lower
    · rw [classifiedValue_inside morphism inside,
        classifiedValue_inside morphism (scottOpen.1 below inside)]
      exact morphism.property.monotone (show (Refine D (openRegion region scottOpen)).order.le
        ⟨lower, inside⟩ ⟨upper, scottOpen.1 below inside⟩ from below)
    · rw [classifiedValue_outside morphism inside]
      exact (liftPointed E).below _
  · by_cases inside : region (D.order.sup chain increasing)
    · obtain ⟨offset, start⟩ := scottOpen.2 chain increasing inside
      have later : ∀ index, region (chain (index + offset)) := fun index =>
        scottOpen.1 (increasing _ _ (Nat.le_add_left offset index)) start
      let tail : Nat → (Refine D (openRegion region scottOpen)).space.Carrier := fun index =>
        ⟨chain (index + offset), later index⟩
      have tailChain : (Refine D (openRegion region scottOpen)).order.Chain tail :=
        fun _ _ before => increasing _ _ (Nat.add_le_add_right before offset)
      have point : (⟨D.order.sup chain increasing, inside⟩ :
          (Refine D (openRegion region scottOpen)).space.Carrier) =
          (Refine D (openRegion region scottOpen)).order.sup tail tailChain :=
        Subtype.ext (D.order.sup_shift chain increasing offset)
      rw [classifiedValue_inside morphism inside]
      calc _
          = up E (morphism ((Refine D (openRegion region scottOpen)).order.sup tail tailChain)) :=
            congrArg (fun value => up E (morphism value)) point
        _ = up E (E.order.sup (fun index => morphism (tail index)) _) :=
            congrArg (up E) (morphism.property.preserves tail tailChain)
        _ = (lift E).order.sup (fun index => up E (morphism (tail index))) _ :=
            (up E).property.preserves _ _
        _ = (lift E).order.sup
              (fun index => classifiedValue region scottOpen morphism (chain (index + offset))) _ :=
            CPO.sup_congr _ _ _ (funext (fun index =>
              (classifiedValue_inside morphism (later index)).symm))
        _ = _ := ((lift E).order.sup_shift
              (fun index => classifiedValue region scottOpen morphism (chain index)) _ offset).symm
    · have outside : ∀ index, ¬region (chain index) := fun index holds =>
        inside (scottOpen.1 (D.order.below_sup chain increasing index) holds)
      rw [classifiedValue_outside morphism inside]
      exact (lift_sup_undefined _ _
        (fun index => classifiedValue_outside morphism (outside index))).symm

variable (region scottOpen)

/-- The partial map defined exactly on a Scott-open measurable region by a map
from the region. -/
@[expose] noncomputable def classify (measurable : D.space.toMeasurable.Measurable region)
    (morphism : Hom (Refine D (openRegion region scottOpen)) E) : Hom D (lift E) :=
  ⟨⟨classifiedValue region scottOpen morphism,
    fun accepted => classifiedValue_random measurable morphism accepted⟩,
    classifiedValue_continuous morphism⟩

variable {region scottOpen}

/-- `classify` is defined exactly on its region. -/
theorem defined_classify (measurable : D.space.toMeasurable.Measurable region)
    (morphism : Hom (Refine D (openRegion region scottOpen)) E) (point : D.space.Carrier) :
    defined (classify region scottOpen measurable morphism) point ↔ region point := by
  by_cases inside : region point
  · exact ⟨fun _ => inside, fun _ => by
      unfold defined
      change (classifiedValue region scottOpen morphism point).isRight = true
      rw [classifiedValue_inside morphism inside]
      rfl⟩
  · refine ⟨fun isDefined => ?_, fun holds => (inside holds).elim⟩
    unfold defined at isDefined
    change (classifiedValue region scottOpen morphism point).isRight = true at isDefined
    rw [classifiedValue_outside morphism inside] at isDefined
    cases isDefined

/-- `classify` agrees with its map inside the region. -/
theorem classify_inside (measurable : D.space.toMeasurable.Measurable region)
    (morphism : Hom (Refine D (openRegion region scottOpen)) E) {point : D.space.Carrier}
    (inside : region point) :
    classify region scottOpen measurable morphism point = up E (morphism ⟨point, inside⟩) :=
  classifiedValue_inside morphism inside

/-- The definedness region of a partial map, as a refinement. -/
abbrev definedRegion (morphism : Hom D (lift E)) : Refinement D :=
  openRegion (defined morphism) (defined_scottOpen morphism)

/-- Over an inhabited source, a partial map restricted to its definedness
region is total. -/
@[expose] noncomputable def restrict [Nonempty Ω] (morphism : Hom D (lift E)) :
    Hom (Refine D (definedRegion morphism)) E :=
  Classical.choose (exists_total (Hom.comp morphism (forget D (definedRegion morphism)))
    (fun point => point.property))

/-- The restriction, made partial again, is the map on its definedness region. -/
theorem up_restrict [Nonempty Ω] (morphism : Hom D (lift E)) :
    Hom.comp (up E) (restrict morphism) = Hom.comp morphism (forget D (definedRegion morphism)) :=
  Classical.choose_spec (exists_total (Hom.comp morphism (forget D (definedRegion morphism)))
    (fun point => point.property))

/-- Over an inhabited source, every partial map is classified by its
definedness region and its restriction there. -/
theorem classify_restrict [Nonempty Ω] (morphism : Hom D (lift E)) :
    classify (defined morphism) (defined_scottOpen morphism) (defined_measurable morphism)
      (restrict morphism) = morphism := by
  apply Hom.ext
  intro point
  by_cases inside : defined morphism point
  · rw [classify_inside _ _ inside]
    exact congrArg (fun image : Hom (Refine D (definedRegion morphism)) (lift E) =>
      image ⟨point, inside⟩) (up_restrict morphism)
  · change classifiedValue _ _ _ point = morphism point
    rw [classifiedValue_outside _ inside]
    cases value : morphism point with
    | inl failed => cases failed; rfl
    | inr _ => exact (inside (by unfold defined; rw [value]; rfl)).elim

/-- Restricting a classified map recovers the map. -/
theorem restrict_classify [Nonempty Ω] (measurable : D.space.toMeasurable.Measurable region)
    (morphism : Hom (Refine D (openRegion region scottOpen)) E) (point : D.space.Carrier)
    (isDefined : defined (classify region scottOpen measurable morphism) point) :
    restrict (classify region scottOpen measurable morphism) ⟨point, isDefined⟩ =
      morphism ⟨point, (defined_classify measurable morphism point).mp isDefined⟩ := by
  have image := congrArg (fun image : Hom (Refine D (definedRegion
      (classify region scottOpen measurable morphism))) (lift E) => image ⟨point, isDefined⟩)
    (up_restrict (classify region scottOpen measurable morphism))
  change Sum.inr _ = classify region scottOpen measurable morphism point at image
  rw [classify_inside measurable morphism
    ((defined_classify measurable morphism point).mp isDefined)] at image
  exact Sum.inr.inj image

/-! ### The partial-map category -/

variable (source) in
/-- Partial maps `D ⇀ E` as total maps `D → lift E`, composed by Kleisli
extension and ordered pointwise in the lift. -/
@[expose, reducible] noncomputable def partialCategory :
    OrderCategory.{max u (v + 1), v} (Predomain.{u, v} (Source.ofMeasurable source)) where
  Hom := fun D E => Hom D (lift E)
  order := fun D E => homOrder D (lift E)
  identity := fun D => up D
  comp := fun after before => Hom.comp (kleisli after) before
  identity_left := fun morphism => by
    change Hom.comp (kleisli (up _)) morphism = morphism
    rw [kleisli_up]
    exact Hom.identity_left morphism
  identity_right := fun morphism => kleisli_comp_up morphism
  comp_assoc := fun last middle initial => by
    change Hom.comp (kleisli (Hom.comp (kleisli last) middle)) initial =
      Hom.comp (kleisli last) (Hom.comp (kleisli middle) initial)
    rw [← kleisli_comp, Hom.comp_assoc]
  comp_continuous_left := fun before =>
    ((totalCategory (Source.ofMeasurable source)).comp_continuous_left before).comp
      (kleisli_continuous _ _)
  comp_continuous_right := fun after =>
    (totalCategory (Source.ofMeasurable source)).comp_continuous_right (kleisli after)

variable (source) in
/-- `J f = up ∘ f`: total maps as partial maps. -/
@[expose] noncomputable def expansion :
    Expansion.{max u (v + 1), v, v} (Predomain.{u, v} (Source.ofMeasurable source)) where
  total := totalCategory (Source.ofMeasurable source)
  expanded := partialCategory source
  embed := fun morphism => Hom.comp (up _) morphism
  embed_identity := fun D => Hom.identity_right (up D)
  embed_comp := fun after before => by
    change Hom.comp (up _) (Hom.comp after before) =
      Hom.comp (kleisli (Hom.comp (up _) after)) (Hom.comp (up _) before)
    rw [← Hom.comp_assoc (kleisli _) (up _) before, kleisli_comp_up]
    exact (Hom.comp_assoc _ _ _).symm
  embed_le_iff := fun _ _ => Iff.rfl
  embed_continuous := fun _ target =>
    ⟨fun below point => below point,
      fun _ _ => Hom.ext (fun _ => (up target).property.preserves _ _)⟩

variable (source) in
/-- The Kleisli functor `L : pD → D`, `X ↦ lift X`, `f ↦ kleisli f`. Only its
functor laws are claimed. -/
@[expose] noncomputable def liftFunctor :
    OrderFunctor (partialCategory.{u, v} source) (totalCategory (Source.ofMeasurable source)) where
  obj := lift
  map := fun morphism => kleisli morphism
  map_identity := fun D => kleisli_up D
  map_comp := fun after before => (kleisli_comp before after).symm

variable (source) in
theorem liftFunctor_locallyContinuous : (liftFunctor.{u, v} source).LocallyContinuous :=
  fun domain codomain => kleisli_continuous domain codomain

/-! ### The ep-zero -/

variable (source) in
/-- The empty predomain is an ep-zero of partial maps. -/
theorem initial_isEPZero :
    (partialCategory.{u, v} source).IsEPZero (initial (Source.ofMeasurable source)) := by
  have toLift : ∀ (domain codomain : Predomain.{u, v} (Source.ofMeasurable source))
      (left right : Hom domain (lift (initial (Source.ofMeasurable source)))), left = right :=
    fun _ _ left right => Hom.ext (fun point => by
      cases value : left point with
      | inl failed =>
          cases failed
          cases other : right point with
          | inl failed => cases failed; rfl
          | inr impossible => exact impossible.elim
      | inr impossible => exact impossible.elim)
  refine ⟨fun target => ⟨⟨⟨Space.initiate _, ⟨fun {lower} _ => lower.elim,
      fun chain _ => (chain 0).elim⟩⟩⟩, fun left right => Hom.ext (fun point => point.elim)⟩,
    fun object => ⟨⟨Hom.constant _ _ (liftPointed (initial (Source.ofMeasurable source))).bottom⟩,
      toLift object object⟩, ?_⟩
  intro object into out point
  change (lift object).order.le (kleisli into (out point)) (up object point)
  cases value : out point with
  | inl failed => cases failed; exact True.intro
  | inr impossible => exact impossible.elim

/-! ### Partial embedding–projection pairs -/

/-- The embedding of a partial pair is defined everywhere. -/
theorem embed_defined {domain codomain : Predomain.{u, v} (Source.ofMeasurable source)}
    (pair : (partialCategory source).EmbeddingProjection domain codomain)
    (point : domain.space.Carrier) :
    defined pair.embed point := by
  have restore := congrArg (fun morphism : Hom domain (lift domain) => morphism point)
    pair.project_embed
  change kleisli pair.project (pair.embed point) = Sum.inr point at restore
  unfold defined
  cases value : pair.embed point with
  | inl failed =>
      rw [value] at restore
      cases failed
      change (Sum.inl () : Sum Unit domain.space.Carrier) = Sum.inr point at restore
      cases restore
  | inr _ => rfl

/-! ### Bilimits of partial pairs -/

namespace PartialBilimit

variable (chain : (partialCategory.{u, v} source).Chain)

/-- Kleisli extension is locally monotone. -/
theorem liftMonotone {domain codomain : Predomain.{u, v} (Source.ofMeasurable source)}
    (left right : (partialCategory source).Hom domain codomain)
    (below : (partialCategory source).le left right) :
    (totalCategory (Source.ofMeasurable source)).le ((liftFunctor source).map left)
      ((liftFunctor source).map right) :=
  (kleisli_continuous domain codomain).monotone below

/-- The chain of total pairs between the lifts. -/
noncomputable abbrev lifted : (totalCategory (Source.ofMeasurable source)).Chain :=
  chain.map (liftFunctor source) liftMonotone

/-- Sequences of the lifted bilimit that are defined at some stage. They are
closed under chain suprema, because a defined stage stays defined above. -/
@[expose] noncomputable def definedSomewhere : Refinement (Bilimit.apex (lifted chain)) where
  holds := fun sequence => ∃ index, (sequence.val index).isRight = true
  closed := fun sequences increasing holds => by
    obtain ⟨index, isDefined⟩ := holds 0
    exact ⟨index, liftLe_defined (D := chain.obj index)
      ((Bilimit.apex (lifted chain)).order.below_sup sequences increasing 0 index) isDefined⟩

/-- The apex: lifted compatible sequences defined at some stage. -/
noncomputable abbrev apex : Predomain.{u, v} (Source.ofMeasurable source) :=
  Refine (Bilimit.apex (lifted chain)) (definedSomewhere chain)

/-- A sequence defined at one stage is defined at every later stage. -/
theorem defined_after (point : (apex chain).space.Carrier) {index : Nat}
    (isDefined : (point.val.val index).isRight = true) :
    ∀ extra, (point.val.val (index + extra)).isRight = true
  | 0 => isDefined
  | extra + 1 => by
      have previous := defined_after point isDefined extra
      have compatible := point.val.property (index + extra)
      change kleisli (chain.step (index + extra)).project (point.val.val (index + extra + 1)) =
        point.val.val (index + extra) at compatible
      cases value : point.val.val (index + extra + 1) with
      | inl failed =>
          rw [value] at compatible
          cases failed
          rw [← compatible] at previous
          cases previous
      | inr _ => rfl

/-- The embedding at one stage: the generated sequence, defined at that stage. -/
@[expose] noncomputable def embed (index : Nat) : Hom (chain.obj index) (lift (apex chain)) :=
  Hom.comp (up (apex chain)) (refine (Hom.comp (Bilimit.embed (lifted chain) index)
    (up (chain.obj index))) (fun point => ⟨index, by
      have same := congrArg (fun morphism : (totalCategory (Source.ofMeasurable source)).Hom _ _ =>
        morphism (up (chain.obj index) point)) ((lifted chain).reach_self index)
      change ((lifted chain).reach index index (up (chain.obj index) point)).isRight = true
      rw [same]
      rfl⟩))

/-- Reading one stage, possibly undefined. -/
@[expose] noncomputable def project (index : Nat) : Hom (apex chain) (lift (chain.obj index)) :=
  Hom.comp (Bilimit.project (lifted chain) index) (forget _ (definedSomewhere chain))

/-- The legs of the partial bilimit. -/
@[expose] noncomputable def leg (index : Nat) :
    (partialCategory source).EmbeddingProjection (chain.obj index) (apex chain) where
  embed := embed chain index
  project := project chain index
  project_embed := Hom.ext (fun point =>
    congrArg (fun morphism : (totalCategory (Source.ofMeasurable source)).Hom _ _ =>
      morphism (up (chain.obj index) point)) (Bilimit.leg (lifted chain) index).project_embed)
  embed_project := fun point => by
    change (lift (apex chain)).order.le (kleisli (embed chain index) (point.val.val index))
      (up (apex chain) point)
    cases value : point.val.val index with
    | inl failed => cases failed; exact True.intro
    | inr image =>
        have below := (Bilimit.leg (lifted chain) index).embed_project point.val
        change (Bilimit.apex (lifted chain)).order.le
          (Bilimit.embed (lifted chain) index (point.val.val index)) point.val at below
        rw [value] at below
        exact below

/-- The partial bilimit cocone. -/
@[expose] noncomputable def cocone : (partialCategory source).Cocone chain where
  apex := apex chain
  leg := leg chain
  embed_compatible := fun index => Hom.ext (fun point => by
    have isDefined := embed_defined (chain.step index) point
    have compatible := congrArg
      (fun morphism : (totalCategory (Source.ofMeasurable source)).Hom _ _ =>
        morphism (up (chain.obj index) point))
      ((Bilimit.cocone (lifted chain)).embed_compatible index)
    change Bilimit.embed (lifted chain) (index + 1) ((chain.step index).embed point) =
      Bilimit.embed (lifted chain) index (up (chain.obj index) point) at compatible
    change kleisli (embed chain (index + 1)) ((chain.step index).embed point) =
      embed chain index point
    unfold defined at isDefined
    cases value : (chain.step index).embed point with
    | inl _ => rw [value] at isDefined; cases isDefined
    | inr next =>
        rw [value] at compatible
        exact congrArg Sum.inr (Subtype.ext compatible))
  project_compatible := fun index => Hom.ext (fun point => point.val.property index)

/-- Lifted sequences defined at some stage form a bilimit of partial pairs. -/
theorem isBilimit : (cocone chain).IsBilimit := by
  intro bound above point
  obtain ⟨start, isDefined⟩ := point.property
  have atStart := above start point
  change (lift (apex chain)).order.le (kleisli (embed chain start) (point.val.val start))
    (bound point) at atStart
  cases value : point.val.val start with
  | inl _ => rw [value] at isDefined; cases isDefined
  | inr _ =>
      rw [value] at atStart
      cases boundValue : bound point with
      | inl _ => rw [boundValue] at atStart; exact atStart.elim
      | inr image =>
          change (Bilimit.apex (lifted chain)).order.le point.val image.val
          have total := OrderCategory.Cocone.sup_approximation (Bilimit.isBilimit (lifted chain))
          have identity := congrArg
            (fun morphism : (totalCategory (Source.ofMeasurable source)).Hom _ _ =>
              morphism point.val) total
          change (Bilimit.apex (lifted chain)).order.sup
            (fun index => (Bilimit.cocone (lifted chain)).approximation index point.val)
            (fun first second order =>
              (Bilimit.cocone (lifted chain)).approximation_chain.1 first second order point.val) =
              point.val at identity
          rw [← identity]
          refine (Bilimit.apex (lifted chain)).order.sup_least _ _ _ (fun index => ?_)
          refine (Bilimit.apex (lifted chain)).order.trans
            ((Bilimit.cocone (lifted chain)).approximation_chain.1 index (index + start)
              (Nat.le_add_right index start) point.val) ?_
          have later := defined_after chain point isDefined index
          rw [Nat.add_comm start index] at later
          have bounded := above (index + start) point
          change (lift (apex chain)).order.le
            (kleisli (embed chain (index + start)) (point.val.val (index + start)))
            (bound point) at bounded
          change (Bilimit.apex (lifted chain)).order.le
            (Bilimit.embed (lifted chain) (index + start) (point.val.val (index + start)))
            image.val
          rw [boundValue] at bounded
          cases stage : point.val.val (index + start) with
          | inl _ => rw [stage] at later; cases later
          | inr _ =>
              rw [stage] at bounded
              exact bounded

end PartialBilimit

variable (source) in
/-- Partial maps of predomains are bilimit-compact, with the empty predomain as
ep-zero. -/
@[expose] noncomputable def partialCompact : (partialCategory.{u, v} source).BilimitCompact where
  zero := initial (Source.ofMeasurable source)
  zero_isEPZero := initial_isEPZero source
  bilimit := PartialBilimit.cocone
  bilimit_isBilimit := PartialBilimit.isBilimit

/-- Over an inhabited source, the mediating map between two partial bilimits
along total components is total: at every point some approximation is
defined, and so is the matching stage of the mediating supremum. -/
theorem mediating_total [Nonempty Ω] {first second : (partialCategory.{u, v} source).Chain}
    {firstCocone : (partialCategory source).Cocone first}
    {secondCocone : (partialCategory source).Cocone second}
    (firstBilimit : firstCocone.IsBilimit)
    (components : ∀ index, Hom (first.obj index) (second.obj index))
    (increasing : ((partialCategory source).order firstCocone.apex secondCocone.apex).Chain
      (fun index => (partialCategory source).comp (secondCocone.leg index).embed
        ((partialCategory source).comp (Hom.comp (up _) (components index))
          (firstCocone.leg index).project))) :
    ∃ mediating : Hom firstCocone.apex secondCocone.apex,
      Hom.comp (up _) mediating = ((partialCategory source).order _ _).sup _ increasing := by
    refine exists_total _ (fun point => ?_)
    obtain ⟨index, isDefined⟩ : ∃ index,
        (firstCocone.approximation index point).isRight = true := by
      refine Classical.byContradiction (fun none => ?_)
      have undefined : ∀ index, firstCocone.approximation index point = Sum.inl () :=
        fun index => by
          cases value : firstCocone.approximation index point with
          | inl failed => cases failed; rfl
          | inr _ => exact (none ⟨index, by rw [value]; rfl⟩).elim
      have identity := congrArg (fun morphism : Hom _ (lift _) => morphism point)
        (OrderCategory.Cocone.sup_approximation firstBilimit)
      change (lift firstCocone.apex).order.sup
        (fun index => firstCocone.approximation index point)
        (fun first second order => firstCocone.approximation_chain.1 first second order point) =
          Sum.inr point at identity
      rw [lift_sup_undefined _ _ undefined] at identity
      cases identity
    have term : (((partialCategory source).comp (secondCocone.leg index).embed
        ((partialCategory source).comp (Hom.comp (up _) (components index))
          (firstCocone.leg index).project)) point).isRight = true := by
      change (kleisli (firstCocone.leg index).embed
        ((firstCocone.leg index).project point)).isRight = true at isDefined
      change (kleisli (secondCocone.leg index).embed
        (kleisli (Hom.comp (up _) (components index))
          ((firstCocone.leg index).project point))).isRight = true
      cases value : (firstCocone.leg index).project point with
      | inl failed =>
          rw [value] at isDefined
          cases failed
          cases isDefined
      | inr image => exact embed_defined (secondCocone.leg index) (components index image)
    exact liftLe_defined (D := secondCocone.apex)
      (((partialCategory source).order _ _).below_sup _ increasing index point) term

variable (source) in
/-- Over an inhabited source, partial maps of predomains are a bilimit-compact
expansion of total maps. -/
@[expose] noncomputable def compactExpansion [Nonempty Ω] :
    BilimitCompactExpansion.{max u (v + 1), v, v}
      (Predomain.{u, v} (Source.ofMeasurable source)) where
  toExpansion := expansion source
  compact := partialCompact source
  mediating_total := fun _ _ _ _ firstBilimit _ components _ _ increasing =>
    mediating_total firstBilimit components increasing

variable (source) in
theorem compactExpansion_toExpansion [Nonempty Ω] :
    (compactExpansion.{u, v} source).toExpansion = expansion source := rfl

variable (source) in
theorem compactExpansion_zero [Nonempty Ω] :
    (compactExpansion.{u, v} source).compact.zero = initial (Source.ofMeasurable source) := rfl

variable (source) in
/-- Over an empty source, `mediating_total` fails, and with it `compactExpansion`:
the expansion of partial maps carries no bilimit-compact structure, although
`partialCategory` is bilimit-compact (`partialCompact`). The constant chains at
`initial` have bilimits with apexes the empty predomain accepting the empty
random element and `initial`, which rejects it. Their mediating map along
identity components would be a total map from the first to the second. -/
theorem compactExpansion_needs_inhabitant (empty : ¬ Nonempty Ω) :
    ¬ ∃ compact : BilimitCompactExpansion.{max u (v + 1), v, v}
        (Predomain.{u, v} (Source.ofMeasurable source)),
      compact.toExpansion = expansion source := by
  rintro ⟨⟨toExpansion, _, mediating⟩, equal⟩
  change toExpansion = expansion source at equal
  subst equal
  let K := partialCategory.{u, v} source
  let rejecting := initial.{u, v} (Source.ofMeasurable source)
  let accepting : Predomain.{u, v} (Source.ofMeasurable source) :=
    discrete (Space.unrestricted (Source.ofMeasurable source) PEmpty.{v + 1})
  have unique : ∀ {D E : Predomain.{u, v} (Source.ofMeasurable source)}
      (_ : D.space.Carrier → False) (left right : Hom D E), left = right :=
    fun absurd _ _ => Hom.ext (fun point => (absurd point).elim)
  have below : ∀ {D E : Predomain.{u, v} (Source.ofMeasurable source)}
      (_ : D.space.Carrier → False) (left right : K.Hom D E), K.le left right :=
    fun absurd left right => unique absurd left right ▸ K.le_refl left
  have rejectingEmpty : rejecting.space.Carrier → False := fun point => point.elim
  have acceptingEmpty : accepting.space.Carrier → False := fun point => point.elim
  let nowhere : ∀ D E : Predomain.{u, v} (Source.ofMeasurable source), K.Hom D E :=
    fun D E => Hom.constant D (lift E) (Sum.inl ())
  let pair : K.EmbeddingProjection rejecting accepting :=
    { embed := nowhere _ _
      project := nowhere _ _
      project_embed := unique rejectingEmpty _ _
      embed_project := below acceptingEmpty _ _ }
  let chain : K.Chain := ⟨fun _ => rejecting, fun _ => OrderCategory.EmbeddingProjection.identity K rejecting⟩
  let first : K.Cocone chain :=
    { apex := accepting
      leg := fun _ => pair
      embed_compatible := fun _ => unique rejectingEmpty _ _
      project_compatible := fun _ => unique acceptingEmpty _ _ }
  let second : K.Cocone chain :=
    { apex := rejecting
      leg := fun _ => OrderCategory.EmbeddingProjection.identity K rejecting
      embed_compatible := fun _ => unique rejectingEmpty _ _
      project_compatible := fun _ => unique rejectingEmpty _ _ }
  obtain ⟨total, _⟩ := mediating chain chain first second
    (fun bound _ => below acceptingEmpty _ bound)
    (fun bound _ => below rejectingEmpty _ bound)
    (fun _ => Hom.identity rejecting)
    (fun _ => unique rejectingEmpty _ _)
    (fun _ => unique rejectingEmpty _ _)
    (fun _ _ _ => below acceptingEmpty _ _)
  exact total.val.map_random (random := fun seed => (empty ⟨seed⟩).elim) True.intro

end

end Probability.QuasiBorel.Domain.Predomain

namespace Probability.QuasiBorel.Domain

public section

open Probability.Domain
open Predomain

universe u v y q

variable {Ω : Type u} {source : Probability.Measure.Space Ω}

/-! ### Zero extension of regional readings -/

/-- `B` is open over the probes of `T`: along every probe of `T`, the pullback
of `B` is Scott-open and measurable. -/
def OpenOver {D : Predomain.{u, v} (Source.ofMeasurable source)} (T B : Region D) : Prop :=
  ∀ {E : Predomain.{u, q} (Source.ofMeasurable source)} (probe : Probe T E),
    E.order.ScottOpen (fun point => B (probe.map point)) ∧
      E.space.toMeasurable.Measurable (fun point => B (probe.map point))

theorem openOver_iff {D : Predomain.{u, v} (Source.ofMeasurable source)} (T B : Region D) :
    OpenOver.{u, v, q} T B ↔
      ∀ {E : Predomain.{u, q} (Source.ofMeasurable source)} (probe : Probe T E),
        E.order.ScottOpen (fun point => B (probe.map point)) ∧
          E.space.toMeasurable.Measurable (fun point => B (probe.map point)) :=
  Iff.rfl

namespace Regional

variable {D : Predomain.{u, v} (Source.ofMeasurable source)} {T B : Region D}
  {Y : Predomain.{u, y} (Source.ofMeasurable source)}

open Classical in
/-- The zero extension of a reading on `B` to `T`: the reading where `B` holds
and the bottom elsewhere. Along a probe of `T` it classifies the reading on the
pullback of `B`, then extends strictly from `lift Y` to `Y`. -/
noncomputable def extendZero (pointed : Pointed Y.order) (opens : OpenOver.{u, v, q} T B)
    (reading : Regional.{u, v, y, q} B Y) : Regional.{u, v, y, q} T Y where
  value point := if holds : B point.val then reading.value ⟨point.val, holds⟩ else pointed.bottom
  along := fun {E} probe => by
    obtain ⟨scottOpen, measurable⟩ := opens probe
    let inside : Probe B (Refine E (openRegion (fun point => B (probe.map point)) scottOpen)) :=
      ⟨Hom.comp probe.map (forget E _), fun point => point.property⟩
    refine IsHom.congr (fun point => ?_)
      (Hom.isHom (Hom.comp (Predomain.extend pointed (Hom.identity Y))
        (classify _ scottOpen measurable (reading.read inside))))
    show Predomain.extend pointed (Hom.identity Y)
        (classify _ scottOpen measurable (reading.read inside) point) = _
    by_cases holds : B (probe.at_ point).val
    · have inB : B (probe.map point) := Probe.at_val probe point ▸ holds
      rw [dite_eq_left holds, classify_inside measurable _ inB, Predomain.extend_up]
      exact (read_apply reading inside ⟨point, inB⟩).trans (congrArg reading.value
        (Subtype.ext ((Probe.at_val inside _).trans (Probe.at_val probe point).symm)))
    · have notB : ¬B (probe.map point) := fun inB => holds ((Probe.at_val probe point).symm ▸ inB)
      have failure : classify _ scottOpen measurable (reading.read inside) point =
          (liftPointed Y).bottom :=
        classifiedValue_outside (reading.read inside) notB
      rw [failure, dite_eq_right holds]
      exact Predomain.extend_failure pointed (Hom.identity Y)

/-- Where `B` holds, the zero extension is the reading. -/
theorem extendZero_inside (pointed : Pointed Y.order) (opens : OpenOver.{u, v, q} T B)
    (reading : Regional.{u, v, y, q} B Y) (point : {d // T d}) (holds : B point.val) :
    (extendZero pointed opens reading).value point = reading.value ⟨point.val, holds⟩ :=
  dite_eq_left holds

/-- Where `B` fails, the zero extension is the bottom. -/
theorem extendZero_outside (pointed : Pointed Y.order) (opens : OpenOver.{u, v, q} T B)
    (reading : Regional.{u, v, y, q} B Y) (point : {d // T d}) (fails : ¬B point.val) :
    (extendZero pointed opens reading).value point = pointed.bottom :=
  dite_eq_right fails

end Regional

end

end Probability.QuasiBorel.Domain
