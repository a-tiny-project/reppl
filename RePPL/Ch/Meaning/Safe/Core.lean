module

public import RePPL.Ch.Meaning.Space.Data
public import RePPL.Ch.Meaning.Space.Values
public import RePPL.Ch.Meaning.Space.Fold
public import RePPL.Ch.Meaning.Space.RecursiveMemo
public import RePPL.Ch.Meaning.Space.Rank
public import RePPL.Ch.Meaning.Space.Ranking
public import RePPL.Ch.Syntax.Binding.PartialRenaming
public import Probability.QuasiBorel.SFinite.Glue
public import Probability.QuasiBorel.SFinite.Iteration.Cases
public import Probability.QuasiBorel.SFinite.Iteration.Transfer
meta import Trust.Claim

public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe

open Probability Probability.QuasiBorel

/-- A subset of valid parameter environments on which a model or expression is
interpreted, allowing semantic guarantees to be scoped to inputs where support
conditions or loop invariants hold.

Formally, `Region context` is a `Measure.Set` over
`(Space.Types.environment context).Carrier`. A region itself needs no
measurability proof, while continuation regions of `bind` and state invariants
of `fix` require measurability where laws are glued across them. -/
abbrev Region (context : Syntax.Core.Ctx) : Type :=
  Measure.Set (Space.Types.environment context).Carrier

/-- The random source has a sample, which the case payloads use as an anchor. -/
instance : Nonempty Measure.Real.Carrier := ⟨Real.Construction.Dedekind.zero⟩

namespace Region

variable {context : Syntax.Core.Ctx}

/-- The subspace of the environments a region holds. -/
@[reducible, expose] noncomputable def space (region : Region context) : Space Space.Types.randomSource :=
  (Space.Types.environment context).subtype region

/-- The inclusion of a region's environments into the context's. -/
@[reducible, expose] noncomputable def inclusion (region : Region context) :
    Hom region.space (Space.Types.environment context) :=
  (Space.Types.environment context).subtypeVal region

/-- A region under a binder: every value of the binder at every environment of
the region. -/
@[reducible, expose] def extend (region : Region context) (argument : Syntax.Type.Ty) :
    Region (argument :: context) :=
  fun point => region point.2

/-- A binder's value paired with an environment of the region, as an
environment of the extended region. -/
@[trust_claim, expose] noncomputable def extendMap (region : Region context) (argument : Syntax.Type.Ty) :
    Hom (Space.product (Space.Types.space argument) region.space) (region.extend argument).space :=
  Hom.subtypeLift (Space.productMap (Hom.identity _) region.inclusion) _
    (fun point => point.2.property)

/-- The environments of a region where a set of its subspace's points lies. -/
@[expose] def restrict (region : Region context) (part : Measure.Set region.space.Carrier) : Region context :=
  fun point => ∃ member : region point, part ⟨point, member⟩

/-- A point of the part, as an environment of the restricted region. -/
@[trust_claim, expose] noncomputable def restrictMap (region : Region context)
    (part : Measure.Set region.space.Carrier) :
    Hom (region.space.subtype part) (region.restrict part).space :=
  Hom.subtypeLift (Hom.comp region.inclusion (region.space.subtypeVal part)) _
    (fun point => ⟨point.val.property, point.property⟩)

/-- The binder environments a case branch reads: each scrutinee payload of the
branch's side, paired with the environment that produced it. -/
@[expose] def leftCases {left right : Syntax.Type.Ty} (region : Region context)
    (scrutinee : Hom region.space (Space.Types.space (.sum left right))) :
    Region (left :: context) :=
  fun point => ∃ member : region point.2, scrutinee ⟨point.2, member⟩ = .inl point.1

/-- The right-hand counterpart of `leftCases`. -/
@[expose] def rightCases {left right : Syntax.Type.Ty} (region : Region context)
    (scrutinee : Hom region.space (Space.Types.space (.sum left right))) :
    Region (right :: context) :=
  fun point => ∃ member : region point.2, scrutinee ⟨point.2, member⟩ = .inr point.1

/-- A left payload with its environment, as an environment of `leftCases`. -/
@[trust_claim, expose] noncomputable def leftCasesMap {left right : Syntax.Type.Ty}
    (region : Region context) (scrutinee : Hom region.space (Space.Types.space (.sum left right))) :
    Hom (region.space.subtype (Hom.leftRegion scrutinee)) (region.leftCases scrutinee).space :=
  Hom.subtypeLift
    (Space.pair (Hom.leftPart scrutinee) (Hom.comp region.inclusion (region.space.subtypeVal _))) _
    (fun point => ⟨point.val.property, Hom.leftPayload_spec scrutinee point⟩)

/-- A right payload with its environment, as an environment of `rightCases`. -/
@[trust_claim, expose] noncomputable def rightCasesMap {left right : Syntax.Type.Ty}
    (region : Region context) (scrutinee : Hom region.space (Space.Types.space (.sum left right))) :
    Hom (region.space.subtype (Hom.rightRegion scrutinee)) (region.rightCases scrutinee).space :=
  Hom.subtypeLift
    (Space.pair (Hom.rightPart scrutinee) (Hom.comp region.inclusion (region.space.subtypeVal _))) _
    (fun point => ⟨point.val.property, Hom.rightPayload_spec scrutinee point⟩)

/-- The points of a region's subspace where a Boolean is true. -/
@[expose] def holds (region : Region context) (condition : Hom region.space (Space.Types.space .bool)) :
    Measure.Set region.space.Carrier :=
  fun point => condition point = true

/-- Where a Boolean holds is measurable, because Booleans are discrete. -/
@[trust_claim] theorem holds_measurable (region : Region context)
    (condition : Hom region.space (Space.Types.space .bool)) :
    region.space.toMeasurable.Measurable (region.holds condition) := by
  intro random accepted
  exact condition.map_random accepted
    (Measure.Space.discrete_measurable (fun value : Bool => value = true))

/-- The binder environments a `vmap` body reads: each lane's entry of the
tensor, paired with the environment that produced it. -/
@[expose] def lanes {shape : Syntax.Type.Shape} {argument : Syntax.Type.Ty} (region : Region context)
    (values : Hom region.space (Space.Types.space (.tensor shape argument))) :
    Region (argument :: context) :=
  fun point =>
    ∃ member : region point.2,
      ∃ index : Syntax.Type.Shape.Index shape,
        Space.evaluate _ _ (values ⟨point.2, member⟩, index) = point.1

/-- One lane's entry with its environment, as an environment of `lanes`. -/
@[trust_claim, expose] noncomputable def laneMap {shape : Syntax.Type.Shape} {argument : Syntax.Type.Ty}
    (region : Region context)
    (values : Hom region.space (Space.Types.space (.tensor shape argument)))
    (index : Syntax.Type.Shape.Index shape) : Hom region.space (region.lanes values).space :=
  Hom.subtypeLift
    (Space.pair
      (Hom.comp (Space.evaluate _ _)
        (Space.pair values (Hom.constant _ (Space.Types.space (.index shape)) index)))
      region.inclusion)
    _ (fun point => ⟨point.property, index, rfl⟩)

/-- A continuation's region read in Probability's context-first orientation over a
region's subspace. -/
@[expose] def bindRegion {first : Syntax.Type.Ty} (region : Region context)
    (continuation : Region (first :: context)) :
    Measure.Set (Space.product region.space (Space.Types.space first)).Carrier :=
  fun point => continuation (point.2, point.1.val)

/-- The context-first pair of a bind, as an environment of the continuation. -/
@[reducible, expose] noncomputable def bindPair {first : Syntax.Type.Ty} (region : Region context) :
    Hom (Space.product region.space (Space.Types.space first))
      (Space.Types.environment (first :: context)) :=
  Space.pair (Space.second _ _) (Hom.comp region.inclusion (Space.first _ _))

@[trust_claim] theorem bindRegion_measurable {first : Syntax.Type.Ty} (region : Region context)
    {continuation : Region (first :: context)}
    (measurable : (Space.Types.environment (first :: context)).toMeasurable.Measurable
      continuation) :
    (Space.product region.space (Space.Types.space first)).toMeasurable.Measurable
      (region.bindRegion continuation) :=
  Hom.toMeasurable region.bindPair measurable

/-- A bind region measurable over a region stays measurable over a smaller one:
it is the preimage under the inclusion. -/
@[trust_claim] theorem bindRegion_restrict {first : Syntax.Type.Ty}
    {larger smaller : Region context} (included : ∀ point, smaller point → larger point)
    {continuation : Region (first :: context)}
    (measurable : (Space.product larger.space (Space.Types.space first)).toMeasurable.Measurable
      (larger.bindRegion continuation)) :
    (Space.product smaller.space (Space.Types.space first)).toMeasurable.Measurable
      (smaller.bindRegion continuation) :=
  Hom.toMeasurable
    (Space.productMap (Hom.subtypeLift smaller.inclusion _ fun point => included _ point.property)
      (Hom.identity _))
    measurable

/-- A point of the bind region, as an environment of the continuation. -/
@[trust_claim, expose] noncomputable def bindMap {first : Syntax.Type.Ty} (region : Region context)
    (continuation : Region (first :: context)) :
    Hom
      ((Space.product region.space (Space.Types.space first)).subtype
        (region.bindRegion continuation))
      continuation.space :=
  Hom.subtypeLift (Hom.comp region.bindPair (Space.subtypeVal _ _)) _ (fun point => point.property)

/-- An element and a state beside an environment of the region, as an
environment of a fold step's region. -/
@[trust_claim, expose] noncomputable def foldMap (region : Region context) (state element : Syntax.Type.Ty) :
    Hom
      (Space.product (Space.Types.space element)
        (Space.product (Space.Types.space state) region.space))
      ((region.extend state).extend element).space :=
  Hom.comp ((region.extend state).extendMap element)
    (Space.productMap (Hom.identity _) (region.extendMap state))

/-- A state, as an environment of `[state]`'s universal region. -/
@[trust_claim, expose] noncomputable def closedState (state : Syntax.Type.Ty) :
    Hom (Space.Types.space state) (Region.space (Measure.Set.univ : Region [state])) :=
  Hom.subtypeLift (Space.pair (Hom.identity _) (Space.terminate _)) _ (fun _ => trivial)

end Region

/-- Sequencing on a safe region: the glue of a source with a continuation on a
measurable region, given that the source puts no mass off the region. Two
probability laws glue to a probability law through `glueProbability`; every
other pair of grades glues at `sfin`. -/
@[trust_claim, expose] noncomputable def glueSequence :
    (left right : Syntax.Type.Grade) →
      {context domain codomain : Space Space.Types.randomSource} →
      (source : Hom context (Space.Monad.laws left domain)) →
      {region : Measure.Set (Space.product context domain).Carrier} →
      (Space.product context domain).toMeasurable.Measurable region →
      Hom ((Space.product context domain).subtype region) (Space.Monad.laws right codomain) →
      (∀ point, SFinite.safe (Hom.comp (Space.Monad.Laws.embed left domain) source) region point) →
      Hom context (Space.Monad.laws (Syntax.Type.Grade.join left right) codomain)
  | .prob, .prob, _, _, _, source, _, measurable, kernel, safe =>
      Hom.comp (SFinite.glueProbability source measurable kernel)
        ((Hom.identity _).subtypeLift _ safe)
  | .prob, .sfin, _, _, _, source, _, measurable, kernel, _ =>
      SFinite.glue (Hom.comp (Space.Monad.Laws.embed .prob _) source) measurable kernel
  | .sfin, right, _, _, _, source, _, measurable, kernel, _ =>
      SFinite.glue source measurable (Hom.comp (Space.Monad.Laws.embed right _) kernel)

/-- Two sequences agree at two contexts where their sources agree, when their
continuations agree wherever both regions hold. -/
@[trust_claim] theorem glueSequence_congr_at :
    (left right : Syntax.Type.Grade) →
      {context other domain codomain : Space Space.Types.randomSource} →
      (leftSource : Hom context (Space.Monad.laws left domain)) →
      (rightSource : Hom other (Space.Monad.laws left domain)) →
      {leftRegion : Measure.Set (Space.product context domain).Carrier} →
      {rightRegion : Measure.Set (Space.product other domain).Carrier} →
      (leftMeasurable : (Space.product context domain).toMeasurable.Measurable leftRegion) →
      (rightMeasurable : (Space.product other domain).toMeasurable.Measurable rightRegion) →
      (leftKernel : Hom ((Space.product context domain).subtype leftRegion)
        (Space.Monad.laws right codomain)) →
      (rightKernel : Hom ((Space.product other domain).subtype rightRegion)
        (Space.Monad.laws right codomain)) →
      (leftSafe : ∀ point,
        SFinite.safe (Hom.comp (Space.Monad.Laws.embed left domain) leftSource) leftRegion point) →
      (rightSafe : ∀ point,
        SFinite.safe (Hom.comp (Space.Monad.Laws.embed left domain) rightSource) rightRegion
          point) →
      {leftPoint : context.Carrier} →
      {rightPoint : other.Carrier} →
      leftSource leftPoint = rightSource rightPoint →
      (∀ value (leftMember : leftRegion (leftPoint, value))
        (rightMember : rightRegion (rightPoint, value)),
        leftKernel ⟨(leftPoint, value), leftMember⟩ =
          rightKernel ⟨(rightPoint, value), rightMember⟩) →
      glueSequence left right leftSource leftMeasurable leftKernel leftSafe leftPoint =
        glueSequence left right rightSource rightMeasurable rightKernel rightSafe rightPoint
  | .prob, .prob, _, _, _, _, _, _, _, _, leftMeasurable, rightMeasurable, leftKernel,
      rightKernel, leftSafe, rightSafe, leftPoint, rightPoint, sourcesEqual, agrees => by
      apply SFinite.ofProbability_injective
      exact (SFinite.glueProbability_val _ leftMeasurable leftKernel ⟨leftPoint, leftSafe _⟩).trans
        ((SFinite.glue_congr_at _ _ leftMeasurable rightMeasurable _ _
            (congrArg SFinite.ofProbability sourcesEqual) (leftSafe _) (rightSafe _)
            fun value leftMember rightMember =>
              congrArg SFinite.ofProbability (agrees value leftMember rightMember)).trans
          (SFinite.glueProbability_val _ rightMeasurable rightKernel
            ⟨rightPoint, rightSafe _⟩).symm)
  | .prob, .sfin, _, _, _, _, _, _, _, _, leftMeasurable, rightMeasurable, _, _, leftSafe,
      rightSafe, _, _, sourcesEqual, agrees =>
      SFinite.glue_congr_at _ _ leftMeasurable rightMeasurable _ _
        (congrArg SFinite.ofProbability sourcesEqual) (leftSafe _) (rightSafe _) agrees
  | .sfin, right, _, _, _, _, _, _, _, _, leftMeasurable, rightMeasurable, _, _, leftSafe,
      rightSafe, _, _, sourcesEqual, agrees =>
      SFinite.glue_congr_at _ _ leftMeasurable rightMeasurable _ _ sourcesEqual (leftSafe _)
        (rightSafe _) fun value leftMember rightMember =>
          congrArg (Space.Monad.Laws.embed right _).toFun (agrees value leftMember rightMember)

/-- The total normalizer's classes as a value of `Normalized`: the law, or the
zero-mass or infinite-mass unit. -/
@[trust_claim, expose] noncomputable def normalizedValue (result : Syntax.Type.Ty) :
    Hom (SFinite.normalization (Space.Types.space result))
      (Space.Types.space (Syntax.Core.Normalized result)) :=
  Space.sumMap (Hom.identity _)
    (Space.sumMap (Hom.constant _ (Space.Types.space .unit) ())
      (Hom.constant _ (Space.Types.space .unit) ()))

/-! ### Regions that hold everywhere -/

/-- A set holding at every point is measurable: it is the whole space. -/
@[trust_claim] theorem measurable_of_forall {domain : Space Space.Types.randomSource}
    {set : Measure.Set domain.Carrier} (holds : ∀ point, set point) :
    domain.toMeasurable.Measurable set := by
  have whole : set = Measure.Set.univ := funext fun point =>
    propext ⟨fun _ => trivial, fun _ => holds point⟩
  rw [whole]
  intro random accepted
  exact domain.toMeasurable.univ accepted

/-- A source puts no mass off a region that holds every value at a context. -/
@[trust_claim] theorem safe_of_forall {parameter domain : Space Space.Types.randomSource}
    (laws : Hom parameter (SFinite.object domain))
    {region : Measure.Set (Space.product parameter domain).Carrier} (point : parameter.Carrier)
    (holds : ∀ value, region (point, value)) : SFinite.safe laws region point := by
  apply Measure.Measure.NullSet.mono (Measure.Measure.null_empty _)
  intro value failure
  exact failure (holds value)

/-- A `fix` invariant: a set of states paired with outer environments. The
approximants of the least law are families on its points. -/
abbrev Invariant (state : Syntax.Type.Ty) (context : Syntax.Core.Ctx) : Type :=
  Measure.Set (Space.product (Space.Types.space state) (Space.Types.environment context)).Carrier

namespace Invariant

/-- The subspace of the points an invariant holds. -/
@[reducible, expose] noncomputable def space {state : Syntax.Type.Ty} {context : Syntax.Core.Ctx}
    (invariant : Invariant state context) : Space Space.Types.randomSource :=
  (Space.product (Space.Types.space state) (Space.Types.environment context)).subtype invariant

/-- The body environments of an invariant's points, at every value of the
`again` binder. -/
@[expose] def body {state result : Syntax.Type.Ty} {context : Syntax.Core.Ctx}
    (invariant : Invariant state context) :
    Region (state :: .arrow state (.thunk .sfin result) :: context) :=
  fun point => invariant (point.1, point.2.2)

/-- An invariant's point as a body environment, with `again` holding the empty
law at every state. The body reads `again` only through calls, which read the
approximant instead, so the held value is a placeholder. -/
@[trust_claim, expose] noncomputable def entry {state result : Syntax.Type.Ty} {context : Syntax.Core.Ctx}
    (invariant : Invariant state context) :
    Hom invariant.space (invariant.body (result := result)).space :=
  Hom.subtypeLift
    (Space.pair (Hom.comp (Space.first _ _) (Space.subtypeVal _ _))
      (Space.pair
        (Hom.constant _ (Space.Types.space (.arrow state (.thunk .sfin result)))
          (Hom.constant _ _ (SFinite.zero _)))
        (Hom.comp (Space.second _ _) (Space.subtypeVal _ _))))
    _ (fun point => point.property)

/-- An entry point holds the invariant point's state and outer environment. -/
@[trust_claim] theorem entry_val {state result : Syntax.Type.Ty} {context : Syntax.Core.Ctx}
    (invariant : Invariant state context) (point : invariant.space.Carrier) :
    ((invariant.entry (result := result)) point).val =
      (point.val.1, (Hom.constant _ _ (SFinite.zero _), point.val.2)) :=
  rfl

/-- An invariant measurable over the states paired with a region's environments:
the sense in which a `fix` rule asks its supplied invariant to be measurable. -/
@[expose] def MeasurableOver {state : Syntax.Type.Ty} {context : Syntax.Core.Ctx}
    (invariant : Invariant state context) (region : Region context) : Prop :=
  (Space.product (Space.Types.space state) region.space).toMeasurable.Measurable
    (fun point => invariant (point.1, point.2.val))

/-- Measurability over a region holds over any smaller region: the set there is
the preimage under the inclusion. -/
@[trust_claim] theorem MeasurableOver.restrict {state : Syntax.Type.Ty} {context : Syntax.Core.Ctx}
    {invariant : Invariant state context} {larger smaller : Region context}
    (included : ∀ point, smaller point → larger point)
    (measurable : invariant.MeasurableOver larger) : invariant.MeasurableOver smaller :=
  Hom.toMeasurable
    (Space.productMap (Hom.identity _)
      (Hom.subtypeLift smaller.inclusion _ fun point => included _ point.property))
    measurable

/-- The empty invariant is measurable over every region. -/
@[trust_claim] theorem measurableOver_empty {state : Syntax.Type.Ty} {context : Syntax.Core.Ctx}
    (region : Region context) :
    Invariant.MeasurableOver (Measure.Set.empty : Invariant state context) region :=
  (Space.product (Space.Types.space state) region.space).toMeasurable.empty

/-- Every state at every environment of a region. -/
@[reducible, expose] def anyState {context : Syntax.Core.Ctx} (state : Syntax.Type.Ty)
    (region : Region context) : Invariant state context :=
  fun point => region point.2

/-- Every state at every environment of a region is measurable over the region,
where it holds everywhere. -/
@[trust_claim] theorem anyState_measurableOver {state : Syntax.Type.Ty} {context : Syntax.Core.Ctx}
    (region : Region context) : (anyState state region).MeasurableOver region :=
  measurable_of_forall
    fun (point : (Space.product (Space.Types.space state) region.space).Carrier) => point.2.property

end Invariant

/-- The `again` binder's place in a context under a `fix` body's binders: the
context with it erased and the partial renaming that erases it, which decides
whether a child names it, and the projection to the outer environment, at which
a call reads the approximant. -/
@[trust_claim] structure FixScope (state result : Syntax.Type.Ty) (context current : Syntax.Core.Ctx) where
  erased : Syntax.Core.Ctx
  drop : Syntax.Binding.PartialRenaming current erased
  again : Syntax.Core.Var current (.arrow state (.thunk .sfin result))
  dropAgain : drop again = none
  outer : Hom (Space.Types.environment current) (Space.Types.environment context)

namespace FixScope

variable {state result : Syntax.Type.Ty} {context : Syntax.Core.Ctx}

/-- Erase the second variable of a context: `dropping` beneath one binder. Its
clauses:
- `dropSecond .head = some .head`;
- `dropSecond (.tail .head) = none`;
- `dropSecond (.tail (.tail outer)) = some (.tail outer)`. -/
@[trust_claim, expose] def dropSecond {first second : Syntax.Type.Ty} {context : Syntax.Core.Ctx} :
    {ty : Syntax.Type.Ty} →
      Syntax.Core.Var (first :: second :: context) ty →
      Option (Syntax.Core.Var (first :: context) ty) :=
  Syntax.Binding.PartialRenaming.lift Syntax.Binding.PartialRenaming.dropping

/-- The body's own context: the state, then `again`, then the outer context. -/
@[implicit_reducible, trust_claim, expose] noncomputable def root (state result : Syntax.Type.Ty)
    (context : Syntax.Core.Ctx) :
    FixScope state result context (state :: .arrow state (.thunk .sfin result) :: context) where
  erased := state :: context
  drop := dropSecond
  again := .tail .head
  dropAgain := rfl
  outer := Hom.comp (Space.second _ _) (Space.second _ _)

/-- The root scope keeps each outer variable, beneath the state. -/
@[trust_claim] theorem root_drop_outer {ty : Syntax.Type.Ty} (outer : Syntax.Core.Var context ty) :
    (root state result context).drop (.tail (.tail outer)) = some (.tail outer) :=
  rfl

/-- Under one more binder. -/
@[implicit_reducible, trust_claim, expose] noncomputable def cons {current : Syntax.Core.Ctx}
    (scope : FixScope state result context current) (first : Syntax.Type.Ty) :
    FixScope state result context (first :: current) where
  erased := first :: scope.erased
  drop := Syntax.Binding.PartialRenaming.lift scope.drop
  again := .tail scope.again
  dropAgain := by
    change Syntax.Binding.PartialRenaming.lift scope.drop (.tail scope.again) = none
    rw [Syntax.Binding.PartialRenaming.lift_tail, scope.dropAgain]
    rfl
  outer := Hom.comp scope.outer (Space.second _ _)

/-- Whether a phrase never names `again`. -/
@[trust_claim, expose] def omits {current : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (scope : FixScope state result context current) (phrase : Syntax.Core.Phrase current judgment) :
    Bool :=
  (Syntax.Binding.PartialRenaming.renameOption phrase scope.drop).isSome

end FixScope

/-- What a phrase contributes to a `fix` body's positive reading on a region.
Code reads the approximant positively. A value names the invariant point a
call reads the approximant at. -/
@[reducible, expose] def FixReading {state result : Syntax.Type.Ty} {context current : Syntax.Core.Ctx}
    (invariant : Invariant state context) (region : Region current) : Syntax.Core.Judgment → Type
  | .code _ ty =>
      SFinite.PositiveMap invariant.space (Space.Types.space result) region.space
        (Space.Types.space ty)
  | .val _ => Hom region.space invariant.space
  | .args _ => PUnit

/-- A code child of a `fix` body: its own law when it never names `again`, and
its positive reading otherwise.

`scope` identifies the recursive variable. If its omission check succeeds,
`own` supplies the child's ordinary meaning, embedded into s-finite laws as a
constant operator. Otherwise `opened` supplies a positive operator describing
how the child's law depends on the current family of recursive-call laws.
The returned `Denotation` retains the condition required by the chosen case. -/
@[reducible, trust_claim, expose] noncomputable def fixChild {state result : Syntax.Type.Ty}
    {context current : Syntax.Core.Ctx} {invariant : Invariant state context}
    {region : Region current} (scope : FixScope state result context current)
    {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    (phrase : Syntax.Core.Phrase current (.code grade ty))
    (own : Space.Values.Denotation
      (Hom region.space (Space.Monad.laws grade (Space.Types.space ty))))
    (opened : Space.Values.Denotation
      (FixReading (result := result) invariant region (.code grade ty))) :
    Space.Values.Denotation (FixReading (result := result) invariant region (.code grade ty)) :=
  if scope.omits phrase then
    own.map fun meaning =>
      SFinite.PositiveMap.constant _ _ (Hom.comp (Space.Monad.Laws.embed grade _) meaning)
  else opened

/-- The point `app again state` reads the approximant at: the state's value with
the outer environment. It exists when the function is `again`, the state never
names it, and the point lies in the invariant at every environment of the
region.

`scope` records the distinguished recursive-function variable and projects
the current context to the outer environment. `invariant` is the allowed set
of state/environment pairs. The returned `Denotation` has a condition requiring
the function to be that recursive variable, `omitted` to be true, the argument
type to be the state type, the argument meaning to exist, and every resulting
pair to satisfy the invariant. The caller supplies `omitted` from the syntactic
check that the argument does not mention the recursive variable. -/
@[trust_claim, expose] noncomputable def fixCallAt {state result : Syntax.Type.Ty}
    {context current : Syntax.Core.Ctx} (scope : FixScope state result context current)
    (invariant : Invariant state context) (region : Region current) {argument ty : Syntax.Type.Ty}
    (function : Syntax.Core.Phrase current (.val (.arrow argument ty)))
    (value : Space.Values.Denotation (Hom region.space (Space.Types.space argument)))
    (omitted : Bool) : Space.Values.Denotation (Hom region.space invariant.space) :=
  match function with
  | .var boundVar =>
      ⟨(⟨_, boundVar⟩ : Σ other, Syntax.Core.Var current other) = ⟨_, scope.again⟩ ∧
          omitted = true ∧
          ∃ sameState : argument = state,
            ∃ exists_ : value.Dom,
              ∀ point,
                invariant
                  ((sameState ▸ value.read exists_ : Hom region.space (Space.Types.space state))
                      point,
                    scope.outer point.val),
        fun exists_ =>
          Hom.subtypeLift
            (Space.pair
              (exists_.2.2.1 ▸ value.read exists_.2.2.2.1 : Hom region.space
                (Space.Types.space state))
              (Hom.comp scope.outer region.inclusion))
            _ exists_.2.2.2.2⟩
  | _ => .none

mutual

/-- A phrase's meaning on a region, together with the condition under which the
phrase is safe there. Safety restricts where a meaning is claimed; it never
changes the meaning. A binder's body is read on the binder environments the
region reaches: every value for `lam`, `tabulate`, `superpose` and `mem`, the
scrutinee's payloads for a case, the tensor's lanes for `vmap`. A bind reads
its continuation on a region on which the source puts all its mass, measurable
over the region's environments.
`promote` asks for mass one at every environment, `fail` is the empty law, and
`normalizeTotal` sorts every law into its normalizer's classes. `fix` reads
its body positively on a supplied invariant, measurable over the region's states
and environments, that holds the initial points
(`fixRead`), and means the least law of that reading at the initial point.
`foldM` reads its step at every element and state over the region, and means
the initial law bound against the rest of the fold over the rows.

`Denotation` pairs a proposition `Dom` with a meaning available when that
proposition holds. The returned meaning is a quasi-Borel morphism (`Hom`)
from the region's input environments to the space of values or laws selected
by the phrase's judgment. A region is a set of environments, not necessarily
a measurable subset of the ambient space. The individual binding rules impose
the measurability conditions needed for integration. -/
@[trust_claim] noncomputable def denoteOn :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      Syntax.Core.Phrase context judgment →
      (region : Region context) →
      Space.Values.Denotation (Hom region.space (Space.Values.judgmentSpace judgment))
  | _, _, .var boundVar =>
      fun region => .total (Hom.comp (Space.Types.lookup boundVar) region.inclusion)
  | _, _, .unit => fun _ => .total (Hom.constant _ _ ())
  | _, _, .atomEq left right =>
      fun region =>
        .map2 (denoteOn left region) (denoteOn right region) fun left right =>
          Hom.comp Space.Atoms.atomEq (Space.pair left right)
  | _, _, .indexEq left right =>
      fun region =>
        .map2 (denoteOn left region) (denoteOn right region) fun left right =>
          Hom.comp (Space.Atoms.indexEq _) (Space.pair left right)
  | _, _, .indexArith op left right =>
      fun region =>
        .map2 (denoteOn left region) (denoteOn right region) fun left right =>
          Hom.comp (Space.Atoms.indexArith op) (Space.pair left right)
  | _, _, .literal form value =>
      fun _ => .total (Hom.constant _ _ (Space.Values.literalPoint form value))
  | _, _, .nullary op => fun _ => .total (Hom.constant _ _ (Space.Operations.nullaryValue op))
  | _, _, .unary op child =>
      fun region =>
        (denoteOn child region).map fun child => Hom.comp (Space.Operations.unaryValue op) child
  | _, _, .binary op left right =>
      fun region =>
        .map2 (denoteOn left region) (denoteOn right region) fun left right =>
          Hom.comp (Space.Operations.binaryValue op) (Space.pair left right)
  | _, _, .pair left right =>
      fun region =>
        .map2 (denoteOn left region) (denoteOn right region) fun left right => Space.pair left right
  | _, _, .projectFirst child =>
      fun region => (denoteOn child region).map fun child => Hom.comp (Space.first _ _) child
  | _, _, .projectSecond child =>
      fun region => (denoteOn child region).map fun child => Hom.comp (Space.second _ _) child
  | _, _, .inl child =>
      fun region => (denoteOn child region).map fun child => Hom.comp (Space.inl _ _) child
  | _, _, .inr child =>
      fun region => (denoteOn child region).map fun child => Hom.comp (Space.inr _ _) child
  | _, _, .valueSumCases scrutinee first second =>
      fun region =>
        ⟨∃ exists_ : (denoteOn scrutinee region).Dom,
            (denoteOn first (region.leftCases ((denoteOn scrutinee region).read exists_))).Dom ∧
              (denoteOn second (region.rightCases ((denoteOn scrutinee region).read exists_))).Dom,
          fun exists_ =>
            let tag := (denoteOn scrutinee region).read exists_.1
            Hom.cases (Hom.leftRegion_measurable tag)
              (Hom.comp ((denoteOn first (region.leftCases tag)).read exists_.2.1)
                (region.leftCasesMap tag))
              (Hom.comp ((denoteOn second (region.rightCases tag)).read exists_.2.2)
                (region.rightCasesMap tag))⟩
  | _, _, .lam (argument := argument) body =>
      fun region =>
        (denoteOn body (region.extend argument)).map fun body =>
          Space.Operations.abstractValue (Hom.comp body (region.extendMap argument))
  | _, _, .app function argument =>
      fun region =>
        .map2 (denoteOn function region) (denoteOn argument region) fun function argument =>
          Hom.comp (Space.evaluate _ _) (Space.pair function argument)
  | _, _, .ite condition first second =>
      fun region =>
        ⟨∃ exists_ : (denoteOn condition region).Dom,
            (denoteOn first
                (region.restrict (region.holds ((denoteOn condition region).read exists_)))).Dom ∧
              (denoteOn second
                (region.restrict (Measure.Set.complement
                  (region.holds ((denoteOn condition region).read exists_))))).Dom,
          fun exists_ =>
            let tag := (denoteOn condition region).read exists_.1
            Hom.cases (region.holds_measurable tag)
              (Hom.comp ((denoteOn first (region.restrict (region.holds tag))).read exists_.2.1)
                (region.restrictMap _))
              (Hom.comp
                ((denoteOn second (region.restrict (Measure.Set.complement (region.holds tag)))).read
                  exists_.2.2)
                (region.restrictMap _))⟩
  | _, _, .reduce (shape := shape) op numeric child =>
      fun region =>
        (denoteOn child region).map fun child =>
          Hom.comp (Space.Operations.reduce shape op numeric) child
  | _, _, .tabulate (shape := shape) body =>
      fun region =>
        (denoteOn body (region.extend (.index shape))).map fun body =>
          Space.Operations.abstractValue (Hom.comp body (region.extendMap (.index shape)))
  | _, _, .tensorIndex tensor index =>
      fun region =>
        .map2 (denoteOn tensor region) (denoteOn index region) fun tensor index =>
          Hom.comp (Space.evaluate _ _) (Space.pair tensor index)
  | _, _, .dotGeneral spec numeric valid lhs rhs =>
      fun region =>
        .map2 (denoteOn lhs region) (denoteOn rhs region) fun lhs rhs =>
          Hom.comp (Space.Operations.dotGeneral spec numeric valid.down) (Space.pair lhs rhs)
  | _, _, .scatterAdd numeric baseTensor indices updates =>
      fun region =>
        .map2 (denoteOn baseTensor region)
          (.map2 (denoteOn indices region) (denoteOn updates region) fun indices updates =>
            Space.pair indices updates)
          fun baseTensor rest =>
            Hom.comp (Space.Operations.scatterAdd numeric) (Space.pair baseTensor rest)
  | _, _, .roll (fields := fields) (sort := sort) child =>
      fun region =>
        (denoteOn child region).map fun child => Hom.comp (Space.Data.roll fields sort) child
  | _, _, .unroll (fields := fields) (sort := sort) child ⟨rfl⟩ =>
      fun region =>
        (denoteOn child region).map fun child => Hom.comp (Space.Data.unroll fields sort) child
  | _, _, .fold (fields := fields) (results := results) (sort := sort) algebra tree ⟨rfl⟩ =>
      fun region =>
        .map2 (denoteOn tree region) (denoteOn algebra region) fun tree algebra =>
          Hom.comp (Space.Data.fold fields results sort) (Space.pair tree algebra)
  | _, _, .argsNil => fun _ => .total (Space.terminate _)
  | _, _, .argsCons first rest =>
      fun region =>
        .map2 (denoteOn first region) (denoteOn rest region) fun first rest => Space.pair first rest
  | _, _, .thunk body => fun region => denoteOn (judgment := .code _ _) body region
  | _, _, .ret value =>
      fun region =>
        (denoteOn value region).map fun value => Hom.comp (Space.Monad.Laws.unit .prob _) value
  | _, _, .prim primitive arguments =>
      fun region =>
        (denoteOn arguments region).map fun arguments =>
          Hom.comp (Space.Primitive.primitiveValue primitive) arguments
  | _, _, .lift body =>
      fun region =>
        (denoteOn body region).map fun body => Hom.comp (SFinite.ofProbabilityHom _) body
  | context, _, .bind (first := first) (left := left) (right := right) source body =>
      fun region =>
        ⟨∃ exists_ : (denoteOn source region).Dom,
            ∃ continuation : Region (first :: context),
              (Space.product region.space (Space.Types.space first)).toMeasurable.Measurable
                  (region.bindRegion continuation) ∧
                (denoteOn body continuation).Dom ∧
                ∀ point,
                  SFinite.safe
                    (Hom.comp (Space.Monad.Laws.embed left _)
                      ((denoteOn source region).read exists_))
                    (region.bindRegion continuation) point,
          fun exists_ =>
            let continuation := Classical.choose exists_.2
            let chosen := Classical.choose_spec exists_.2
            glueSequence left right ((denoteOn source region).read exists_.1) chosen.1
              (Hom.comp ((denoteOn body continuation).read chosen.2.1) (region.bindMap continuation))
              chosen.2.2⟩
  | _, _, .score weight =>
      fun region =>
        (denoteOn weight region).map fun weight => Hom.comp Space.Primitive.scoreValue weight
  | _, _, .sumCases scrutinee first second =>
      fun region =>
        ⟨∃ exists_ : (denoteOn scrutinee region).Dom,
            (denoteOn first (region.leftCases ((denoteOn scrutinee region).read exists_))).Dom ∧
              (denoteOn second (region.rightCases ((denoteOn scrutinee region).read exists_))).Dom,
          fun exists_ =>
            let tag := (denoteOn scrutinee region).read exists_.1
            Hom.cases (Hom.leftRegion_measurable tag)
              (Hom.comp ((denoteOn first (region.leftCases tag)).read exists_.2.1)
                (region.leftCasesMap tag))
              (Hom.comp ((denoteOn second (region.rightCases tag)).read exists_.2.2)
                (region.rightCasesMap tag))⟩
  | _, _, .superpose (index := index) countable body =>
      fun region =>
        (denoteOn body (region.extend index)).map fun body =>
          Space.Countable.superposeValue countable (Hom.comp body (region.extendMap index))
  | _, _, .mem (key := key) (result := result) keyEvidence body =>
      fun region =>
        ⟨(denoteOn body (region.extend key)).Dom ∧ Space.Memo.MemoResult keyEvidence result,
          fun exists_ =>
            Space.Memo.selectedMemValue keyEvidence exists_.2
              (Hom.comp ((denoteOn body (region.extend key)).read exists_.1) (region.extendMap key))⟩
  | _, _, .memRec (key := key) (result := result) keyEvidence order rank body =>
      fun region =>
        ⟨Syntax.Core.Pure rank ∧ Syntax.FirstOrder result ∧
            (denoteOn body ((region.extend (.arrow key (.sum .unit result))).extend key)).Dom,
          fun exists_ =>
            Space.RecursiveMemo.value keyEvidence exists_.2.1 (order.order Carrier.Base.base)
              (fun key => rank.evalV Carrier.Base.base (key, ()))
              (Hom.comp ((denoteOn body
                ((region.extend (.arrow key (.sum .unit result))).extend key)).read exists_.2.2)
                (region.foldMap (.arrow key (.sum .unit result)) key))⟩
  | _, _, .vmap (shape := shape) (result := result) (grade := grade) values body =>
      fun region =>
        ⟨∃ exists_ : (denoteOn values region).Dom,
            (denoteOn body (region.lanes ((denoteOn values region).read exists_))).Dom,
          fun exists_ =>
            let tensor := (denoteOn values region).read exists_.1
            Hom.comp (Space.Tensor.Laws.map grade (Space.Tensor.ofEntries shape result))
              (Space.Tensor.Laws.product grade shape fun index =>
                Hom.comp ((denoteOn body (region.lanes tensor)).read exists_.2)
                  (region.laneMap tensor index))⟩
  | _, _, .force child => fun region => denoteOn (judgment := .val (.thunk _ _)) child region
  | _, _, .promote body =>
      fun region =>
        ⟨∃ exists_ : (denoteOn body region).Dom,
            ∀ point, Measure.Measure.IsProbability (((denoteOn body region).read exists_) point).val,
          fun exists_ =>
            Hom.comp (SFinite.Normalized.toProbabilityHom _)
              (((denoteOn body region).read exists_.1).subtypeLift _ exists_.2)⟩
  | _, _, .fail => fun _ => .total (Hom.constant _ _ (SFinite.zero _))
  | context, _, .fix (state := state) (result := result) init body =>
      fun region =>
        ⟨∃ exists_ : (denoteOn init region).Dom,
            ∃ invariant : Invariant state context,
              invariant.MeasurableOver region ∧
                (∀ point, invariant ((denoteOn init region).read exists_ point, point.val)) ∧
                (fixChild (FixScope.root state result context) body (denoteOn body invariant.body)
                  (fixRead body (FixScope.root state result context) invariant invariant.body)).Dom,
          fun exists_ =>
            let invariant := Classical.choose exists_.2
            let chosen := Classical.choose_spec exists_.2
            Hom.comp
              (SFinite.least
                (((fixChild (FixScope.root state result context) body (denoteOn body invariant.body)
                      (fixRead body (FixScope.root state result context) invariant
                        invariant.body)).read
                    chosen.2.2).precomp
                  invariant.entry))
              (Hom.subtypeLift (Space.pair ((denoteOn init region).read exists_.1) region.inclusion)
                _ chosen.2.1)⟩
  | _, _, .rankFix (state := state) (result := result) (grade := grade) order rank init body =>
      fun region =>
        ⟨(denoteOn rank Measure.Set.univ).Dom ∧
            (denoteOn init region).Dom ∧
              (denoteOn body
                ((region.extend (.arrow state (.thunk grade (.sum .unit result)))).extend
                  state)).Dom,
          fun exists_ =>
            Space.Ranking.rankFixValue order grade
              (Hom.comp ((denoteOn rank Measure.Set.univ).read exists_.1)
                (Region.closedState state))
              ((denoteOn init region).read exists_.2.1)
              (Hom.comp
                ((denoteOn body
                    ((region.extend (.arrow state (.thunk grade (.sum .unit result)))).extend
                      state)).read
                  exists_.2.2)
                (region.foldMap (.arrow state (.thunk grade (.sum .unit result))) state))⟩
  | _, _, .foldM (element := element) (state := state) (grade := grade) initial step rows =>
      fun region =>
        ⟨(denoteOn initial region).Dom ∧
            (denoteOn step ((region.extend state).extend element)).Dom ∧
              (denoteOn rows region).Dom,
          fun exists_ =>
            Space.Fold.foldM grade ((denoteOn initial region).read exists_.1)
              ((denoteOn rows region).read exists_.2.2)
              (Hom.comp ((denoteOn step ((region.extend state).extend element)).read exists_.2.1)
                (region.foldMap state element))⟩
  | _, _, .normalizeTotal body =>
      fun region =>
        (denoteOn body region).map fun body =>
          Hom.comp (Space.Monad.Laws.unit .prob _)
            (Hom.comp (normalizedValue _) (SFinite.normalizeTotal body))
termination_by structural _ _ phrase => phrase

/-- A `fix` body's positive reading of a phrase on a region, in four cases. A
call `force (app again state)` reads the approximant at the state's invariant
point. A bind reads its continuation on a measurable region on which the
source's reading puts all its mass at every approximant, and is zero off it. A
case split whose scrutinee never names `again` selects a branch's reading. A
child that never names `again` reads its own law, through `fixChild`. Every
other position of `again` is refused.

An approximant is a measurable family of s-finite result laws indexed by
state/environment pairs in `invariant`. `scope` locates the recursive variable
under the current binders. For code, a successful reading is a positive
operator from such approximants to result laws on `region`. The returned
`Denotation.Dom` records the obligations needed by that reading. Its failure
to hold is not an assertion that the program's law is zero. -/
@[trust_claim] noncomputable def fixRead :
    {state result : Syntax.Type.Ty} →
      {context current : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      Syntax.Core.Phrase current judgment →
      FixScope state result context current →
      (invariant : Invariant state context) →
      (region : Region current) →
      Space.Values.Denotation (FixReading (result := result) invariant region judgment)
  | _, _, _, _, _, .app function argument =>
      fun scope invariant region =>
        fixCallAt scope invariant region function (denoteOn argument region) (scope.omits argument)
  | _, result, _, _, _, .force (result := ty) child =>
      fun scope invariant region =>
        ⟨ty = result ∧ (fixRead child scope invariant region).Dom,
          fun exists_ =>
            Eq.ndrec
              (motive := fun ty =>
                SFinite.PositiveMap invariant.space (Space.Types.space result) region.space
                  (Space.Types.space ty))
              (SFinite.PositiveMap.call ((fixRead child scope invariant region).read exists_.2))
              exists_.1.symm⟩
  | _, _, _, current, _, .bind (first := first) source body =>
      fun scope invariant region =>
        ⟨∃ exists_ : (fixChild scope source (denoteOn source region)
              (fixRead source scope invariant region)).Dom,
            ∃ continuation : Region (first :: current),
              (Space.product region.space (Space.Types.space first)).toMeasurable.Measurable
                  (region.bindRegion continuation) ∧
                (fixChild (scope.cons first) body (denoteOn body continuation)
                  (fixRead body (scope.cons first) invariant continuation)).Dom ∧
                ∀ family point,
                  SFinite.safe
                    (((fixChild scope source (denoteOn source region)
                          (fixRead source scope invariant region)).read
                        exists_).operator
                      family)
                    (region.bindRegion continuation) point, fun exists_ =>
                      let continuation := Classical.choose exists_.2
                      let chosen := Classical.choose_spec exists_.2
                      ((fixChild scope source (denoteOn source region)
                            (fixRead source scope invariant region)).read
                          exists_.1).bindContext
                        (SFinite.PositiveMap.extendZero chosen.1
                          (((fixChild (scope.cons first) body (denoteOn body continuation)
                                (fixRead body (scope.cons first) invariant continuation)).read
                              chosen.2.1).precomp
                            (region.bindMap continuation)))⟩
  | _, _, _, _, _, .sumCases (left := left) (right := right) scrutinee first second =>
      fun scope invariant region =>
        ⟨scope.omits scrutinee = true ∧
            ∃ exists_ : (denoteOn scrutinee region).Dom,
              (fixChild (scope.cons left) first
                  (denoteOn first (region.leftCases ((denoteOn scrutinee region).read exists_)))
                  (fixRead first (scope.cons left) invariant
                    (region.leftCases ((denoteOn scrutinee region).read exists_)))).Dom ∧
                (fixChild (scope.cons right) second
                  (denoteOn second (region.rightCases ((denoteOn scrutinee region).read exists_)))
                  (fixRead second (scope.cons right) invariant
                    (region.rightCases ((denoteOn scrutinee region).read exists_)))).Dom,
          fun exists_ =>
            let tag := (denoteOn scrutinee region).read exists_.2.1
            SFinite.PositiveMap.cases (Hom.leftRegion_measurable tag)
              (((fixChild (scope.cons left) first (denoteOn first (region.leftCases tag))
                    (fixRead first (scope.cons left) invariant (region.leftCases tag))).read
                  exists_.2.2.1).precomp
                (region.leftCasesMap tag))
              (((fixChild (scope.cons right) second (denoteOn second (region.rightCases tag))
                    (fixRead second (scope.cons right) invariant (region.rightCases tag))).read
                  exists_.2.2.2).precomp
                (region.rightCasesMap tag))⟩
  | _, _, _, _, _, _ => fun _ _ _ => .none
termination_by structural _ _ _ _ _ phrase => phrase

end

/-- Evidence that a `λCh` model or expression has a well-defined mathematical
meaning on every input environment in `region`, certifying that all internal
promotions, memoized tables, and recursive loops satisfy their semantic
conditions there.

`Safe phrase region` asserts `(denoteOn phrase region).Dom`, so `meaningOn` (or
`meaning` when `region = Measure.Set.univ`) can read out the phrase's value or
measure law. Build safety proofs from the structural rules (`Safe/Rules.lean`)
or the `safe` tactic, because `denoteOn` is sealed outside its defining module.
Semantic safety establishes mathematical existence of the law, separately from
runtime speed or termination bounds. -/
@[reducible, inline, expose] def _root_.RePPL.Ch.Meaning.Safe {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) (region : Region context) : Prop :=
  (denoteOn phrase region).Dom

/-- The mathematical meaning of a `λCh` model or expression restricted to the
input environments in `region`: for a value phrase, a deterministic map to its
value space, and for a probabilistic program, the distribution or weighted
measure (`⟦M θ⟧`) obtained by running the model at each input `θ` in `region`.

Requires `safe : Safe phrase region` and returns a quasi-Borel morphism
`Hom region.space (Space.Values.judgmentSpace judgment)`. Restricting to a
smaller safe region never changes the meaning at shared inputs. -/
@[trust_claim] noncomputable def meaningOn {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase context judgment)
    (region : Region context) (safe : Safe phrase region) :
    Hom region.space (Space.Values.judgmentSpace judgment) :=
  (denoteOn phrase region).get safe

/-- A meaning on a region is the denotation read at the safety derivation. -/
@[trust_claim] theorem meaningOn_eq_get {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase context judgment)
    (region : Region context) (safe : Safe phrase region) :
    meaningOn phrase region safe = (denoteOn phrase region).get safe :=
  (rfl)

end RePPL.Ch.Meaning.Safe
