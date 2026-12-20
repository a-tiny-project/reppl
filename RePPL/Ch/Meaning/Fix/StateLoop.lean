module

public import RePPL.Ch.Surface.Derived.Retry
public import RePPL.Ch.Meaning.Safe.Substitution
public import RePPL.Ch.Meaning.Safe.Promote
public import Probability.QuasiBorel.SFinite.Iteration.StateLoop
meta import Trust.Claim

/-!
# The state loop on safe regions

A state loop `Code.stateFix init step` is a `fix` whose body binds one step at
the current state and continues through `Code.stateTail`: a left state calls
`again` there, and a right result is the answer. The step never names `again`.

The rule reads the body on an invariant `I`, a set of states paired with outer
environments. Its premises are the step's safety on `I` and condition (6) for
the step: at every point of `I` the step puts no mass on a continuing state
outside `I` at the same environment (`Invariant.continues`). `I` need only be
measurable over the environments it reaches (`Invariant.outer`), never over the
ambient space: measurability stays relative to the current subspace. The rule's
`MeasurableOver` premise at the loop's region follows, because the roots put
every environment of the region in `I.outer` (`Invariant.measurableOver_of_roots`).

Under these premises the loop is safe (`stateFix_safe`), and at each environment
it means the least law of Probability's `SFinite.stateLoop` at the root, for every
step family that agrees with the step on that environment's states
(`stateFix_get`). `stateStep` is the canonical such family: the step on the
section, zero off it. The promoted loop `Code.stateLoop` is safe wherever that
least law has mass one, which the running mass (`stateLoop_safe_of_running`), a
pointwise bound (`stateLoop_safe_of_bound`) or a drift potential
(`stateLoop_safe_of_drift`) certifies.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fix.StateLoop

open Probability Probability.QuasiBorel

variable {context : Syntax.Core.Ctx}

/-! ### Reading `fix` children -/

section FixChild

variable {state result : Syntax.Type.Ty} {current : Syntax.Core.Ctx}
  {invariant : Safe.Invariant state context} {region : Safe.Region current}
  {grade : Syntax.Type.Grade} {childTy : Syntax.Type.Ty}
  {own : Space.Values.Denotation
    (Hom region.space (Space.Monad.laws grade (Space.Types.space childTy)))}
  {opened : Space.Values.Denotation
    (Safe.FixReading (result := result) invariant region (.code grade childTy))}

/-- A child that never names `again` exists where its own law does. -/
@[trust_claim] theorem fixChild_own_dom_of (scope : Safe.FixScope state result context current)
    (phrase : Syntax.Core.Phrase current (.code grade childTy))
    (omitted : scope.omits phrase = true) (ownExists : own.Dom) :
    (Safe.fixChild scope phrase own opened).Dom := by
  unfold Safe.fixChild
  rw [ite_eq_left omitted]
  exact ownExists

/-- A child that never names `again` exists only where its own law does. -/
@[trust_claim] theorem fixChild_own_dom (scope : Safe.FixScope state result context current)
    (phrase : Syntax.Core.Phrase current (.code grade childTy))
    (omitted : scope.omits phrase = true) (exists_ : (Safe.fixChild scope phrase own opened).Dom) :
    own.Dom := by
  unfold Safe.fixChild at exists_
  rw [ite_eq_left omitted] at exists_
  exact exists_

/-- A child that never names `again` reads its own law at every approximant. -/
@[trust_claim] theorem fixChild_own_get (scope : Safe.FixScope state result context current)
    (phrase : Syntax.Core.Phrase current (.code grade childTy))
    (omitted : scope.omits phrase = true) (exists_ : (Safe.fixChild scope phrase own opened).Dom) :
    (Safe.fixChild scope phrase own opened).get exists_ =
      SFinite.PositiveMap.constant _ _
        (Hom.comp (Space.Monad.Laws.embed grade _)
          (own.get (fixChild_own_dom scope phrase omitted exists_))) := by
  have general : ∀ (ownExists : own.Dom) (exists_ : (Safe.fixChild scope phrase own opened).Dom),
      (Safe.fixChild scope phrase own opened).get exists_ =
        SFinite.PositiveMap.constant _ _
          (Hom.comp (Space.Monad.Laws.embed grade _) (own.get ownExists)) := by
    intro ownExists
    unfold Safe.fixChild
    rw [ite_eq_left omitted]
    intro _
    rfl
  exact general _ exists_

/-- A child that names `again` exists where its positive reading does. -/
@[trust_claim] theorem fixChild_opened_dom_of (scope : Safe.FixScope state result context current)
    (phrase : Syntax.Core.Phrase current (.code grade childTy))
    (omitted : scope.omits phrase = false) (openedExists : opened.Dom) :
    (Safe.fixChild scope phrase own opened).Dom := by
  have named : ¬(scope.omits phrase = true) := by
    rw [omitted]
    exact Bool.false_ne_true
  unfold Safe.fixChild
  rw [ite_eq_right named]
  exact openedExists

/-- A child that names `again` exists only where its positive reading does. -/
@[trust_claim] theorem fixChild_opened_dom (scope : Safe.FixScope state result context current)
    (phrase : Syntax.Core.Phrase current (.code grade childTy))
    (omitted : scope.omits phrase = false) (exists_ : (Safe.fixChild scope phrase own opened).Dom) :
    opened.Dom := by
  have named : ¬(scope.omits phrase = true) := by
    rw [omitted]
    exact Bool.false_ne_true
  unfold Safe.fixChild at exists_
  rw [ite_eq_right named] at exists_
  exact exists_

/-- A child that names `again` is its positive reading. -/
@[trust_claim] theorem fixChild_opened_get (scope : Safe.FixScope state result context current)
    (phrase : Syntax.Core.Phrase current (.code grade childTy))
    (omitted : scope.omits phrase = false) (exists_ : (Safe.fixChild scope phrase own opened).Dom) :
    (Safe.fixChild scope phrase own opened).get exists_ =
      opened.get (fixChild_opened_dom scope phrase omitted exists_) := by
  have named : ¬(scope.omits phrase = true) := by
    rw [omitted]
    exact Bool.false_ne_true
  have general : ∀ (openedExists : opened.Dom)
      (exists_ : (Safe.fixChild scope phrase own opened).Dom),
      (Safe.fixChild scope phrase own opened).get exists_ = opened.get openedExists := by
    intro openedExists
    unfold Safe.fixChild
    rw [ite_eq_right named]
    intro _
    rfl
  exact general _ exists_

end FixChild

/-- A variable's denotation reads its lookup at every point. -/
private theorem var_get_apply {current : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (boundVar : Syntax.Core.Var current ty) {region : Safe.Region current}
    (safe : Safe (Syntax.Core.Phrase.var boundVar) region) (point : region.space.Carrier) :
    (Safe.denoteOn (Syntax.Core.Phrase.var boundVar) region).get safe point =
      Space.Types.lookup boundVar point.val :=
  (congrArg (fun reading => reading point) (Safe.meaningOn_eq_get _ _ safe)).symm.trans
    (Safe.varOn_apply boundVar safe point)

/-- A bind is the glue of its law with the kernel on the whole product. -/
@[trust_claim] theorem bind_eq_glue {parameter domain codomain : Space Space.Types.randomSource}
    (laws : Hom parameter (SFinite.object domain)) (kernel : Hom domain (SFinite.object codomain))
    (point : parameter.Carrier) :
    SFinite.bind (laws point) kernel =
      SFinite.glue laws
        (by exact (Space.product parameter domain).toMeasurable.univ)
        (Hom.comp kernel (Hom.comp (Space.second _ _) (Space.subtypeVal _ Measure.Set.univ)))
        point := by
  unfold SFinite.glue
  rw [SFinite.bindContext_apply]
  refine SFinite.bind_congr rfl fun value => ?_
  show kernel value =
    SFinite.extendZero
      (by exact (Space.product parameter domain).toMeasurable.univ)
      (Hom.comp kernel (Hom.comp (Space.second _ _) (Space.subtypeVal _ Measure.Set.univ)))
      (point, value)
  exact (SFinite.extendZero_inside
    (by exact (Space.product parameter domain).toMeasurable.univ)
    (Hom.comp kernel (Hom.comp (Space.second _ _) (Space.subtypeVal _ Measure.Set.univ)))
    (point, value) trivial).symm

/-! ### The invariant's reach -/

namespace Invariant

variable {state : Syntax.Type.Ty}

/-- The environments an invariant reaches: those it pairs with some state. -/
def _root_.RePPL.Ch.Meaning.Safe.Invariant.outer (invariant : Safe.Invariant state context) :
    Safe.Region context :=
  fun environment => ∃ current, invariant (current, environment)

/-- The states an invariant pairs with an environment. -/
def _root_.RePPL.Ch.Meaning.Safe.Invariant.states (invariant : Safe.Invariant state context)
    (environment : (Space.Types.environment context).Carrier) :
    Measure.Set (Space.Types.space state).Carrier :=
  fun current => invariant (current, environment)

/-- The step outcomes an invariant admits at a point: a continuing state paired
with the point's environment in the invariant, or any result. -/
def _root_.RePPL.Ch.Meaning.Safe.Invariant.continues {ty : Syntax.Type.Ty}
    (invariant : Safe.Invariant state context) :
    Measure.Set (Space.product (invariant : Safe.Region (state :: context)).space
      (Space.Types.space (.sum state ty))).Carrier :=
  fun point => Sum.elim (fun next => invariant (next, point.1.val.2)) (fun _ => True) point.2

/-- Measurability over the reached environments restricts to every region they
contain. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.Invariant.measurableOver_of_outer
    {invariant : Safe.Invariant state context} {region : Safe.Region context}
    (measurable : invariant.MeasurableOver invariant.outer)
    (reached : ∀ environment, region environment → invariant.outer environment) :
    invariant.MeasurableOver region :=
  Safe.Invariant.MeasurableOver.restrict reached measurable

/-- An invariant holding the initial points reaches every environment of the
region, so it is measurable over the region. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.Invariant.measurableOver_of_roots
    {invariant : Safe.Invariant state context} {region : Safe.Region context}
    (measurable : invariant.MeasurableOver invariant.outer)
    (init : Hom region.space (Space.Types.space state))
    (roots : ∀ point, invariant (init point, point.val)) : invariant.MeasurableOver region :=
  Safe.Invariant.measurableOver_of_outer measurable fun environment member =>
    ⟨init ⟨environment, member⟩, roots ⟨environment, member⟩⟩

/-- Each environment's states form a measurable set: the preimage of the
invariant at a reached environment, and empty elsewhere. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.Invariant.states_measurable
    {invariant : Safe.Invariant state context}
    (measurable : invariant.MeasurableOver invariant.outer)
    (environment : (Space.Types.environment context).Carrier) :
    (Space.Types.space state).toMeasurable.Measurable (invariant.states environment) := by
  by_cases reached : invariant.outer environment
  · exact Hom.toMeasurable
      (Space.pair (Hom.identity _) (Hom.constant _ invariant.outer.space ⟨environment, reached⟩))
      measurable
  · have empty : invariant.states environment = Measure.Set.empty := funext fun current =>
      propext ⟨fun member => reached ⟨current, member⟩, fun none => none.elim⟩
    rw [empty]
    exact (Space.Types.space state).toMeasurable.empty

/-- Every state at every environment of a region is measurable over the
environments it reaches, where it holds everywhere. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.Invariant.anyState_measurable
    {region : Safe.Region context} :
    (Safe.Invariant.anyState state region).MeasurableOver
      (Safe.Invariant.anyState state region).outer :=
  Safe.measurable_of_forall
    fun (point : (Space.product (Space.Types.space state)
      (Safe.Invariant.anyState state region).outer.space).Carrier) =>
        Exists.elim point.2.property fun _ member => member

/-- No step leaves every state of a region: each continuing state is paired
with the same environment. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.Invariant.anyState_stays {ty : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade} {region : Safe.Region context}
    {step : Syntax.Core.Phrase (state :: context) (.code grade (.sum state ty))}
    (safe : Safe step (Safe.Invariant.anyState state region))
    (point : (Safe.Invariant.anyState state region).space.Carrier) :
    SFinite.safe
      (Hom.comp (Space.Monad.Laws.embed grade (Space.Types.space (.sum state ty)))
        (Safe.meaningOn step (Safe.Invariant.anyState state region) safe))
      ((Safe.Invariant.anyState state region).continues (ty := ty)) point :=
  Safe.safe_of_forall _ point fun outcome => by
    cases outcome with
    | inl _ => exact point.property
    | inr _ => trivial

end Invariant

/-! ### The loop body -/

section Body

variable {state ty : Syntax.Type.Ty} {grade : Syntax.Type.Grade}

/-- The continuation region of a state loop's bind: a continuing state paired
with the environment in the invariant, or any result. -/
def stateContinues (invariant : Safe.Invariant state context) :
    Safe.Region (.sum state ty :: state :: Syntax.Core.Code.stateAgain state ty :: context) :=
  fun point => Sum.elim (fun next => invariant (next, point.2.2.2)) (fun _ => True) point.1

/-- The continuation region is measurable over the body's environments and
outcomes, because the invariant is measurable over the environments it reaches. -/
@[trust_claim] theorem stateContinues_measurable {invariant : Safe.Invariant state context}
    (measurable : invariant.MeasurableOver invariant.outer) :
    (Space.product (invariant.body (result := ty)).space
        (Space.Types.space (.sum state ty))).toMeasurable.Measurable
      ((invariant.body (result := ty)).bindRegion (stateContinues invariant)) := by
  let tag : Hom
      (Space.product (invariant.body (result := ty)).space (Space.Types.space (.sum state ty)))
      (Space.Types.space (.sum state ty)) := Space.second _ _
  let reach : Hom (invariant.body (result := ty)).space invariant.outer.space :=
    Hom.subtypeLift
      (Hom.comp (Hom.comp (Space.second _ _) (Space.second _ _))
        (invariant.body (result := ty)).inclusion)
      _ fun point => ⟨point.val.1, point.property⟩
  let holds : Hom (Space.product (Space.Types.space state) invariant.outer.space)
      (Space.Types.space .bool) :=
    Hom.extend measurable (Hom.constant _ _ true) (Hom.constant _ _ false)
  let test : Hom
      (Space.product (invariant.body (result := ty)).space (Space.Types.space (.sum state ty)))
      (Space.Types.space .bool) :=
    Hom.cases (Hom.leftRegion_measurable tag)
      (Hom.comp holds
        (Space.pair (Hom.leftPart tag)
          (Hom.comp reach (Hom.comp (Space.first _ _) (Space.subtypeVal _ _)))))
      (Hom.constant _ _ true)
  have equal : (invariant.body (result := ty)).bindRegion (stateContinues invariant) =
      fun point => test point = true := by
    funext point
    obtain ⟨body, outcome⟩ := point
    apply propext
    cases outcome with
    | inl next =>
        have inside : Hom.leftRegion tag (body, Sum.inl next) := rfl
        have payload : Hom.leftPayload tag ⟨(body, Sum.inl next), inside⟩ = next :=
          Sum.inl.inj ((Hom.leftPayload_spec tag ⟨(body, Sum.inl next), inside⟩).symm.trans rfl)
        rw [show test (body, Sum.inl next) =
            holds (Hom.leftPayload tag ⟨(body, Sum.inl next), inside⟩, reach body)
            from Hom.cases_inside (Hom.leftRegion_measurable tag) _ _ _ inside,
          payload]
        by_cases member : invariant (next, body.val.2.2)
        · rw [Hom.extend_inside measurable _ _ (next, reach body) member]
          exact ⟨fun _ => rfl, fun _ => member⟩
        · rw [Hom.extend_outside measurable _ _ (next, reach body) member]
          exact ⟨fun held => absurd held member, fun false_ => Bool.noConfusion false_⟩
    | inr answer =>
        have outside : ¬Hom.leftRegion tag (body, Sum.inr answer) := Bool.false_ne_true
        rw [Hom.cases_outside (Hom.leftRegion_measurable tag) _ _ _ outside]
        exact ⟨fun _ => rfl, fun _ => trivial⟩
  rw [equal]
  intro random accepted
  exact test.map_random accepted
    (Measure.Space.discrete_measurable (fun value : Bool => value = true))

/-- The step beneath the state and `again` erases `again` to the step. -/
@[trust_claim] theorem stateSource_rename
    (step : Syntax.Core.Phrase (state :: context) (.code grade (.sum state ty))) :
    Syntax.Binding.PartialRenaming.renameOption (Syntax.Core.Code.stateSource step)
        (Safe.FixScope.root state ty context).drop = some step := by
  unfold Syntax.Core.Code.stateSource
  rw [Syntax.Binding.PartialRenaming.renameOption_rename _
      (Syntax.Binding.Renaming.lift
        (Syntax.Binding.Renaming.weaken (Syntax.Core.Code.stateAgain state ty)))
      _ (fun {_} boundVar => some boundVar) (by intro _ boundVar; cases boundVar <;> rfl)]
  exact Syntax.Binding.PartialRenaming.renameOption_identity _

/-- The step never names `again`. -/
@[trust_claim] theorem stateSource_omits
    (step : Syntax.Core.Phrase (state :: context) (.code grade (.sum state ty))) :
    (Safe.FixScope.root state ty context).omits (Syntax.Core.Code.stateSource step) = true := by
  unfold Safe.FixScope.omits
  rw [stateSource_rename]
  rfl

/-- The body names `again`, in the continuation's continuing branch. -/
@[trust_claim] theorem stateBody_omits
    (step : Syntax.Core.Phrase (state :: context) (.code grade (.sum state ty))) :
    (Safe.FixScope.root state ty context).omits (Syntax.Core.Phrase.bind (left := grade)
        (right := .sfin) (Syntax.Core.Code.stateSource step)
        (Syntax.Core.Code.stateTail context state ty)) = false := by
  unfold Safe.FixScope.omits
  show (Syntax.Core.Phrase.bind <$>
        Syntax.Binding.PartialRenaming.renameOption (Syntax.Core.Code.stateSource step)
          (Safe.FixScope.root state ty context).drop <*>
      Syntax.Binding.PartialRenaming.renameOption (Syntax.Core.Code.stateTail context state ty)
        (Syntax.Binding.PartialRenaming.lift (Safe.FixScope.root state ty context).drop)).isSome =
    false
  rw [stateSource_rename]
  rfl

/-- The step is safe beneath the state and `again` on the invariant's body
region, with the step's meaning at the state and the outer environment. -/
@[trust_claim] theorem stateSource_safe
    (step : Syntax.Core.Phrase (state :: context) (.code grade (.sum state ty)))
    {invariant : Safe.Invariant state context} (safe : Safe step invariant) :
    ∃ sourceSafe : Safe (Syntax.Core.Code.stateSource step) (invariant.body (result := ty)),
      ∀ point,
        Safe.meaningOn (Syntax.Core.Code.stateSource step) _ sourceSafe point =
          Safe.meaningOn step invariant safe ⟨(point.val.1, point.val.2.2), point.property⟩ := by
  let rename : Syntax.Binding.Renaming (state :: context)
      (state :: Syntax.Core.Code.stateAgain state ty :: context) :=
    Syntax.Binding.Renaming.lift
      (Syntax.Binding.Renaming.weaken (Syntax.Core.Code.stateAgain state ty))
  let body := invariant.body (result := ty)
  have images : Safe.Substitution.SafeKit.renaming.Images
      (Syntax.Binding.Substitution.ofRenaming rename) body :=
    ⟨fun boundVar => ⟨_, rfl⟩, fun _ => Safe.var _⟩
  have maps : ∀ point : body.space.Carrier, images.map point = (point.val.1, point.val.2.2) := by
    intro point
    apply Safe.Substitution.environment_ext
    intro _ boundVar
    cases boundVar with
    | head =>
        exact (Safe.Substitution.SafeKit.Images.lookup_map images .head point).trans
          (Safe.varOn_apply _ _ _)
    | tail boundVar =>
        exact (Safe.Substitution.SafeKit.Images.lookup_map images (.tail boundVar) point).trans
          (Safe.varOn_apply _ _ _)
  obtain ⟨substituted, equal⟩ := Safe.Substitution.denoteOn_subst Safe.Substitution.SafeKit.renaming step
    (Syntax.Binding.Substitution.ofRenaming rename) invariant body images
    (fun point => (maps point) ▸ point.property) safe
  unfold Syntax.Core.Code.stateSource
  rw [← Syntax.Core.Phrase.subst_ofRenaming]
  refine ⟨substituted, fun point => ?_⟩
  exact (equal point).trans (congrArg _ (Subtype.ext (maps point)))

/-- The step beneath the state and `again` is safe on the invariant's body
region only where the step is safe on the invariant. The step never reads
`again`, so any safe value may stand in for it. -/
@[trust_claim] theorem stateSource_reflect
    (step : Syntax.Core.Phrase (state :: context) (.code grade (.sum state ty)))
    {invariant : Safe.Invariant state context}
    (sourceSafe : Safe (Syntax.Core.Code.stateSource step) (invariant.body (result := ty))) :
    Safe step invariant := by
  let placeholder : Syntax.Core.Phrase context (.val (Syntax.Core.Code.stateAgain state ty)) :=
    .lam (.thunk .fail)
  let inverse : Syntax.Binding.Substitution
      (state :: Syntax.Core.Code.stateAgain state ty :: context) (state :: context) :=
    Syntax.Binding.Substitution.lift (Syntax.Binding.Substitution.single placeholder)
  have images : Safe.Substitution.SafeKit.substitution.Images inverse invariant :=
    Safe.Substitution.SafeKit.Images.ofSafe fun boundVar => by
      cases boundVar with
      | head => exact Safe.var _
      | tail boundVar =>
          cases boundVar with
          | head =>
              exact Safe.safe_restrict _ (fun _ _ => trivial)
                (Safe.rename _ _ (Safe.lamOn (Safe.thunk Safe.failOn)))
          | tail boundVar => exact Safe.var _
  have maps : ∀ point, invariant.body (result := ty) (images.map point) := by
    intro point
    have first : (images.map point).1 = point.val.1 :=
      (Safe.Substitution.SafeKit.Images.lookup_map images .head point).trans
        (Safe.varOn_apply _ _ _)
    have rest : (images.map point).2.2 = point.val.2 :=
      Safe.Substitution.environment_ext _ _ fun boundVar =>
        (Safe.Substitution.SafeKit.Images.lookup_map images (.tail (.tail boundVar)) point).trans
          (Safe.varOn_apply _ _ _)
    show invariant ((images.map point).1, (images.map point).2.2)
    rw [first, rest]
    exact point.property
  exact (Safe.Substitution.rename_safe_reflect step _ inverse
    (fun boundVar => by cases boundVar <;> rfl) images maps sourceSafe).1

/-- The continuation reads on the continuation region: the scrutinee's left
payloads lie in the invariant at the outer environment. -/
@[trust_claim] theorem stateTail_dom (invariant : Safe.Invariant state context) :
    (Safe.fixRead (Syntax.Core.Code.stateTail context state ty)
      ((Safe.FixScope.root state ty context).cons (.sum state ty)) invariant
      (stateContinues invariant)).Dom :=
  Safe.fixRead_sumCases rfl (Safe.var _) (fixChild_opened_dom_of
      (((Safe.FixScope.root state ty context).cons (.sum state ty)).cons state) _ rfl
      (Safe.fixRead_force rfl (Safe.fixRead_app ⟨rfl, rfl, rfl, Safe.var _, fun point => by
        show invariant (((Safe.denoteOn (Syntax.Core.Phrase.var .head) _).get _).apply point, _)
        rw [var_get_apply]
        obtain ⟨member, tagged⟩ := point.property
        have continuing : point.val.2.1 = Sum.inl point.val.1 :=
          (var_get_apply _ _ _).symm.trans tagged
        change Sum.elim (fun next => invariant (next, point.val.2.2.2.2)) (fun _ => True)
          point.val.2.1 at member
        rw [continuing] at member
        exact member⟩)))
    (fixChild_own_dom_of (((Safe.FixScope.root state ty context).cons (.sum state ty)).cons ty) _
      rfl (Safe.lift (Safe.ret (Safe.var _))))

/-- Wherever the continuation reads, a continuing state lies in the invariant
at the outer environment. -/
@[trust_claim] theorem stateTail_holds {invariant : Safe.Invariant state context}
    {continuation : Safe.Region
      (.sum state ty :: state :: Syntax.Core.Code.stateAgain state ty :: context)}
    (reading : (Safe.fixRead (Syntax.Core.Code.stateTail context state ty)
      ((Safe.FixScope.root state ty context).cons (.sum state ty)) invariant continuation).Dom)
    (point : continuation.space.Carrier) (next : (Space.Types.space state).Carrier)
    (continuing : point.val.1 = Sum.inl next) : invariant (next, point.val.2.2.2) := by
  obtain ⟨_, _, sameState, valueSafe, holds⟩ := Safe.fixRead_app_call (Safe.fixRead_force_child
    (fixChild_opened_dom (((Safe.FixScope.root state ty context).cons (.sum state ty)).cons state) _ rfl
      (Safe.fixRead_sumCases_first reading)))
  cases sameState
  have tagged :=
    (Safe.varOn_apply _ (Safe.fixRead_sumCases_scrutinee reading) point).trans continuing
  have member := holds ⟨(next, point.val), point.property, tagged⟩
  change invariant (((Safe.denoteOn (Syntax.Core.Phrase.var .head) _).get valueSafe).toFun _, _) at member
  exact Eq.mp (congrArg (fun value => invariant (value, _)) (var_get_apply _ valueSafe _)) member

/-- On a continuing state the continuation calls the approximant there, at the
outer environment. -/
@[trust_claim] theorem stateTail_continue (invariant : Safe.Invariant state context)
    (continuation : Safe.Region
      (.sum state ty :: state :: Syntax.Core.Code.stateAgain state ty :: context))
    (reading : (Safe.fixRead (Syntax.Core.Code.stateTail context state ty)
      ((Safe.FixScope.root state ty context).cons (.sum state ty)) invariant continuation).Dom)
    (family : SFinite.FamilyHom invariant.space (Space.Types.space ty))
    (point : continuation.space.Carrier) (next : (Space.Types.space state).Carrier)
    (continuing : point.val.1 = Sum.inl next) (member : invariant (next, point.val.2.2.2)) :
    ((Safe.fixRead (Syntax.Core.Code.stateTail context state ty)
            ((Safe.FixScope.root state ty context).cons (.sum state ty)) invariant continuation).get
          reading).operator
        family point = family ⟨(next, point.val.2.2.2), member⟩ := by
  let tag := Safe.meaningOn (Syntax.Core.Phrase.var .head) continuation
    (Safe.fixRead_sumCases_scrutinee reading)
  have read : tag point = point.val.1 := Safe.varOn_apply _ _ point
  have inside : Hom.leftRegion tag point := by
    change Sum.isLeft (tag point) = true
    rw [read, continuing]
    rfl
  refine (congrArg (fun reading : SFinite.PositiveMap invariant.space (Space.Types.space ty)
      continuation.space (Space.Types.space ty) =>
        reading.operator family point)
      (Safe.fixRead_sumCases_get (.var .head) _ _ _ _ _ reading)).trans ?_
  refine (SFinite.PositiveMap.cases_inside _ _ _ family point inside).trans ?_
  rw [fixChild_opened_get (((Safe.FixScope.root state ty context).cons (.sum state ty)).cons state)
      _ rfl,
    Safe.fixRead_force_get, Safe.fixRead_app_get]
  have payload : Hom.leftPayload tag ⟨point, inside⟩ = next :=
    Sum.inl.inj (((Hom.leftPayload_spec tag ⟨point, inside⟩).symm.trans read).trans continuing)
  exact congrArg family (Subtype.ext (Prod.ext ((var_get_apply _ _ _).trans payload) rfl))

/-- On a result the continuation returns it. -/
@[trust_claim] theorem stateTail_return (invariant : Safe.Invariant state context)
    (continuation : Safe.Region
      (.sum state ty :: state :: Syntax.Core.Code.stateAgain state ty :: context))
    (reading : (Safe.fixRead (Syntax.Core.Code.stateTail context state ty)
      ((Safe.FixScope.root state ty context).cons (.sum state ty)) invariant continuation).Dom)
    (family : SFinite.FamilyHom invariant.space (Space.Types.space ty))
    (point : continuation.space.Carrier) (value : (Space.Types.space ty).Carrier)
    (returned : point.val.1 = Sum.inr value) :
    ((Safe.fixRead (Syntax.Core.Code.stateTail context state ty)
            ((Safe.FixScope.root state ty context).cons (.sum state ty)) invariant continuation).get
          reading).operator
        family point = SFinite.unit _ value := by
  let tag := Safe.meaningOn (Syntax.Core.Phrase.var .head) continuation
    (Safe.fixRead_sumCases_scrutinee reading)
  have read : tag point = point.val.1 := Safe.varOn_apply _ _ point
  have outside : ¬Hom.leftRegion tag point := by
    change ¬Sum.isLeft (tag point) = true
    rw [read, returned]
    exact Bool.false_ne_true
  refine (congrArg (fun reading : SFinite.PositiveMap invariant.space (Space.Types.space ty)
      continuation.space (Space.Types.space ty) =>
        reading.operator family point)
      (Safe.fixRead_sumCases_get (.var .head) _ _ _ _ _ reading)).trans ?_
  refine (SFinite.PositiveMap.cases_outside _ _ _ family point outside).trans ?_
  rw [fixChild_own_get (((Safe.FixScope.root state ty context).cons (.sum state ty)).cons ty) _ rfl]
  refine (congrArg (Space.Monad.Laws.embed .sfin (Space.Types.space ty)).toFun
      ((congrFun (congrArg Hom.toFun (Safe.meaningOn_eq_get _ _ _)) _).symm.trans
        ((Safe.lift_apply _ _ _).trans (congrArg SFinite.ofProbability
          ((Safe.ret_apply _ _ _).trans (congrArg _ (Safe.varOn_apply _ _ _))))))).trans
    ?_
  have payload : Hom.rightPayload tag ⟨point, outside⟩ = value :=
    Sum.inr.inj (((Hom.rightPayload_spec tag ⟨point, outside⟩).symm.trans read).trans returned)
  exact (congrArg
      (fun answer => SFinite.ofProbability (Probability.pure (Space.Types.space ty) answer))
      payload).trans
    (SFinite.ofProbability_pure value)

/-- The body reads on the invariant: the step is safe there and puts no mass on
a continuing state outside it. -/
@[trust_claim] theorem stateBody_reading
    (step : Syntax.Core.Phrase (state :: context) (.code grade (.sum state ty)))
    {invariant : Safe.Invariant state context}
    (measurable : invariant.MeasurableOver invariant.outer) (safe : Safe step invariant)
    (stays : ∀ point,
      SFinite.safe (Hom.comp (Space.Monad.Laws.embed grade _) (Safe.meaningOn step invariant safe))
        (invariant.continues (ty := ty)) point) :
    (Safe.fixRead
      (Syntax.Core.Phrase.bind (left := grade) (right := .sfin) (Syntax.Core.Code.stateSource step)
        (Syntax.Core.Code.stateTail context state ty))
      (Safe.FixScope.root state ty context) invariant invariant.body).Dom := by
  obtain ⟨sourceSafe, sourceEqual⟩ := stateSource_safe step safe
  refine Safe.fixRead_bind
    (fixChild_own_dom_of (Safe.FixScope.root state ty context) (Syntax.Core.Code.stateSource step)
      (stateSource_omits step) sourceSafe)
    (stateContinues invariant) (stateContinues_measurable measurable)
    (fixChild_opened_dom_of ((Safe.FixScope.root state ty context).cons (.sum state ty)) _ rfl
      (stateTail_dom invariant))
    fun family point => ?_
  rw [fixChild_own_get (Safe.FixScope.root state ty context) (Syntax.Core.Code.stateSource step)
      (stateSource_omits step),
    ← Safe.meaningOn_eq_get]
  have safeAt := stays ⟨(point.val.1, point.val.2.2), point.property⟩
  unfold SFinite.safe at safeAt ⊢
  refine Eq.trans ?_ safeAt
  have lawEqual := congrArg (Space.Monad.Laws.embed grade (Space.Types.space (.sum state ty))).toFun
    (sourceEqual point)
  exact congrArg
    (fun law : (SFinite.object (Space.Types.space (.sum state ty))).Carrier =>
      law.val (Measure.Set.complement (fun value => stateContinues invariant (value, point.val))))
    lawEqual

/-- At every approximant the body binds the step at its point into the
approximant on continuing states and the unit on results. The approximant may be
read through any family on states that agrees with it at the point's
environment. -/
@[trust_claim] theorem stateBody_apply
    (step : Syntax.Core.Phrase (state :: context) (.code grade (.sum state ty)))
    {invariant : Safe.Invariant state context} (safe : Safe step invariant)
    (reading : (Safe.fixRead
      (Syntax.Core.Phrase.bind (left := grade) (right := .sfin) (Syntax.Core.Code.stateSource step)
        (Syntax.Core.Code.stateTail context state ty))
      (Safe.FixScope.root state ty context) invariant invariant.body).Dom)
    (family : SFinite.FamilyHom invariant.space (Space.Types.space ty))
    (point : invariant.space.Carrier)
    (next : SFinite.FamilyHom (Space.Types.space state) (Space.Types.space ty))
    (agrees : ∀ current (member : invariant (current, point.val.2)),
      next current = family ⟨(current, point.val.2), member⟩) :
    ((Safe.fixRead
            (Syntax.Core.Phrase.bind (left := grade) (right := .sfin)
              (Syntax.Core.Code.stateSource step) (Syntax.Core.Code.stateTail context state ty))
            (Safe.FixScope.root state ty context) invariant invariant.body).get
          reading).operator
        family (invariant.entry point) =
      SFinite.bind
        (Space.Monad.Laws.embed grade (Space.Types.space (.sum state ty))
          (Safe.meaningOn step invariant safe point))
        (Space.copair next (SFinite.unit _)) := by
  obtain ⟨sourceSafe, sourceEqual⟩ := stateSource_safe step safe
  let entry := invariant.entry (result := ty) point
  let stepLaw := Space.Monad.Laws.embed grade (Space.Types.space (.sum state ty))
    (Safe.meaningOn step invariant safe point)
  let kernel := Space.copair next (SFinite.unit (Space.Types.space ty))
  refine (Safe.fixRead_bind_apply (Syntax.Core.Code.stateSource step)
      (Syntax.Core.Code.stateTail context state ty) (Safe.FixScope.root state ty context) invariant
      _ reading family entry).trans
    ?_
  refine (SFinite.glue_congr_at _ (Hom.constant (Space.Types.space .unit) _ stepLaw) _
      (by
        exact (Space.product (Space.Types.space .unit)
          (Space.Types.space (.sum state ty))).toMeasurable.univ)
      _ (Hom.comp kernel (Hom.comp (Space.second _ _) (Space.subtypeVal _ Measure.Set.univ)))
      (rightPoint := ()) ?_
      ((Classical.choose_spec (Safe.fixRead_bind_rest reading)).2.2 family entry)
      (Safe.safe_of_forall (Hom.constant (Space.Types.space .unit) _ stepLaw)
        (region := Measure.Set.univ) (() : Unit) fun _ => trivial)
      ?_).trans
    (bind_eq_glue (Hom.constant (Space.Types.space .unit) _ stepLaw) kernel ()).symm
  · rw [fixChild_own_get (Safe.FixScope.root state ty context) (Syntax.Core.Code.stateSource step)
        (stateSource_omits step),
      ← Safe.meaningOn_eq_get]
    exact congrArg (Space.Monad.Laws.embed grade (Space.Types.space (.sum state ty))).toFun
      (sourceEqual entry)
  · intro outcome leftMember _
    rw [fixChild_opened_get ((Safe.FixScope.root state ty context).cons (.sum state ty))
        (Syntax.Core.Code.stateTail context state ty) rfl]
    have tailReading := fixChild_opened_dom
      ((Safe.FixScope.root state ty context).cons (.sum state ty))
      (Syntax.Core.Code.stateTail context state ty) rfl
      (Classical.choose_spec (Safe.fixRead_bind_rest reading)).2.1
    let continued := (invariant.body (result := ty)).bindMap
      (Classical.choose (Safe.fixRead_bind_rest reading)) ⟨(entry, outcome), leftMember⟩
    cases outcome with
    | inl current =>
        have member := stateTail_holds tailReading continued current rfl
        exact (stateTail_continue invariant _ tailReading family continued current rfl member).trans
          (agrees current member).symm
    | inr value => exact stateTail_return invariant _ tailReading family continued value rfl

end Body

/-! ### The rule -/

section Rule

variable {state ty : Syntax.Type.Ty} {grade : Syntax.Type.Grade}

/-- The canonical step family at an environment: the step's law at each state
the invariant pairs with the environment, and zero elsewhere. -/
noncomputable def stateStep
    (step : Syntax.Core.Phrase (state :: context) (.code grade (.sum state ty)))
    {invariant : Safe.Invariant state context}
    (measurable : invariant.MeasurableOver invariant.outer) (safe : Safe step invariant)
    (environment : (Space.Types.environment context).Carrier) :
    SFinite.FamilyHom (Space.Types.space state) (Space.Types.space (.sum state ty)) :=
  SFinite.extendZero (invariant.states_measurable measurable environment)
    (Hom.comp (Hom.comp (Space.Monad.Laws.embed grade _) (Safe.meaningOn step invariant safe))
      (Hom.subtypeLift
        (Space.pair (Space.subtypeVal _ _)
          (Hom.constant _ (Space.Types.environment context) environment))
        _ fun current => current.property))

/-- The canonical step family is the step's law on the section. -/
@[trust_claim] theorem stateStep_apply
    (step : Syntax.Core.Phrase (state :: context) (.code grade (.sum state ty)))
    {invariant : Safe.Invariant state context}
    (measurable : invariant.MeasurableOver invariant.outer) (safe : Safe step invariant)
    (environment : (Space.Types.environment context).Carrier)
    (current : (Space.Types.space state).Carrier) (member : invariant (current, environment)) :
    stateStep step measurable safe environment current =
      Space.Monad.Laws.embed grade (Space.Types.space (.sum state ty))
        (Safe.meaningOn step invariant safe ⟨(current, environment), member⟩) :=
  SFinite.extendZero_inside (invariant.states_measurable measurable environment) _ current member

/-- To prove a state loop safe, give an invariant containing the initial
states and show that each step is safe on the invariant and preserves it. -/
@[trust_claim] theorem stateFix_safe (init : Syntax.Core.Phrase context (.val state))
    (step : Syntax.Core.Phrase (state :: context) (.code grade (.sum state ty)))
    {region : Safe.Region context} (initSafe : Safe init region)
    (invariant : Safe.Invariant state context)
    (measurable : invariant.MeasurableOver invariant.outer)
    (roots : ∀ point, invariant (Safe.meaningOn init region initSafe point, point.val))
    (stepSafe : Safe step invariant)
    (stays : ∀ point,
      SFinite.safe
        (Hom.comp (Space.Monad.Laws.embed grade _) (Safe.meaningOn step invariant stepSafe))
        (invariant.continues (ty := ty)) point) :
    Safe (Syntax.Core.Code.stateFix init step) region := by
  cases grade <;>
    exact Safe.fixOn initSafe
      ⟨invariant,
        Safe.Invariant.measurableOver_of_roots measurable (Safe.meaningOn init region initSafe)
          roots,
        fun point => Safe.meaningOn_eq_get init region initSafe ▸ roots point,
        fixChild_opened_dom_of (Safe.FixScope.root state ty context) _ (stateBody_omits step)
          (stateBody_reading step measurable stepSafe stays)⟩

/-- A safe state loop has a safe initial state lying in an invariant on which
the step is safe. -/
@[trust_claim] theorem stateFix_step_safe (init : Syntax.Core.Phrase context (.val state))
    (step : Syntax.Core.Phrase (state :: context) (.code grade (.sum state ty)))
    {region : Safe.Region context} (safe : Safe (Syntax.Core.Code.stateFix init step) region) :
    ∃ (initSafe : Safe init region) (invariant : Safe.Invariant state context),
      (∀ point, invariant (Safe.meaningOn init region initSafe point, point.val)) ∧
        Safe step invariant := by
  cases grade <;>
    · obtain ⟨invariant, _, roots, child⟩ := Safe.fix_held safe
      have reading :=
        fixChild_opened_dom (Safe.FixScope.root state ty context) _ (stateBody_omits step) child
      exact ⟨Safe.fix_init safe, invariant,
        fun point => (Safe.meaningOn_eq_get init region (Safe.fix_init safe)).symm ▸ roots point,
        stateSource_reflect step
          (fixChild_own_dom (Safe.FixScope.root state ty context)
            (Syntax.Core.Code.stateSource step) (stateSource_omits step)
            (Safe.fixRead_bind_source reading))⟩

/-- Fix an environment. A state loop has the least law of the corresponding
loop in Probability, starting at the given initial state. We may use any
family of steps that agrees with the program's step on the states in this
environment. -/
@[trust_claim] theorem stateFix_get (init : Syntax.Core.Phrase context (.val state))
    (step : Syntax.Core.Phrase (state :: context) (.code grade (.sum state ty)))
    {region : Safe.Region context} (safe : Safe (Syntax.Core.Code.stateFix init step) region)
    (initSafe : Safe init region) (invariant : Safe.Invariant state context)
    (measurable : invariant.MeasurableOver invariant.outer)
    (roots : ∀ point, invariant (Safe.meaningOn init region initSafe point, point.val))
    (stepSafe : Safe step invariant)
    (stays : ∀ point,
      SFinite.safe
        (Hom.comp (Space.Monad.Laws.embed grade _) (Safe.meaningOn step invariant stepSafe))
        (invariant.continues (ty := ty)) point)
    (stepAt : region.space.Carrier →
      SFinite.FamilyHom (Space.Types.space state) (Space.Types.space (.sum state ty)))
    (agrees : ∀ point current (member : invariant (current, point.val)),
      stepAt point current =
        Space.Monad.Laws.embed grade (Space.Types.space (.sum state ty))
          (Safe.meaningOn step invariant stepSafe ⟨(current, point.val), member⟩))
    (point : region.space.Carrier) :
    Safe.meaningOn (Syntax.Core.Code.stateFix init step) region safe point =
      SFinite.least (SFinite.stateLoop (stepAt point))
        (Safe.meaningOn init region initSafe point) := by
  refine (congrArg (fun reading => reading point) (Safe.meaningOn_eq_get _ region safe)).trans ?_
  cases grade <;>
    · refine (Safe.fix_get_eq_with init _ safe invariant initSafe
          (fun point => Safe.meaningOn_eq_get init region initSafe ▸ roots point)
          (fixChild_opened_dom_of _ _ (stateBody_omits step)
            (stateBody_reading step measurable stepSafe stays))
          point).trans
        ?_
      refine SFinite.least_congr_related _ _
        (fun (here : invariant.space.Carrier) (current : (Space.Types.space state).Carrier) =>
          here.val = (current, point.val))
        ?_ _ _
        (congrArg (fun value => (value, point.val))
          (congrArg (fun reading => reading point)
            (Safe.meaningOn_eq_get init region initSafe))).symm
      intro family loopFamily families here current related
      rw [fixChild_opened_get (Safe.FixScope.root state ty context)
          (Syntax.Core.Code.stateBody (Syntax.Core.Code.stateSource step)) (stateBody_omits step)]
      refine (stateBody_apply step stepSafe (stateBody_reading step measurable stepSafe stays)
          family here loopFamily fun next member =>
            (families _ next (congrArg (Prod.mk next) (congrArg Prod.snd related))).symm).trans
        ?_
      rw [SFinite.stateLoop_operator]
      show _ = SFinite.bind (stepAt point current) (Space.copair loopFamily (SFinite.unit _))
      rw [agrees point current (related ▸ here.property)]
      obtain ⟨⟨hereState, hereOuter⟩, hereMember⟩ := here
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj related
      rfl

/-- Compute the law of a state loop using the canonical family of steps. -/
@[trust_claim] theorem stateFix_get_stateStep (init : Syntax.Core.Phrase context (.val state))
    (step : Syntax.Core.Phrase (state :: context) (.code grade (.sum state ty)))
    {region : Safe.Region context} (safe : Safe (Syntax.Core.Code.stateFix init step) region)
    (initSafe : Safe init region) (invariant : Safe.Invariant state context)
    (measurable : invariant.MeasurableOver invariant.outer)
    (roots : ∀ point, invariant (Safe.meaningOn init region initSafe point, point.val))
    (stepSafe : Safe step invariant)
    (stays : ∀ point,
      SFinite.safe
        (Hom.comp (Space.Monad.Laws.embed grade _) (Safe.meaningOn step invariant stepSafe))
        (invariant.continues (ty := ty)) point)
    (point : region.space.Carrier) :
    Safe.meaningOn (Syntax.Core.Code.stateFix init step) region safe point =
      SFinite.least (SFinite.stateLoop (stateStep step measurable stepSafe point.val))
        (Safe.meaningOn init region initSafe point) :=
  stateFix_get init step safe initSafe invariant measurable roots stepSafe stays
    (fun point => stateStep step measurable stepSafe point.val)
    (fun point => stateStep_apply step measurable stepSafe point.val) point

/-- If the loop is safe and its step is safe everywhere, we can use the step's
law at each environment to characterize the loop by its least law. -/
@[trust_claim] theorem stateFix_get_of_safe (init : Syntax.Core.Phrase context (.val state))
    (step : Syntax.Core.Phrase (state :: context) (.code grade (.sum state ty)))
    {region : Safe.Region context} (safe : Safe (Syntax.Core.Code.stateFix init step) region)
    (initSafe : Safe init region) (stepSafe : Safe step Measure.Set.univ)
    (point : region.space.Carrier) :
    Safe.meaningOn (Syntax.Core.Code.stateFix init step) region safe point =
      SFinite.least
        (SFinite.stateLoop
          (Hom.comp
            (Hom.comp (Space.Monad.Laws.embed grade (Space.Types.space (.sum state ty)))
              (Safe.Meaning.meaning step stepSafe))
            (Space.pair (Hom.identity _)
              (Hom.constant _ (Space.Types.environment context) point.val))))
        (Safe.meaningOn init region initSafe point) := by
  refine (congrArg (fun reading => reading point) (Safe.meaningOn_eq_get _ region safe)).trans ?_
  cases grade <;>
    · obtain ⟨invariant, _, roots, child⟩ := Safe.fix_held safe
      have reading :=
        fixChild_opened_dom (Safe.FixScope.root state ty context) _ (stateBody_omits step) child
      have stepOn : Safe step invariant :=
        stateSource_reflect step
          (fixChild_own_dom (Safe.FixScope.root state ty context)
            (Syntax.Core.Code.stateSource step) (stateSource_omits step)
            (Safe.fixRead_bind_source reading))
      refine (Safe.fix_get_eq_with init _ safe invariant initSafe roots child point).trans ?_
      refine SFinite.least_congr_related _ _
        (fun (here : invariant.space.Carrier) (current : (Space.Types.space state).Carrier) =>
          here.val = (current, point.val))
        ?_ _ _
        (congrArg (fun value => (value, point.val))
          (congrArg (fun reading => reading point)
            (Safe.meaningOn_eq_get init region initSafe))).symm
      intro family loopFamily families here current related
      rw [fixChild_opened_get (Safe.FixScope.root state ty context)
          (Syntax.Core.Code.stateBody (Syntax.Core.Code.stateSource step)) (stateBody_omits step)]
      refine (stateBody_apply step stepOn reading family here loopFamily fun next member =>
            (families _ next (congrArg (Prod.mk next) (congrArg Prod.snd related))).symm).trans
        ?_
      rw [SFinite.stateLoop_operator]
      obtain ⟨⟨hereState, hereOuter⟩, hereMember⟩ := here
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj related
      exact congrArg
        (fun law => SFinite.bind ((Space.Monad.Laws.embed _ _).toFun law)
          (Space.copair loopFamily (SFinite.unit _)))
        (Safe.Meaning.meaningOn_eq_meaning step stepSafe stepOn
          ⟨(hereState, point.val), hereMember⟩)

/-- A step family that agrees with the step is a Probability invariant on each
environment's states when the step has mass one there: it never leaves them. -/
@[trust_claim] theorem stateStep_invariant
    (step : Syntax.Core.Phrase (state :: context) (.code grade (.sum state ty)))
    {invariant : Safe.Invariant state context} (stepSafe : Safe step invariant)
    (stays : ∀ point,
      SFinite.safe
        (Hom.comp (Space.Monad.Laws.embed grade _) (Safe.meaningOn step invariant stepSafe))
        (invariant.continues (ty := ty)) point)
    (massOne : ∀ point,
      (Space.Monad.Laws.embed grade (Space.Types.space (.sum state ty))
            (Safe.meaningOn step invariant stepSafe point)).val
          Measure.Set.univ = Real.ENNReal.one)
    (environment : (Space.Types.environment context).Carrier)
    (stepAt : SFinite.FamilyHom (Space.Types.space state) (Space.Types.space (.sum state ty)))
    (agrees : ∀ current (member : invariant (current, environment)),
      stepAt current =
        Space.Monad.Laws.embed grade (Space.Types.space (.sum state ty))
          (Safe.meaningOn step invariant stepSafe ⟨(current, environment), member⟩)) :
    SFinite.Invariant stepAt (invariant.states environment) := by
  refine ⟨fun current member => ?_, fun current member => ?_⟩
  · rw [agrees current member]
    exact massOne _
  · rw [agrees current member]
    have escape : SFinite.escape (Space.Types.space ty) (invariant.states environment) =
        Measure.Set.complement (fun outcome =>
          invariant.continues (ty := ty) (⟨(current, environment), member⟩, outcome)) := by
      funext outcome
      cases outcome with
      | inl _ => rfl
      | inr _ => exact propext ⟨False.elim, fun excluded => excluded trivial⟩
    rw [escape]
    exact stays ⟨(current, environment), member⟩

/-- We can promote a safe loop when its least law has mass one in every
environment in the region. -/
@[trust_claim] theorem stateLoop_safe (init : Syntax.Core.Phrase context (.val state))
    (step : Syntax.Core.Phrase (state :: context) (.code grade (.sum state ty)))
    {region : Safe.Region context} (initSafe : Safe init region)
    (invariant : Safe.Invariant state context)
    (measurable : invariant.MeasurableOver invariant.outer)
    (roots : ∀ point, invariant (Safe.meaningOn init region initSafe point, point.val))
    (stepSafe : Safe step invariant)
    (stays : ∀ point,
      SFinite.safe
        (Hom.comp (Space.Monad.Laws.embed grade _) (Safe.meaningOn step invariant stepSafe))
        (invariant.continues (ty := ty)) point)
    (stepAt : region.space.Carrier →
      SFinite.FamilyHom (Space.Types.space state) (Space.Types.space (.sum state ty)))
    (agrees : ∀ point current (member : invariant (current, point.val)),
      stepAt point current =
        Space.Monad.Laws.embed grade (Space.Types.space (.sum state ty))
          (Safe.meaningOn step invariant stepSafe ⟨(current, point.val), member⟩))
    (probability : ∀ point,
      Measure.Measure.IsProbability (SFinite.least (SFinite.stateLoop (stepAt point))
        (Safe.meaningOn init region initSafe point)).val) :
    Safe (Syntax.Core.Code.stateLoop init step) region :=
  Safe.promoteOn (stateFix_safe init step initSafe invariant measurable roots stepSafe stays)
    fun point => by
      rw [stateFix_get init step _ initSafe invariant measurable roots stepSafe stays stepAt agrees
          point]
      exact probability point

/-- Suppose each step has mass one. If the mass of executions still running
from the initial state tends to zero, we can promote the loop. -/
@[trust_claim] theorem stateLoop_safe_of_running (init : Syntax.Core.Phrase context (.val state))
    (step : Syntax.Core.Phrase (state :: context) (.code grade (.sum state ty)))
    {region : Safe.Region context} (initSafe : Safe init region)
    (invariant : Safe.Invariant state context)
    (measurable : invariant.MeasurableOver invariant.outer)
    (roots : ∀ point, invariant (Safe.meaningOn init region initSafe point, point.val))
    (stepSafe : Safe step invariant)
    (stays : ∀ point,
      SFinite.safe
        (Hom.comp (Space.Monad.Laws.embed grade _) (Safe.meaningOn step invariant stepSafe))
        (invariant.continues (ty := ty)) point)
    (massOne : ∀ point,
      (Space.Monad.Laws.embed grade (Space.Types.space (.sum state ty))
            (Safe.meaningOn step invariant stepSafe point)).val
          Measure.Set.univ = Real.ENNReal.one)
    (stepAt : region.space.Carrier →
      SFinite.FamilyHom (Space.Types.space state) (Space.Types.space (.sum state ty)))
    (agrees : ∀ point current (member : invariant (current, point.val)),
      stepAt point current =
        Space.Monad.Laws.embed grade (Space.Types.space (.sum state ty))
          (Safe.meaningOn step invariant stepSafe ⟨(current, point.val), member⟩))
    (vanishes : ∀ point,
      Real.ENNReal.iInf (fun n =>
          (SFinite.running (stepAt point) n (Safe.meaningOn init region initSafe point)).val
            Measure.Set.univ) = Real.ENNReal.zero) :
    Safe (Syntax.Core.Code.stateLoop init step) region :=
  stateLoop_safe init step initSafe invariant measurable roots stepSafe stays stepAt agrees
    fun point =>
      (SFinite.least_stateLoop_probability_iff
          (stateStep_invariant step stepSafe stays massOne point.val (stepAt point) (agrees point))
          _ (roots point)).mpr
        (vanishes point)

/-- Suppose each step has mass one and the probability of continuing is
bounded by a function of the state. If this bound starts below one and never
increases on continuation, we can promote the loop. -/
@[trust_claim] theorem stateLoop_safe_of_bound (init : Syntax.Core.Phrase context (.val state))
    (step : Syntax.Core.Phrase (state :: context) (.code grade (.sum state ty)))
    {region : Safe.Region context} (initSafe : Safe init region)
    (invariant : Safe.Invariant state context)
    (measurable : invariant.MeasurableOver invariant.outer)
    (roots : ∀ point, invariant (Safe.meaningOn init region initSafe point, point.val))
    (stepSafe : Safe step invariant)
    (stays : ∀ point,
      SFinite.safe
        (Hom.comp (Space.Monad.Laws.embed grade _) (Safe.meaningOn step invariant stepSafe))
        (invariant.continues (ty := ty)) point)
    (massOne : ∀ point,
      (Space.Monad.Laws.embed grade (Space.Types.space (.sum state ty))
            (Safe.meaningOn step invariant stepSafe point)).val
          Measure.Set.univ = Real.ENNReal.one)
    (stepAt : region.space.Carrier →
      SFinite.FamilyHom (Space.Types.space state) (Space.Types.space (.sum state ty)))
    (agrees : ∀ point current (member : invariant (current, point.val)),
      stepAt point current =
        Space.Monad.Laws.embed grade (Space.Types.space (.sum state ty))
          (Safe.meaningOn step invariant stepSafe ⟨(current, point.val), member⟩))
    (bound : region.space.Carrier → (Space.Types.space state).Carrier → Real.ENNReal)
    (settles : ∀ point current,
      invariant (current, point.val) →
        (stepAt point current).val.AE (fun outcome =>
          Sum.elim (fun next => Real.ENNReal.le (bound point next) (bound point current))
            (fun _ => True) outcome))
    (continues : ∀ point current,
      invariant (current, point.val) →
        Real.ENNReal.le ((SFinite.running (stepAt point) 1 current).val Measure.Set.univ)
          (bound point current))
    (below : ∀ point,
      Real.ENNReal.lt (bound point (Safe.meaningOn init region initSafe point)) Real.ENNReal.one) :
    Safe (Syntax.Core.Code.stateLoop init step) region :=
  stateLoop_safe init step initSafe invariant measurable roots stepSafe stays stepAt agrees
    fun point =>
      SFinite.least_stateLoop_probability_of_bound
        (stateStep_invariant step stepSafe stays massOne point.val (stepAt point) (agrees point))
        (settles point) (continues point) _ (roots point) (below point)

/-- We can promote a loop whose steps have mass one if a potential finite at
the initial state decreases in expectation by at least a fixed positive amount
per step. -/
@[trust_claim] theorem stateLoop_safe_of_drift (init : Syntax.Core.Phrase context (.val state))
    (step : Syntax.Core.Phrase (state :: context) (.code grade (.sum state ty)))
    {region : Safe.Region context} (initSafe : Safe init region)
    (invariant : Safe.Invariant state context)
    (measurable : invariant.MeasurableOver invariant.outer)
    (roots : ∀ point, invariant (Safe.meaningOn init region initSafe point, point.val))
    (stepSafe : Safe step invariant)
    (stays : ∀ point,
      SFinite.safe
        (Hom.comp (Space.Monad.Laws.embed grade _) (Safe.meaningOn step invariant stepSafe))
        (invariant.continues (ty := ty)) point)
    (massOne : ∀ point,
      (Space.Monad.Laws.embed grade (Space.Types.space (.sum state ty))
            (Safe.meaningOn step invariant stepSafe point)).val
          Measure.Set.univ = Real.ENNReal.one)
    (stepAt : region.space.Carrier →
      SFinite.FamilyHom (Space.Types.space state) (Space.Types.space (.sum state ty)))
    (agrees : ∀ point current (member : invariant (current, point.val)),
      stepAt point current =
        Space.Monad.Laws.embed grade (Space.Types.space (.sum state ty))
          (Safe.meaningOn step invariant stepSafe ⟨(current, point.val), member⟩))
    (potential : region.space.Carrier → Hom (Space.Types.space state) SFinite.weightSpace)
    (rate : region.space.Carrier → Real.ENNReal)
    (positive : ∀ point, rate point ≠ Real.ENNReal.zero)
    (decrease : ∀ point current,
      invariant (current, point.val) →
        Real.ENNReal.le
          (Real.ENNReal.add
            (Measure.lintegral (stepAt point current).val
              (SFinite.continuedPotential (Space.Types.space ty) (potential point)))
            (rate point))
          (potential point current))
    (finite : ∀ point,
      Real.ENNReal.Finite (potential point (Safe.meaningOn init region initSafe point))) :
    Safe (Syntax.Core.Code.stateLoop init step) region :=
  stateLoop_safe init step initSafe invariant measurable roots stepSafe stays stepAt agrees
    fun point =>
      SFinite.least_stateLoop_probability_of_drift
        (stateStep_invariant step stepSafe stays massOne point.val (stepAt point) (agrees point))
        (potential point) (positive point) (decrease point) _ (roots point) (finite point)

/-- Two steps whose laws agree on an invariant agree on whether they leave it. -/
@[trust_claim] theorem stays_congr {first second : Syntax.Type.Grade}
    {firstStep : Syntax.Core.Phrase (state :: context) (.code first (.sum state ty))}
    {secondStep : Syntax.Core.Phrase (state :: context) (.code second (.sum state ty))}
    {invariant : Safe.Invariant state context} {firstSafe : Safe firstStep invariant}
    {secondSafe : Safe secondStep invariant}
    (same : ∀ point,
      Space.Monad.Laws.embed first (Space.Types.space (.sum state ty))
          (Safe.meaningOn firstStep invariant firstSafe point) =
        Space.Monad.Laws.embed second (Space.Types.space (.sum state ty))
          (Safe.meaningOn secondStep invariant secondSafe point))
    (stays : ∀ point,
      SFinite.safe
        (Hom.comp (Space.Monad.Laws.embed first _) (Safe.meaningOn firstStep invariant firstSafe))
        (invariant.continues (ty := ty)) point)
    (point : invariant.space.Carrier) :
    SFinite.safe
      (Hom.comp (Space.Monad.Laws.embed second _) (Safe.meaningOn secondStep invariant secondSafe))
      (invariant.continues (ty := ty)) point := by
  have composite : Hom.comp (Space.Monad.Laws.embed first (Space.Types.space (.sum state ty)))
        (Safe.meaningOn firstStep invariant firstSafe) =
      Hom.comp (Space.Monad.Laws.embed second (Space.Types.space (.sum state ty)))
        (Safe.meaningOn secondStep invariant secondSafe) := Hom.ext same
  rw [← composite]
  exact stays point

/-- If two steps agree in law on an invariant preserved by the first, their
loops agree in law there. The steps may have different grades and
implementations. -/
@[trust_claim] theorem meaningOn_stateFix_congr {first second : Syntax.Type.Grade}
    (init : Syntax.Core.Phrase context (.val state))
    (firstStep : Syntax.Core.Phrase (state :: context) (.code first (.sum state ty)))
    (secondStep : Syntax.Core.Phrase (state :: context) (.code second (.sum state ty)))
    {region : Safe.Region context}
    (firstFix : Safe (Syntax.Core.Code.stateFix init firstStep) region)
    (secondFix : Safe (Syntax.Core.Code.stateFix init secondStep) region)
    (initSafe : Safe init region) (invariant : Safe.Invariant state context)
    (measurable : invariant.MeasurableOver invariant.outer)
    (roots : ∀ point, invariant (Safe.meaningOn init region initSafe point, point.val))
    (firstSafe : Safe firstStep invariant) (secondSafe : Safe secondStep invariant)
    (stays : ∀ point,
      SFinite.safe
        (Hom.comp (Space.Monad.Laws.embed first _) (Safe.meaningOn firstStep invariant firstSafe))
        (invariant.continues (ty := ty)) point)
    (same : ∀ point,
      Space.Monad.Laws.embed first (Space.Types.space (.sum state ty))
          (Safe.meaningOn firstStep invariant firstSafe point) =
        Space.Monad.Laws.embed second (Space.Types.space (.sum state ty))
          (Safe.meaningOn secondStep invariant secondSafe point)) :
    Safe.meaningOn (Syntax.Core.Code.stateFix init firstStep) region firstFix =
      Safe.meaningOn (Syntax.Core.Code.stateFix init secondStep) region secondFix :=
  Hom.ext
    fun point => by
      exact (stateFix_get_stateStep init firstStep firstFix initSafe invariant measurable roots
          firstSafe stays point).trans
        (stateFix_get init secondStep secondFix initSafe invariant measurable roots secondSafe
          (stays_congr same stays) (fun point => stateStep firstStep measurable firstSafe point.val)
          (fun point current member =>
            (stateStep_apply firstStep measurable firstSafe point.val current member).trans
              (same _))
          point).symm

/-- Suppose a step agrees with the step of a promoted loop on an invariant the
latter preserves. The new loop is safe wherever the promoted loop is safe. -/
@[trust_claim] theorem stateLoop_congr_safe {first second : Syntax.Type.Grade}
    (init : Syntax.Core.Phrase context (.val state))
    (firstStep : Syntax.Core.Phrase (state :: context) (.code first (.sum state ty)))
    (secondStep : Syntax.Core.Phrase (state :: context) (.code second (.sum state ty)))
    {region : Safe.Region context}
    (firstLoop : Safe (Syntax.Core.Code.stateLoop init firstStep) region)
    (initSafe : Safe init region) (invariant : Safe.Invariant state context)
    (measurable : invariant.MeasurableOver invariant.outer)
    (roots : ∀ point, invariant (Safe.meaningOn init region initSafe point, point.val))
    (firstSafe : Safe firstStep invariant) (secondSafe : Safe secondStep invariant)
    (stays : ∀ point,
      SFinite.safe
        (Hom.comp (Space.Monad.Laws.embed first _) (Safe.meaningOn firstStep invariant firstSafe))
        (invariant.continues (ty := ty)) point)
    (same : ∀ point,
      Space.Monad.Laws.embed first (Space.Types.space (.sum state ty))
          (Safe.meaningOn firstStep invariant firstSafe point) =
        Space.Monad.Laws.embed second (Space.Types.space (.sum state ty))
          (Safe.meaningOn secondStep invariant secondSafe point)) :
    Safe (Syntax.Core.Code.stateLoop init secondStep) region :=
  have secondFix := stateFix_safe init secondStep initSafe invariant measurable roots secondSafe
    (stays_congr same stays)
  Safe.promoteOn secondFix fun point => by
    rw [← meaningOn_stateFix_congr init firstStep secondStep (Safe.promote_body firstLoop) secondFix
        initSafe invariant measurable roots firstSafe secondSafe stays same]
    exact Safe.promote_probability firstLoop point

end Rule

end RePPL.Ch.Meaning.Fix.StateLoop
