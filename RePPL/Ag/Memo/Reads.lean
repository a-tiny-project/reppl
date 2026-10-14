import RePPL.Ag.Memo.Plan
import RePPL.Ch.Semantics.Renaming
import RePPL.Ch.HigherOrder.Reads
import RePPL.Ch.Semantics.CountableMemo
import RePPL.Ag.Lanewise.Product
import Problib.Measure.Kernel.Pi.Reads
import Trust.Claim

/-! # Reading a memo table at its read sites

`memReads?` rewrites `t ← mem κ body; K` when `K` uses `t` only by reading it
at keys of the enclosing context. The rewrite draws the body only at each
key's first site and returns a synthesized closed value at duplicate lanes.
Each read takes its key's first lane. If synthesis refuses, the old sampler
still draws at every site. `memReads_sound` proves the rewrite has the source's
kernel.

The proof cuts at the reads. The continuation is the abstracted continuation
read at the table's values at the keys (`readPlan_subst`), and the rewrite is
the same abstracted continuation read at the lanes of the first sites. So both
programs are the abstracted continuation integrated against a law on the read
values, and the two laws agree: entries of a table at distinct keys are
independent with the body's laws (`Pi.IsProduct.reads_mixed`), and so are the lanes
of a `vmap` (`GradedKernel.product_lanes_isProduct`).
-/

set_option autoImplicit false

namespace RePPL.Ag.Memo

open RePPL.Ch RePPL.Ch.Semantics
open Problib.Measure

/-! ### The lanes of a one-dimensional `vmap` are independent -/

namespace GradedKernel

open RePPL.Ch.Semantics.GradedKernel

/-- The coordinates of a finite product of probability kernels are
independent, each with its own kernel's law. -/
theorem finProduct_isProduct {carrier image : Type} {source : Space carrier}
    {target : Space image} :
    (extent : Nat) → (family : Fin extent → Semantics.GradedKernel source target .prob) →
      (input : carrier) →
      Pi.IsProduct ((finProduct extent family).kernel input)
        fun position => (family position).kernel input
  | 0, family, input => by
      intro keys _ sets _
      cases keys with
      | nil =>
          change Measure.dirac _ _ (Pi.cylinder [] sets) = Pi.massProduct [] _
          rw [Pi.cylinder_nil, Pi.massProduct_nil, Measure.dirac_apply_univ]
      | cons key _ => exact key.elim0
  | extent + 1, family, input => by
      change Pi.IsProduct ((((family 0).pair
        (finProduct extent fun position => family position.succ)).kernel input).map _
        (cons_measurable target extent)) _
      rw [pair_apply]
      exact ((finProduct_isProduct extent (fun position => family position.succ) input).cons
        ((family 0).kernel input) ((family 0).probability rfl input) _ _).congr_laws
        fun position => by cases position using Fin.cases <;> rfl

/-- The lanes of a product over one extent are independent, each with its own
kernel's law. -/
theorem product_lanes_isProduct {carrier image : Type} {source : Space carrier}
    {target : Space image} (extent : Nat)
    (family : Shape.Index [extent] → Semantics.GradedKernel source target .prob)
    (input : carrier) :
    Pi.IsProduct (((product [extent] family).kernel input).map
        (fun table position => table (position, ()))
        (Space.pi_reindex (fun _ : Shape.Index [extent] => target) fun position => (position, ())))
      fun position => (family (position, ())).kernel input := by
  have lanes := (finProduct_isProduct extent
    (fun position => product [] fun index => family (position, index)) input).map
    (fun _ table => table ()) fun _ => Space.coordinate_measurable (fun _ : Unit => target) ()
  change Pi.IsProduct ((((finProduct extent _).kernel input).map _ _).map _ _) _
  rw [Measure.map_comp]
  refine lanes.congr_laws fun position => ?_
  change (((family (position, ())).kernel input).map _ _).map _ _ = _
  rw [Measure.map_comp]
  exact Measure.map_id _

end GradedKernel

/-! ### Environments with sites -/

/-- The sites hold the table's result type, which is first order. -/
theorem Sites.context {outer : Ctx} {result : Ty} (resultType : FirstOrder result)
    (environment : FirstOrderContext outer) : (count : Nat) →
    FirstOrderContext (Sites count result outer)
  | 0 => environment
  | count + 1 => FirstOrderContext.cons resultType (Sites.context resultType environment count)

/-- An environment with the given site values above an enclosing one. -/
def Sites.env {outer : Ctx} {result : Ty} :
    (count : Nat) → (Fin count → result.denote base) → Env base outer →
      Env base (Sites count result outer)
  | 0, _, environment => environment
  | count + 1, values, environment =>
      (values 0, Sites.env count (fun position => values position.succ) environment)

theorem Sites.env_measurable {outer : Ctx} {result : Ty} (resultType : FirstOrder result)
    (environment : FirstOrderContext outer) : (count : Nat) →
    MeasurableMap (Space.product (Space.pi fun _ : Fin count => resultType.space) environment.space)
      (Sites.context resultType environment count).space
      (fun pair => Sites.env count pair.1 pair.2)
  | 0 => Space.second_measurable _ _
  | count + 1 =>
      Space.pair_measurable
        (MeasurableMap.comp (Space.coordinate_measurable (fun _ : Fin (count + 1) =>
          resultType.space) 0) (Space.first_measurable _ _))
        (MeasurableMap.comp (Sites.env_measurable resultType environment count)
          (Space.pair_measurable
            (MeasurableMap.comp (Space.pi_reindex (fun _ : Fin (count + 1) => resultType.space)
              Fin.succ) (Space.first_measurable _ _))
            (Space.second_measurable _ _)))

theorem sitesSubst_pure {result : Ty} {outer target : Ctx} :
    (count : Nat) → (images : Fin count → Val target result) → (rest : Substitution outer target) →
      (∀ position, Pure (images position)) → (∀ {ty : Ty} (boundVar : Var outer ty), Pure (rest boundVar)) →
      ∀ {ty : Ty} (boundVar : Var (Sites count result outer) ty),
        Pure (sitesSubst count images rest boundVar)
  | 0, _, _, _, restPure, _, boundVar => restPure boundVar
  | _ + 1, _, _, imagesPure, _, _, .head => imagesPure 0
  | count + 1, images, rest, imagesPure, restPure, _, .tail boundVar =>
      sitesSubst_pure count (fun position => images position.succ) rest
        (fun position => imagesPure position.succ) restPure boundVar

theorem sitesSubst_eval {result : Ty} {outer target : Ctx} :
    (count : Nat) → (images : Fin count → Val target result) → (rest : Substitution outer target) →
      (imagesPure : ∀ position, Pure (images position)) →
      (restPure : ∀ {ty : Ty} (boundVar : Var outer ty), Pure (rest boundVar)) →
      (pure : ∀ {ty : Ty} (boundVar : Var (Sites count result outer) ty),
        Pure (sitesSubst count images rest boundVar)) →
      (environment : Env base target) →
      Substitution.eval base (sitesSubst count images rest) pure environment =
        Sites.env count (fun position => (images position).eval base (imagesPure position)
          environment) (rest.eval base restPure environment)
  | 0, _, _, _, _, _, _ => rfl
  | count + 1, images, rest, imagesPure, restPure, pure, environment =>
      Prod.ext rfl (sitesSubst_eval count (fun position => images position.succ) rest
        (fun position => imagesPure position.succ) restPure (fun boundVar => pure (.tail boundVar))
        environment)

theorem sitesSubst_valueMeasurable {result : Ty} {outer target : Ctx}
    (resultType : FirstOrder result) {sourceEnvironment : FirstOrderContext outer}
    {targetEnvironment : FirstOrderContext target} :
    (count : Nat) → (images : Fin count → Val target result) → (rest : Substitution outer target) →
      (imagesPure : ∀ position, Pure (images position)) →
      (∀ position, ValueMeasurable targetEnvironment resultType (images position)
        (imagesPure position)) →
      (restMeasurable : MeasurableSubstitution sourceEnvironment targetEnvironment rest) →
      ∀ {ty : Ty} (boundVar : Var (Sites count result outer) ty),
        ValueMeasurable targetEnvironment
          ((Sites.context resultType sourceEnvironment count).lookup boundVar)
          (sitesSubst count images rest boundVar)
          (sitesSubst_pure count images rest imagesPure restMeasurable.pure boundVar)
  | 0, _, _, _, _, restMeasurable, _, boundVar => restMeasurable.measurable boundVar
  | _ + 1, _, _, _, imagesMeasurable, _, _, .head => imagesMeasurable 0
  | count + 1, images, rest, imagesPure, imagesMeasurable, restMeasurable, _, .tail boundVar =>
      sitesSubst_valueMeasurable resultType count (fun position => images position.succ) rest
        (fun position => imagesPure position.succ)
        (fun position => imagesMeasurable position.succ) restMeasurable boundVar

theorem sitesSubst_measurable {result : Ty} {outer target : Ctx} (resultType : FirstOrder result)
    {sourceEnvironment : FirstOrderContext outer} {targetEnvironment : FirstOrderContext target}
    (count : Nat) (images : Fin count → Val target result) (rest : Substitution outer target)
    (imagesPure : ∀ position, Pure (images position))
    (imagesMeasurable : ∀ position, ValueMeasurable targetEnvironment resultType (images position)
      (imagesPure position))
    (restMeasurable : MeasurableSubstitution sourceEnvironment targetEnvironment rest) :
    MeasurableSubstitution (Sites.context resultType sourceEnvironment count) targetEnvironment
      (sitesSubst count images rest) where
  pure := sitesSubst_pure count images rest imagesPure restMeasurable.pure
  measurable := sitesSubst_valueMeasurable resultType count images rest imagesPure
    imagesMeasurable restMeasurable

/-- The enclosing variables beneath one new binder evaluate to the enclosing
environment. -/
theorem tail_eval {outer : Ctx} {bound : Ty}
    (pure : ∀ {ty : Ty} (boundVar : Var outer ty), Pure (Phrase.var (.tail boundVar) :
      Val (bound :: outer) ty))
    (value : bound.denote base) (environment : Env base outer) :
    Substitution.eval base (fun boundVar => .var (.tail boundVar)) pure (value, environment) =
      environment :=
  Env.ext base _ _ fun boundVar => by simp only [Substitution.eval, Var.get_tabulate]; rfl

/-! ### The keys and the first lanes -/

/-- A value weakened beneath one binder reads the environment below it. -/
theorem weaken_eval {context : Ctx} {bound ty : Ty} (value : Val context ty)
    (valuePure : Pure value) (pure : Pure (value.weaken bound)) (boundValue : bound.denote base)
    (environment : Env base context) :
    (value.weaken bound).eval base pure (boundValue, environment) =
      value.eval base valuePure environment := by
  unfold Phrase.weaken
  rw [Phrase.eval_rename]
  show value.eval base _ (Renaming.eval base (Renaming.weaken bound) (boundValue, environment)) = _
  rw [Renaming.eval_weaken]

variable {outer : Ctx} {key result : Ty} {grade : Grade} {ty : Ty}

theorem find?_finRange {extent : Nat} (holds : Fin extent → Bool) (target : Fin extent)
    (exactly : ∀ position, holds position = true ↔ position = target) :
    (List.finRange extent).find? holds = some target := by
  cases found : (List.finRange extent).find? holds with
  | none =>
      exact absurd ((exactly target).mpr rfl)
        (by simpa using List.find?_eq_none.mp found target (List.mem_finRange target))
  | some position => exact congrArg some ((exactly position).mp (List.find?_some found))

/-- The key tensor holds each site's key at the site's lane. -/
theorem ReadPlan.keyTensor_eval (plan : ReadPlan outer key result grade ty)
    (pure : Pure plan.keyTensor) (environment : Env base outer)
    (position : Fin (plan.count + 1)) :
    plan.keyTensor.eval base pure environment (position, ()) =
      (plan.keys position).eval base (plan.keysPure position) environment := by
  refine (firstMatch_eval (context := .index [plan.count + 1] :: outer)
    (((plan.keys (Fin.last plan.count)).admitted_rename
    (Renaming.weaken _)).trans (plan.keysPure (Fin.last plan.count))) ((position, ()), environment)
    ((List.finRange (plan.count + 1)).map (keyArm plan.keys plan.keysPure)) pure).trans ?_
  rw [List.find?_map]
  rw [find?_finRange _ position fun other => by
    change Shape.indexEqual [plan.count + 1] (position, ()) (other, ()) = true ↔ _
    rw [Shape.indexEqual_iff]
    exact ⟨fun same => (congrArg Prod.fst same).symm, fun same => by rw [same]⟩]
  simp only [Option.map_some, Option.getD_some, keyArm]
  exact weaken_eval _ (plan.keysPure position) _ _ _

/-- Whether the site at `other` has the key of the site at `position`. -/
noncomputable def ReadPlan.sameKey (plan : ReadPlan outer key result grade ty)
    (environment : Env base outer) (position other : Fin (plan.count + 1)) : Bool :=
  @decide ((plan.keys other).eval base (plan.keysPure other) environment =
    (plan.keys position).eval base (plan.keysPure position) environment)
    (Classical.propDecidable _)

theorem ReadPlan.sameKey_iff (plan : ReadPlan outer key result grade ty)
    (environment : Env base outer) (position other : Fin (plan.count + 1)) :
    plan.sameKey environment position other = true ↔
      (plan.keys other).eval base (plan.keysPure other) environment =
        (plan.keys position).eval base (plan.keysPure position) environment :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

/-- The lane a site reads: the first site whose key equals its own. -/
noncomputable def ReadPlan.firstLane (plan : ReadPlan outer key result grade ty)
    (environment : Env base outer) (position : Fin (plan.count + 1)) : Fin (plan.count + 1) :=
  ((List.finRange (plan.count + 1)).find? (plan.sameKey environment position)).getD position

theorem ReadPlan.firstLane_key (plan : ReadPlan outer key result grade ty)
    (environment : Env base outer) (position : Fin (plan.count + 1)) :
    (plan.keys (plan.firstLane environment position)).eval base
        (plan.keysPure (plan.firstLane environment position)) environment =
      (plan.keys position).eval base (plan.keysPure position) environment := by
  unfold ReadPlan.firstLane
  cases found : (List.finRange (plan.count + 1)).find? (plan.sameKey environment position) with
  | none => rfl
  | some other => exact (plan.sameKey_iff environment position other).mp (List.find?_some found)

theorem ReadPlan.firstLane_shared (plan : ReadPlan outer key result grade ty)
    (environment : Env base outer) (position other : Fin (plan.count + 1))
    (same : (plan.keys position).eval base (plan.keysPure position) environment =
      (plan.keys other).eval base (plan.keysPure other) environment) :
    plan.firstLane environment position = plan.firstLane environment other := by
  have predicate : plan.sameKey environment position = plan.sameKey environment other := by
    funext chosen
    apply Bool.eq_iff_iff.mpr
    rw [plan.sameKey_iff, plan.sameKey_iff, same]
  unfold ReadPlan.firstLane
  rw [predicate]
  cases found : (List.finRange (plan.count + 1)).find? (plan.sameKey environment other) with
  | none =>
      exact absurd ((plan.sameKey_iff environment other other).mpr rfl)
        (by simpa using List.find?_eq_none.mp found other (List.mem_finRange other))
  | some _ => rfl

/-- The indexed tensor preserves both the position and the original key. -/
theorem ReadPlan.indexedKeys_eval (plan : ReadPlan outer key result grade ty)
    (pure : Pure plan.indexedKeys) (input : Env base outer) (position : Fin (plan.count + 1)) :
    plan.indexedKeys.eval base pure input (position, ()) =
      ((position, ()), (plan.keys position).eval base (plan.keysPure position) input) := by
  have weakenedPure : Pure (plan.keyTensor.weaken (.index [plan.count + 1])) := by
    simpa only [ReadPlan.indexedKeys, Ch.Pure, Phrase.admitted, Ty.total,
      Bool.true_and, Bool.and_true] using pure
  have tensorPure : Pure plan.keyTensor :=
    (plan.keyTensor.admitted_rename (Renaming.weaken (.index [plan.count + 1]))).symm.trans weakenedPure
  change ((position, ()), (plan.keyTensor.weaken (.index [plan.count + 1])).eval base
    weakenedPure ((position, ()), input) (position, ())) = _
  rw [weaken_eval plan.keyTensor tensorPure]
  congr 1
  exact plan.keyTensor_eval _ input position

/-- The bounded search is pure even when a lane has no predecessor. -/
theorem ReadPlan.firstAt_pure (plan : ReadPlan outer key result grade ty)
    (keyType : Key key) (comparable : Comparable keyType = true) :
    Pure (plan.firstAt keyType comparable) := by
  have payloadPure : Pure (Val.var (Var.head : Var
      (.product (.index [plan.count + 1]) key :: outer) (.product (.index [plan.count + 1]) key))) :=
    keyType.countable.total
  exact firstIndex_pure _ _ _
    (fun other => keyEq_pure keyType comparable
      (((plan.keys other).admitted_rename (Renaming.weaken _)).trans (plan.keysPure other))
      (second_pure rfl keyType.countable.total payloadPure))
    (first_pure rfl keyType.countable.total payloadPure)

/-- At an indexed lane the syntax search returns precisely its first lane. -/
theorem ReadPlan.firstAt_eval (plan : ReadPlan outer key result grade ty)
    (keyType : Key key) (comparable : Comparable keyType = true)
    (input : Env base outer) (position : Fin (plan.count + 1)) :
    (plan.firstAt keyType comparable).eval base (plan.firstAt_pure keyType comparable)
      (((position, ()), (plan.keys position).eval base (plan.keysPure position) input), input) =
      (plan.firstLane input position, ()) := by
  let payload := ((position, ()), (plan.keys position).eval base (plan.keysPure position) input)
  have payloadPure : Pure (Val.var (Var.head : Var
      (.product (.index [plan.count + 1]) key :: outer) (.product (.index [plan.count + 1]) key))) :=
    keyType.countable.total
  let comparison : Fin (plan.count + 1) →
      Val (.product (.index [plan.count + 1]) key :: outer) .bool := fun other => keyEq keyType comparable ((plan.keys other).weaken _)
    (.projectSecond (Val.var .head))
  have comparisonPure : ∀ other, Pure (comparison other) := fun other =>
    keyEq_pure keyType comparable
      (((plan.keys other).admitted_rename (Renaming.weaken _)).trans (plan.keysPure other))
      (second_pure rfl keyType.countable.total payloadPure)
  have predicate : (fun other => (comparison other).eval base (comparisonPure other)
      (payload, input)) = plan.sameKey input position := by
    funext other
    apply Bool.eq_iff_iff.mpr
    rw [plan.sameKey_iff]
    refine (keyEq_eval keyType comparable ((plan.keys other).weaken
      (.product (.index [plan.count + 1]) key)) (.projectSecond (Val.var .head))
      (((plan.keys other).admitted_rename (Renaming.weaken _)).trans (plan.keysPure other))
      (second_pure rfl keyType.countable.total payloadPure) (comparisonPure other)
      (payload, input)).trans ?_
    rw [weaken_eval _ (plan.keysPure other)]
    rfl
  change (firstIndex (List.finRange (plan.count + 1)) comparison
    (.projectFirst (Val.var .head))).eval base _ (payload, input) = _
  rw [firstIndex_eval _ _ _ comparisonPure
    (first_pure rfl keyType.countable.total payloadPure), predicate]
  unfold ReadPlan.firstLane
  cases (List.finRange (plan.count + 1)).find? (plan.sameKey input position) <;> rfl

/-- Replace the body key by the second component of the indexed payload. -/
theorem indexedKeySubst_measurable (extent : Nat) (keyType : Key key)
    (environment : FirstOrderContext outer) :
    MeasurableSubstitution (FirstOrderContext.cons keyType.countable.firstOrder environment)
      (FirstOrderContext.cons (.product (.index [extent]) keyType.countable.firstOrder) environment)
      (indexedKeySubst extent) where
  pure boundVar := by
    cases boundVar with
    | head => exact second_pure rfl keyType.countable.total keyType.countable.total
    | tail boundVar => exact (environment.lookup boundVar).total
  measurable boundVar := by
    cases boundVar with
    | head =>
        exact ValueMeasurable.snd (leftType := .index [extent])
          (rightType := keyType.countable.firstOrder) (ValueMeasurable.var _ .head)
    | tail boundVar => exact ValueMeasurable.var _ (.tail boundVar)

/-- The guard's true branch runs the original body at the lane's key. -/
@[trust_claim] theorem ReadPlan.firstBody_first (plan : ReadPlan outer key result grade ty)
    (keyType : Key key) (comparable : Comparable keyType = true) (canonical : Canonical result)
    (body : Code (key :: outer) .prob result) {environment : FirstOrderContext outer}
    {valueType : FirstOrder result}
    (bodyInterpretation : Interpretation (FirstOrderContext.cons keyType.countable.firstOrder environment)
      valueType body)
    (guard : Interpretation
      (FirstOrderContext.cons (.product (.index [plan.count + 1]) keyType.countable.firstOrder) environment)
      valueType (plan.firstBody keyType comparable canonical body))
    (input : Env base outer) (position : Fin (plan.count + 1))
    (first : plan.firstLane input position = position) :
    guard.meaning.kernel
        (((position, ()), (plan.keys position).eval base (plan.keysPure position) input), input) =
      bodyInterpretation.meaning.kernel
        ((plan.keys position).eval base (plan.keysPure position) input, input) := by
  obtain ⟨leftType, rightType, pure, measurable, firstMeaning, secondMeaning,
    firstStep, _, equal⟩ := guard.derivation
  let indexedEnvironment := FirstOrderContext.cons
    (.product (.index [plan.count + 1]) keyType.countable.firstOrder) environment
  let original := bodyInterpretation.subst indexedEnvironment (indexedKeySubst (plan.count + 1))
    (indexedKeySubst_measurable _ keyType environment)
  let shifted := original.rename (FirstOrderContext.cons .unit indexedEnvironment) (Renaming.weaken .unit)
  have same := Interpretation.unique
    (⟨firstMeaning, firstStep⟩ : Interpretation _ valueType _ ) shifted
  rw [equal, Meaning.sumCases_apply]
  have selected := plan.firstAt_eval keyType comparable input position
  rw [first] at selected
  have condition : Shape.indexEqual [plan.count + 1]
      ((plan.firstAt keyType comparable).eval base (plan.firstAt_pure keyType comparable)
        (((position, ()), (plan.keys position).eval base (plan.keysPure position) input), input))
      (position, ()) = true := Shape.indexEqual_iff.mpr selected
  simp only [Phrase.eval, Var.get, condition, Sum.elim]
  rw [same, Interpretation.rename_apply, Renaming.eval_weaken, Interpretation.subst_apply]
  congr 1
  exact Env.ext base _ _ fun boundVar => by
    simp only [Substitution.eval, Var.get_tabulate]
    cases boundVar <;> rfl

/-- A site reads its first lane. -/
theorem ReadPlan.pick_eval (plan : ReadPlan outer key result grade ty) (keyType : Key key)
    (comparable : Comparable keyType = true) (resultTotal : result.total = true)
    (position : Fin (plan.count + 1))
    (pure : Pure (plan.pick keyType comparable resultTotal position))
    (lanes : Shape.Index [plan.count + 1] → result.denote base) (environment : Env base outer) :
    (plan.pick keyType comparable resultTotal position).eval base pure (lanes, environment) =
      lanes (plan.firstLane environment position, ()) := by
  have predicate : ((fun arm : Arm (Lanes plan.count result outer) result =>
        arm.condition.eval base arm.conditionPure (lanes, environment)) ∘
          pickArm plan keyType comparable resultTotal position) =
      plan.sameKey environment position := by
    funext other
    apply Bool.eq_iff_iff.mpr
    rw [plan.sameKey_iff]
    simp only [Function.comp, pickArm]
    refine (keyEq_eval keyType comparable
      ((plan.keys other).weaken (.tensor [plan.count + 1] result))
      ((plan.keys position).weaken (.tensor [plan.count + 1] result))
      (((plan.keys other).admitted_rename (Renaming.weaken _)).trans (plan.keysPure other))
      (((plan.keys position).admitted_rename (Renaming.weaken _)).trans
        (plan.keysPure position)) _ (lanes, environment)).trans ?_
    rw [weaken_eval _ (plan.keysPure other), weaken_eval _ (plan.keysPure position)]
  refine (firstMatch_eval (laneRead_pure resultTotal position) (lanes, environment)
    ((List.finRange (plan.count + 1)).map (pickArm plan keyType comparable resultTotal position))
    pure).trans ?_
  rw [List.find?_map, predicate]
  unfold ReadPlan.firstLane
  cases (List.finRange (plan.count + 1)).find? (plan.sameKey environment position) <;> rfl

/-! ### Soundness -/

/-- Every enclosing variable read beneath one new binder. -/
theorem tail_measurable {outer : Ctx} {bound : Ty} (environment : FirstOrderContext outer)
    (boundType : FirstOrder bound) :
    MeasurableSubstitution environment (FirstOrderContext.cons boundType environment)
      (fun boundVar => (.var (.tail boundVar) : Val (bound :: outer) _)) where
  pure := fun boundVar => (environment.lookup boundVar).total
  measurable := fun boundVar =>
    ValueMeasurable.var (FirstOrderContext.cons boundType environment) (.tail boundVar)

/-- The rewritten program has the source's kernel. `abstracted` is the
interpretation of the continuation with its reads replaced by site variables;
`Interpretation.ofBuildable` supplies it for a closed program. -/
@[trust_claim] theorem ReadPlan.draws_sound (plan : ReadPlan outer key result grade ty)
    {continuation : Code (.arrow key result :: outer) grade ty}
    (planned : readPlan? continuation = some plan) (keyType : Key key)
    (comparable : Comparable keyType = true) (body : Code (key :: outer) .prob result)
    {environment : FirstOrderContext outer} {resultType : FirstOrder ty}
    (valueType : FirstOrder result)
    (abstracted : Interpretation (Sites.context valueType environment (plan.count + 1))
      resultType plan.abstracted)
    (source : Interpretation environment resultType (.bind (.mem keyType body) continuation))
    (bodyInterpretation : Interpretation (FirstOrderContext.cons keyType.countable.firstOrder environment)
      valueType body)
    (keyMeasurable : ∀ position, ValueMeasurable environment keyType.countable.firstOrder
      (plan.keys position) (plan.keysPure position))
    {draw : Code outer .prob (.tensor [plan.count + 1] result)}
    (laneDraws : Interpretation environment (.tensor [plan.count + 1] valueType) draw)
    (laneLaws : Env base outer → Fin (plan.count + 1) → Measure valueType.space)
    (independent : ∀ input, Pi.IsProduct ((laneDraws.meaning.kernel input).map
      (fun table position => table (position, ()))
      (Space.pi_reindex (fun _ : Shape.Index [plan.count + 1] => valueType.space)
        fun position => (position, ()))) (laneLaws input))
    (agreeAt : ∀ input position, plan.firstLane input position = position →
      laneLaws input position = bodyInterpretation.meaning.kernel
        ((plan.keys position).eval base (plan.keysPure position) input, input))
    (target : Interpretation environment resultType
      (.bind draw (plan.abstracted.subst (plan.pickSubst keyType comparable valueType.total)))) :
    ⟦target⟧ = ⟦source⟧ := by
  let bodyMeaning := bodyInterpretation.meaning
  let tableType : FirstOrder (.arrow key result) := .memo keyType valueType
  let table : Interpretation environment tableType (.mem keyType body) :=
    bodyInterpretation.mem keyType (environment := environment)
  have readPure : ∀ position, Pure (Phrase.app (.var .head) ((plan.keys position).weaken _) :
      Val (.arrow key result :: outer) result) := fun position =>
    Bool.and_eq_true_iff.mpr ⟨tableType.total,
      ((plan.keys position).admitted_rename (Renaming.weaken _)).trans (plan.keysPure position)⟩
  have readMeasurable : MeasurableSubstitution
      (Sites.context valueType environment (plan.count + 1))
      (FirstOrderContext.cons tableType environment) plan.readSubst :=
    sitesSubst_measurable valueType (plan.count + 1) _ _ readPure
      (fun position => ValueMeasurable.memo_app keyType
        (ValueMeasurable.var (FirstOrderContext.cons tableType environment) .head)
        (ValueMeasurable.rename (keyMeasurable position) _ (Renaming.weaken _)))
      (tail_measurable environment tableType)
  let lanesType : FirstOrder (.tensor [plan.count + 1] result) := .tensor _ valueType
  have pickMeasurable : MeasurableSubstitution
      (Sites.context valueType environment (plan.count + 1))
      (FirstOrderContext.cons lanesType environment) (plan.pickSubst keyType comparable valueType.total) :=
    sitesSubst_measurable valueType (plan.count + 1) _ _
      (fun position => firstMatch_pure (laneRead_pure valueType.total position) _)
      (fun position => firstMatch_measurable
        (ValueMeasurable.tensorIndex
          (ValueMeasurable.var (FirstOrderContext.cons lanesType environment) .head)
          (ValueMeasurable.literal _ _ _)) _ fun arm member => by
          obtain ⟨other, _, rfl⟩ := List.mem_map.mp member
          exact ⟨keyEq_measurable keyType comparable
              (ValueMeasurable.rename (keyMeasurable other) _ (Renaming.weaken _))
              (ValueMeasurable.rename (keyMeasurable position) _ (Renaming.weaken _)),
            ValueMeasurable.tensorIndex
              (ValueMeasurable.var (FirstOrderContext.cons lanesType environment) .head)
              (ValueMeasurable.literal _ _ _)⟩)
      (tail_measurable environment lanesType)
  have readsBack := readPlan_subst planned
  subst readsBack
  show target.meaning.kernel = source.meaning.kernel
  rw [Interpretation.unique target (laneDraws.bind (abstracted.subst _ _ pickMeasurable)),
    Interpretation.unique source (table.bind
      (abstracted.subst _ _ readMeasurable))]
  apply Kernel.ext
  intro input
  let place : (Fin (plan.count + 1) → result.denote base) →
      Env base (Sites (plan.count + 1) result outer) := fun values =>
    Sites.env (plan.count + 1) values input
  have placeMeasurable : MeasurableMap (Space.pi fun _ : Fin (plan.count + 1) => valueType.space)
      (Sites.context valueType environment (plan.count + 1)).space place :=
    MeasurableMap.comp (Sites.env_measurable valueType environment (plan.count + 1))
      (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ input))
  let continuation := abstracted.meaning.kernel.precomp place placeMeasurable
  let keyAt : Fin (plan.count + 1) → key.denote base := fun position =>
    (plan.keys position).eval base (plan.keysPure position) input
  have tableSide : ⟦table.bind
      (abstracted.subst _ _ readMeasurable)⟧ input =
      ((table.meaning.kernel input).map
        (fun table position => table (keyAt position))
        (Space.pi_reindex (fun _ : key.denote base => valueType.space) keyAt)).bind
        continuation := by
    rw [Measure.bind_map]
    change (Meaning.bind _ _).kernel input = _
    rw [Meaning.bind_apply]
    congr 1
    apply Kernel.ext
    intro table
    rw [Kernel.precomp_apply, Kernel.precomp_apply, Kernel.precomp_apply,
      Interpretation.subst_apply]
    congr 1
    refine (sitesSubst_eval (plan.count + 1) _ _ readPure
      (tail_measurable environment tableType).pure readMeasurable.pure (table, input)).trans ?_
    congr 1
    · funext position
      simp only [Phrase.eval, Var.get]
      rw [weaken_eval _ (plan.keysPure position)]
    · exact tail_eval _ table input
  have laneSide : ⟦laneDraws.bind (abstracted.subst _ _ pickMeasurable)⟧ input =
      ((laneDraws.meaning.kernel input).map
        (fun table position => table (plan.firstLane input position, ()))
        (Space.pi_reindex (fun _ : Shape.Index [plan.count + 1] => valueType.space)
          fun position => (plan.firstLane input position, ()))).bind continuation := by
    rw [Measure.bind_map]
    change (Meaning.bind _ _).kernel input = _
    rw [Meaning.bind_apply]
    congr 1
    apply Kernel.ext
    intro table
    rw [Kernel.precomp_apply, Kernel.precomp_apply, Kernel.precomp_apply,
      Interpretation.subst_apply]
    congr 1
    refine (sitesSubst_eval (plan.count + 1) _ _
      (fun position => firstMatch_pure (laneRead_pure valueType.total position) _)
      (tail_measurable environment lanesType).pure pickMeasurable.pure (table, input)).trans ?_
    congr 1
    · funext position
      exact plan.pick_eval keyType comparable valueType.total position _ table input
    · exact tail_eval _ table input
  rw [tableSide, laneSide]
  congr 1
  symm
  refine (Pi.IsProduct.reads_mixed (Meaning.mem_isProduct keyType bodyMeaning input) keyAt
    (plan.firstLane input) (plan.firstLane_key input)
    (fun position other same => plan.firstLane_shared input position other same) (independent input) (agreeAt input)).trans ?_
  rw [Measure.map_comp]

@[trust_claim] theorem ReadPlan.program_sound (plan : ReadPlan outer key result grade ty)
    {continuation : Code (.arrow key result :: outer) grade ty}
    (planned : readPlan? continuation = some plan) (keyType : Key key)
    (comparable : Comparable keyType = true) (body : Code (key :: outer) .prob result)
    {environment : FirstOrderContext outer} {resultType : FirstOrder ty}
    (valueType : FirstOrder result)
    (abstracted : Interpretation (Sites.context valueType environment (plan.count + 1))
      resultType plan.abstracted)
    (source : Interpretation environment resultType (.bind (.mem keyType body) continuation))
    (target : Interpretation environment resultType (plan.program keyType comparable valueType.total body)) :
    ⟦target⟧ = ⟦source⟧ := by
  obtain ⟨_, _, _, tableStep, _, _⟩ := source.derivation
  obtain ⟨bodyMeaning, bodyStep, _⟩ := tableStep
  obtain ⟨_, _, _, lanesStep, _, _⟩ := target.derivation
  obtain ⟨_, keysPure, keysMeasurable, _, _, _⟩ := lanesStep
  let bodyInterpretation : Interpretation (FirstOrderContext.cons keyType.countable.firstOrder
      environment) valueType body := ⟨bodyMeaning, bodyStep⟩
  have keyMeasurable : ∀ position, ValueMeasurable environment keyType.countable.firstOrder
      (plan.keys position) (plan.keysPure position) := fun position => by
    have equal : (plan.keys position).eval base (plan.keysPure position) =
        fun input => plan.keyTensor.eval base keysPure input (position, ()) :=
      funext fun input => (plan.keyTensor_eval keysPure input position).symm
    rw [ValueMeasurable, equal]
    exact MeasurableMap.comp (Space.coordinate_measurable _ (position, ())) keysMeasurable
  let laneDraws : Interpretation environment (.tensor [plan.count + 1] valueType)
      (.vmap plan.keyTensor body) :=
    ⟨Meaning.vmap keyType.countable.firstOrder plan.keyTensor keysMeasurable bodyMeaning,
      Derivation.vmap _ keysMeasurable bodyStep⟩
  refine plan.draws_sound planned keyType comparable body valueType abstracted source
    bodyInterpretation keyMeasurable laneDraws
    (fun input position => bodyMeaning.kernel
      ((plan.keys position).eval base (plan.keysPure position) input, input)) ?_ (fun _ _ _ => rfl) target
  intro input
  exact (GradedKernel.product_lanes_isProduct (plan.count + 1)
    (Lanewise.lanes keyType.countable.firstOrder plan.keyTensor keysMeasurable bodyMeaning) input).congr_laws
    fun position => by
      rw [Lanewise.lanes_apply, plan.keyTensor_eval keysPure input position]

/-- Only representative lanes need the original body's law; other lanes
may return any deterministic closed value. -/
@[trust_claim] theorem ReadPlan.firstProgram_sound (plan : ReadPlan outer key result grade ty)
    {continuation : Code (.arrow key result :: outer) grade ty}
    (planned : readPlan? continuation = some plan) (keyType : Key key)
    (comparable : Comparable keyType = true) (canonical : Canonical result)
    (body : Code (key :: outer) .prob result)
    {environment : FirstOrderContext outer} {resultType : FirstOrder ty}
    (valueType : FirstOrder result)
    (abstracted : Interpretation (Sites.context valueType environment (plan.count + 1))
      resultType plan.abstracted)
    (source : Interpretation environment resultType (.bind (.mem keyType body) continuation))
    (target : Interpretation environment resultType
      (plan.firstProgram keyType comparable valueType.total canonical body)) :
    ⟦target⟧ = ⟦source⟧ := by
  obtain ⟨_, _, _, tableStep, _, _⟩ := source.derivation
  obtain ⟨bodyMeaning, bodyStep, _⟩ := tableStep
  obtain ⟨_, _, _, lanesStep, _, _⟩ := target.derivation
  obtain ⟨argumentType, keysPure, keysMeasurable, guardMeaning, guardStep, _⟩ := lanesStep
  let bodyInterpretation : Interpretation (FirstOrderContext.cons keyType.countable.firstOrder
      environment) valueType body := ⟨bodyMeaning, bodyStep⟩
  let guard : Interpretation (FirstOrderContext.cons argumentType environment) valueType
      (plan.firstBody keyType comparable canonical body) := ⟨guardMeaning, guardStep⟩
  have keyMeasurable : ∀ position, ValueMeasurable environment keyType.countable.firstOrder
      (plan.keys position) (plan.keysPure position) := fun position => by
    have equal : (plan.keys position).eval base (plan.keysPure position) =
        fun input => (plan.indexedKeys.eval base keysPure input (position, ())).2 :=
      funext fun input => (congrArg Prod.snd (plan.indexedKeys_eval keysPure input position)).symm
    rw [ValueMeasurable, equal]
    exact MeasurableMap.comp (Space.second_measurable _ _)
      (MeasurableMap.comp (Space.coordinate_measurable _ (position, ())) keysMeasurable)
  let laneDraws : Interpretation environment (.tensor [plan.count + 1] valueType)
      (.vmap plan.indexedKeys (plan.firstBody keyType comparable canonical body)) :=
    ⟨Meaning.vmap argumentType plan.indexedKeys keysMeasurable guardMeaning,
      Derivation.vmap _ keysMeasurable guardStep⟩
  refine plan.draws_sound planned keyType comparable body valueType abstracted source
    bodyInterpretation keyMeasurable laneDraws
    (fun input position => (Lanewise.lanes argumentType plan.indexedKeys keysMeasurable
      guardMeaning (position, ())).kernel input) ?_ ?_ target
  · intro input
    exact GradedKernel.product_lanes_isProduct (plan.count + 1)
      (Lanewise.lanes argumentType plan.indexedKeys keysMeasurable guardMeaning) input
  · intro input position first
    rw [Lanewise.lanes_apply, plan.indexedKeys_eval keysPure input position]
    exact plan.firstBody_first keyType comparable canonical body (environment := environment)
      bodyInterpretation guard input position first

/-! ### Interpreting the rewrite without rebuilding the body -/

/-- The original keys already carry purity certificates. -/
theorem ReadPlan.keyTensor_pure (plan : ReadPlan outer key result grade ty) : Pure plan.keyTensor :=
  firstMatch_pure
    (((plan.keys (Fin.last plan.count)).admitted_rename (Renaming.weaken _)).trans
      (plan.keysPure (Fin.last plan.count))) _

theorem ReadPlan.indexedKeys_pure (plan : ReadPlan outer key result grade ty) : Pure plan.indexedKeys := by
  simpa only [ReadPlan.indexedKeys, Ch.Pure, Phrase.admitted, Ty.total, Bool.true_and, Bool.and_true, Phrase.weaken]
    using (plan.keyTensor.admitted_rename (Renaming.weaken (.index [plan.count + 1]))).trans
      plan.keyTensor_pure

/-- Reuse a body's interpretation under the executable first-occurrence case. -/
@[trust_claim] noncomputable def ReadPlan.interpretFirstBody (plan : ReadPlan outer key result grade ty)
    (keyType : Key key) (comparable : Comparable keyType = true) (canonical : Canonical result)
    {environment : FirstOrderContext outer} {valueType : FirstOrder result}
    {body : Code (key :: outer) .prob result}
    (reading : Interpretation (FirstOrderContext.cons keyType.countable.firstOrder environment) valueType body) :
    Interpretation (FirstOrderContext.cons
      (.product (.index [plan.count + 1]) keyType.countable.firstOrder) environment)
      valueType (plan.firstBody keyType comparable canonical body) := by
  let indexedEnvironment := FirstOrderContext.cons
    (.product (.index [plan.count + 1]) keyType.countable.firstOrder) environment
  let original := reading.subst indexedEnvironment (indexedKeySubst (plan.count + 1))
    (indexedKeySubst_measurable _ keyType environment)
  let condition : Val (.product (.index [plan.count + 1]) key :: outer) .bool :=
    .indexEq (plan.firstAt keyType comparable) (.projectFirst (.var .head))
  have conditionPure : Pure condition := Bool.and_eq_true_iff.mpr
    ⟨plan.firstAt_pure keyType comparable, first_pure rfl keyType.countable.total keyType.countable.total⟩
  let choice := Val.ite condition (Val.inl (right := .unit) Val.unit) (Val.inr Val.unit)
  have choicePure : Pure choice := Bool.and_eq_true_iff.mpr
    ⟨conditionPure, Bool.and_eq_true_iff.mpr ⟨rfl, rfl⟩⟩
  let default : Interpretation indexedEnvironment valueType (.ret (canonical.inContext _)) :=
    Interpretation.ret _ (canonical.inContext_measurable indexedEnvironment valueType)
  exact Interpretation.sumCases .unit .unit choice
    (ValueMeasurable.of_pure indexedEnvironment (.sum .unit .unit) choice choicePure)
    (original.rename (FirstOrderContext.cons .unit indexedEnvironment) (Renaming.weaken .unit))
    (default.rename (FirstOrderContext.cons .unit indexedEnvironment) (Renaming.weaken .unit))

/-- Interpret the same abstracted continuation beneath either sampler. -/
@[trust_claim] noncomputable def ReadPlan.interpretDraws (plan : ReadPlan outer key result grade ty)
    (keyType : Key key) (comparable : Comparable keyType = true)
    {environment : FirstOrderContext outer} {resultType : FirstOrder ty} {valueType : FirstOrder result}
    (abstracted : Interpretation (Sites.context valueType environment (plan.count + 1)) resultType plan.abstracted)
    {draw : Code outer .prob (.tensor [plan.count + 1] result)}
    (reading : Interpretation environment (.tensor [plan.count + 1] valueType) draw) :
    Interpretation environment resultType
      (.bind draw (plan.abstracted.subst (plan.pickSubst keyType comparable valueType.total))) := by
  let lanesEnvironment := FirstOrderContext.cons (.tensor [plan.count + 1] valueType) environment
  have picks : MeasurableSubstitution (Sites.context valueType environment (plan.count + 1))
      lanesEnvironment (plan.pickSubst keyType comparable valueType.total) :=
    sitesSubst_measurable valueType (plan.count + 1) _ _
      (fun position => firstMatch_pure (laneRead_pure valueType.total position) _)
      (fun position => ValueMeasurable.of_pure lanesEnvironment valueType _
        (firstMatch_pure (laneRead_pure valueType.total position) _))
      (tail_measurable environment (.tensor [plan.count + 1] valueType))
  exact reading.bind (abstracted.subst lanesEnvironment _ picks)

/-- The original draw-at-every-site builder reuses its supplied body law. -/
@[trust_claim] noncomputable def ReadPlan.interpretProgram (plan : ReadPlan outer key result grade ty)
    (keyType : Key key) (comparable : Comparable keyType = true)
    {environment : FirstOrderContext outer} {resultType : FirstOrder ty} {valueType : FirstOrder result}
    {body : Code (key :: outer) .prob result}
    (abstracted : Interpretation (Sites.context valueType environment (plan.count + 1)) resultType plan.abstracted)
    (reading : Interpretation (FirstOrderContext.cons keyType.countable.firstOrder environment) valueType body) :
    Interpretation environment resultType (plan.program keyType comparable valueType.total body) := by
  have measurable : ValueMeasurable environment (.tensor [plan.count + 1] keyType.countable.firstOrder)
      plan.keyTensor plan.keyTensor_pure :=
    ValueMeasurable.of_pure environment _ _ _
  exact plan.interpretDraws keyType comparable (environment := environment)
    (valueType := valueType) abstracted
    ⟨Meaning.vmap keyType.countable.firstOrder plan.keyTensor measurable reading.meaning,
      Derivation.vmap _ measurable reading.derivation⟩

/-- The first-occurrence builder also reuses the body, including guarded loops. -/
@[trust_claim] noncomputable def ReadPlan.interpretFirstProgram (plan : ReadPlan outer key result grade ty)
    (keyType : Key key) (comparable : Comparable keyType = true) (canonical : Canonical result)
    {environment : FirstOrderContext outer} {resultType : FirstOrder ty} {valueType : FirstOrder result}
    {body : Code (key :: outer) .prob result}
    (abstracted : Interpretation (Sites.context valueType environment (plan.count + 1)) resultType plan.abstracted)
    (reading : Interpretation (FirstOrderContext.cons keyType.countable.firstOrder environment) valueType body) :
    Interpretation environment resultType (plan.firstProgram keyType comparable valueType.total canonical body) := by
  let argumentType := FirstOrder.product (.index [plan.count + 1]) keyType.countable.firstOrder
  have measurable : ValueMeasurable environment (.tensor [plan.count + 1] argumentType)
      plan.indexedKeys plan.indexedKeys_pure :=
    ValueMeasurable.of_pure environment _ _ _
  let guard := plan.interpretFirstBody keyType comparable canonical (environment := environment)
    (valueType := valueType) reading
  exact plan.interpretDraws keyType comparable (environment := environment)
    (valueType := valueType) abstracted
    ⟨Meaning.vmap argumentType plan.indexedKeys measurable guard.meaning,
      Derivation.vmap _ measurable guard.derivation⟩

/-- A successful rewrite is interpreted from its original body and its
buildable abstracted continuation. No loop-free premise is imposed on the body. -/
@[trust_claim] theorem memReads_interpret
    {keyType : Key key} {body : Code (key :: outer) .prob result}
    {continuation : Code (.arrow key result :: outer) grade ty}
    {rewritten : Code outer (Grade.join .prob grade) ty}
    (rewrote : memReads? (.bind (.mem keyType body) continuation) = some rewritten)
    (built : (readPlan? continuation).all (fun plan => buildable plan.abstracted) = true)
    {environment : FirstOrderContext outer} {resultType : FirstOrder ty}
    (valueType : FirstOrder result)
    (source : Interpretation environment resultType (.bind (.mem keyType body) continuation)) :
    Nonempty (Interpretation environment resultType rewritten) := by
  obtain ⟨_, _, _, tableStep, _, _⟩ := source.derivation
  obtain ⟨bodyMeaning, bodyStep, _⟩ := tableStep
  let reading : Interpretation (FirstOrderContext.cons keyType.countable.firstOrder environment)
      valueType body := ⟨bodyMeaning, bodyStep⟩
  replace rewrote : (if comparable : Comparable keyType = true then
      if resultTotal : result.total = true then
        (readPlan? continuation).map fun plan =>
          match Canonical.synthesize? result with
          | some canonical => plan.firstProgram keyType comparable resultTotal canonical body
          | none => plan.program keyType comparable resultTotal body
      else none
    else none) = some rewritten := rewrote
  split at rewrote
  · rename_i comparable
    split at rewrote
    · cases planned : readPlan? continuation with
      | none => rw [planned] at rewrote; cases rewrote
      | some plan =>
          rw [planned] at rewrote built
          let abstracted := Interpretation.ofBuildable
            (Sites.context valueType environment (plan.count + 1)) resultType plan.abstracted built
          cases synthesized : Canonical.synthesize? result with
          | none =>
              rw [synthesized] at rewrote
              obtain rfl := Option.some.inj rewrote
              exact ⟨plan.interpretProgram keyType comparable (environment := environment)
                (valueType := valueType) abstracted reading⟩
          | some canonical =>
              rw [synthesized] at rewrote
              obtain rfl := Option.some.inj rewrote
              exact ⟨plan.interpretFirstProgram keyType comparable canonical (environment := environment)
                (valueType := valueType) abstracted reading⟩
    · cases rewrote
  · cases rewrote

/-- A program `memReads?` rewrites has the source's kernel, at any
interpretations of the two. The abstracted continuation must be buildable;
on a closed program the rewrite and that check both close by `rfl`. -/
@[trust_claim] theorem memReads_sound {keyType : Key key} {body : Code (key :: outer) .prob result}
    {continuation : Code (.arrow key result :: outer) grade ty}
    {rewritten : Code outer (Grade.join .prob grade) ty}
    (rewrote : memReads? (.bind (.mem keyType body) continuation) = some rewritten)
    (built : (readPlan? continuation).all (fun plan => buildable plan.abstracted) = true)
    {environment : FirstOrderContext outer} {resultType : FirstOrder ty}
    (valueType : FirstOrder result)
    (source : Interpretation environment resultType (.bind (.mem keyType body) continuation))
    (target : Interpretation environment resultType rewritten) :
    ⟦target⟧ = ⟦source⟧ := by
  -- `memReads?` reduces on a memo allocation by unfolding alone; its match has
  -- no equation lemmas to rewrite with.
  replace rewrote : (if comparable : Comparable keyType = true then
      if resultTotal : result.total = true then
        (readPlan? continuation).map fun plan =>
          match Canonical.synthesize? result with
          | some canonical => plan.firstProgram keyType comparable resultTotal canonical body
          | none => plan.program keyType comparable resultTotal body
      else none
    else none) = some rewritten := rewrote
  split at rewrote
  · rename_i comparable
    split at rewrote
    · cases planned : readPlan? continuation with
      | none =>
          rw [planned] at rewrote
          cases rewrote
      | some plan =>
          rw [planned] at rewrote
          rw [planned] at built
          cases synthesized : Canonical.synthesize? result with
          | none =>
              rw [synthesized] at rewrote
              obtain rfl := Option.some.inj rewrote
              exact plan.program_sound planned keyType comparable body valueType
                (Interpretation.ofBuildable _ resultType plan.abstracted built) source target
          | some canonical =>
              rw [synthesized] at rewrote
              obtain rfl := Option.some.inj rewrote
              exact plan.firstProgram_sound planned keyType comparable canonical body valueType
                (Interpretation.ofBuildable _ resultType plan.abstracted built) source target
    · cases rewrote
  · cases rewrote

end RePPL.Ag.Memo
