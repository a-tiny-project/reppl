module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Memo.Plan
public import RePPL.Ch.Meaning.Measurable.Substitution
public import RePPL.Ch.Meaning.Space.Renaming
public import RePPL.Ch.Meaning.FirstOrder.Reads
public import RePPL.Ch.Meaning.Memo.Read
public import RePPL.Ch.Meaning.Measurable.CanonicalLaws
public import RePPL.Ch.Carrier.Kernel.Rows
public import Probability.Measure.Kernel.Pi.Reads
meta import Trust.Claim

@[expose] public section

/-! # Reading a memo table at its read sites

`memReads?` rewrites `t ← mem κ body; K` when `K` uses `t` only by reading it
at keys of the enclosing context. The rewrite draws the body only at each
key's first site and returns a synthesized closed value at duplicate lanes.
Each read takes its key's first lane. If synthesis refuses, the old sampler
still draws at every site. `memReads_sound` proves the rewrite has the source's
kernel.

The proof cuts at the reads. The continuation is the abstracted continuation
read at the table's values at the keys (`ReadPlan.reconstruct`), and the rewrite is
the same abstracted continuation read at the lanes of the first sites. So both
programs are the abstracted continuation integrated against a law on the read
values, and the two laws agree: entries of a table at distinct keys are
independent with the body's laws (`Pi.IsProduct.reads_mixed`), and so are the lanes
of a `vmap` (`GradedKernel.product_lanes_isProduct`).
-/

set_option autoImplicit false

namespace RePPL.Inference.Memo.Reads

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Meaning.Measurable RePPL.Ch.Meaning.Memo.Reconstruct.FirstIndex RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.FirstOrder.Buildable RePPL.Ch.Carrier.Kernel RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.Measurable.Substitution RePPL.Ch.Meaning.Safe.FirstOrder RePPL.Ch.Meaning.Rewrite RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe
open Probability.Measure

/-! ### The lanes of a one-dimensional `vmap` are independent -/

namespace GradedKernel

open RePPL.Ch.Carrier.Kernel.GradedKernel

/-- The coordinates of a finite product of probability kernels are
independent, each with its own kernel's law. -/
theorem finProduct_isProduct {carrier image : Type} {source : Space carrier}
    {target : Space image} :
    (extent : Nat) →
      (family : Fin extent → GradedKernel source target .prob) →
      (input : carrier) →
      Pi.IsProduct ((finProduct extent family).kernel input) fun position =>
        (family position).kernel input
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
      rw [GradedKernel.pair_apply]
      exact ((finProduct_isProduct extent (fun position => family position.succ) input).cons
          ((family 0).kernel input) ((family 0).probability rfl input) _ _).congr_laws
        fun position => by cases position using Fin.cases <;> rfl

/-- The lanes of a product over one extent are independent, each with its own
kernel's law. -/
theorem product_lanes_isProduct {carrier image : Type} {source : Space carrier}
    {target : Space image} (extent : Nat)
    (family : Shape.Index [extent] → GradedKernel source target .prob) (input : carrier) :
    Pi.IsProduct
      (((product [extent] family).kernel input).map (fun table position => table (position, ()))
        (Space.pi_reindex (fun _ : Shape.Index [extent] => target) fun position => (position, ())))
      fun position => (family (position, ())).kernel input := by
  have flat : ((product [extent] family).kernel input).map (fun table position => table (position, ()))
        (Space.pi_reindex (fun _ : Shape.Index [extent] => target) fun position => (position, ())) =
      (finProduct extent fun position => family (position, ())).kernel input := by
    rw [product_flat, Measure.map_comp]
    exact (Measure.map_congr_function _ _ (MeasurableMap.identity _) rfl).trans (Measure.map_id _)
  rw [flat]
  exact finProduct_isProduct extent (fun position => family (position, ())) input

end GradedKernel

/-! ### Environments with sites -/

/-- The sites hold the table's result type, which is first order. -/
theorem _root_.RePPL.Inference.Memo.Sites.context {outer : Ctx} {result : Ty}
    (resultType : FirstOrder result) (environment : FirstOrderContext outer) :
    (count : Nat) → FirstOrderContext (Sites count result outer)
  | 0 => environment
  | count + 1 => FirstOrderContext.cons resultType (Sites.context resultType environment count)

/-- An environment with the given site values above an enclosing one. -/
def _root_.RePPL.Inference.Memo.Sites.env {outer : Ctx} {result : Ty} :
    (count : Nat) →
      (Fin count → result.denote base) →
      Env base outer →
      Env base (Sites count result outer)
  | 0, _, environment => environment
  | count + 1, values, environment =>
      (values 0, Sites.env count (fun position => values position.succ) environment)

theorem _root_.RePPL.Inference.Memo.Sites.env_measurable {outer : Ctx} {result : Ty}
    (resultType : FirstOrder result) (environment : FirstOrderContext outer) :
    (count : Nat) →
      MeasurableMap
        (Space.product (Space.pi fun _ : Fin count => resultType.space) environment.space)
        (Sites.context resultType environment count).space
        (fun pair => Sites.env count pair.1 pair.2)
  | 0 => Space.second_measurable _ _
  | count + 1 =>
      Space.pair_measurable
        (MeasurableMap.comp
          (Space.coordinate_measurable (fun _ : Fin (count + 1) => resultType.space) 0)
          (Space.first_measurable _ _))
        (MeasurableMap.comp (Sites.env_measurable resultType environment count)
          (Space.pair_measurable
            (MeasurableMap.comp
              (Space.pi_reindex (fun _ : Fin (count + 1) => resultType.space) Fin.succ)
              (Space.first_measurable _ _))
            (Space.second_measurable _ _)))

theorem sitesSubst_pure {result : Ty} {outer target : Ctx} :
    (count : Nat) →
      (images : Fin count → Val target result) →
      (rest : Substitution outer target) →
      (∀ position, Pure (images position)) →
      (∀ {ty : Ty} (boundVar : Var outer ty), Pure (rest boundVar)) →
      ∀ {ty : Ty} (boundVar : Var (Sites count result outer) ty),
        Pure (Sites.sitesSubst count images rest boundVar)
  | 0, _, _, _, restPure, _, boundVar => restPure boundVar
  | _ + 1, _, _, imagesPure, _, _, .head => imagesPure 0
  | count + 1, images, rest, imagesPure, restPure, _, .tail boundVar =>
      sitesSubst_pure count (fun position => images position.succ) rest
        (fun position => imagesPure position.succ) restPure boundVar

theorem sitesSubst_eval {result : Ty} {outer target : Ctx} :
    (count : Nat) →
      (images : Fin count → Val target result) →
      (rest : Substitution outer target) →
      (imagesPure : ∀ position, Pure (images position)) →
      (restPure : ∀ {ty : Ty} (boundVar : Var outer ty), Pure (rest boundVar)) →
      (pure : ∀ {ty : Ty} (boundVar : Var (Sites count result outer) ty),
        Pure (Sites.sitesSubst count images rest boundVar)) →
      (environment : Env base target) →
      Substitution.eval base (Sites.sitesSubst count images rest) pure environment =
        Sites.env count
          (fun position => (images position).eval base (imagesPure position) environment)
          (rest.eval base restPure environment)
  | 0, _, _, _, _, _, _ => rfl
  | count + 1, images, rest, imagesPure, restPure, pure, environment =>
      Prod.ext rfl
        (sitesSubst_eval count (fun position => images position.succ) rest
          (fun position => imagesPure position.succ) restPure
          (fun boundVar => pure (.tail boundVar)) environment)

theorem sitesSubst_valueMeasurable {result : Ty} {outer target : Ctx}
    (resultType : FirstOrder result) {sourceEnvironment : FirstOrderContext outer}
    {targetEnvironment : FirstOrderContext target} :
    (count : Nat) →
      (images : Fin count → Val target result) →
      (rest : Substitution outer target) →
      (imagesPure : ∀ position, Pure (images position)) →
      (∀ position,
        ValueMeasurable targetEnvironment resultType (images position) (imagesPure position)) →
      (restMeasurable : MeasurableSubstitution sourceEnvironment targetEnvironment rest) →
      ∀ {ty : Ty} (boundVar : Var (Sites count result outer) ty),
        ValueMeasurable targetEnvironment
          ((Sites.context resultType sourceEnvironment count).lookup boundVar)
          (Sites.sitesSubst count images rest boundVar)
          (sitesSubst_pure count images rest imagesPure restMeasurable.pure boundVar)
  | 0, _, _, _, _, restMeasurable, _, boundVar => restMeasurable.measurable boundVar
  | _ + 1, _, _, _, imagesMeasurable, _, _, .head => imagesMeasurable 0
  | count + 1, images, rest, imagesPure, imagesMeasurable, restMeasurable, _, .tail boundVar =>
      sitesSubst_valueMeasurable resultType count (fun position => images position.succ) rest
        (fun position => imagesPure position.succ) (fun position => imagesMeasurable position.succ)
        restMeasurable boundVar

theorem sitesSubst_measurable {result : Ty} {outer target : Ctx} (resultType : FirstOrder result)
    {sourceEnvironment : FirstOrderContext outer} {targetEnvironment : FirstOrderContext target}
    (count : Nat) (images : Fin count → Val target result) (rest : Substitution outer target)
    (imagesPure : ∀ position, Pure (images position))
    (imagesMeasurable : ∀ position,
      ValueMeasurable targetEnvironment resultType (images position) (imagesPure position))
    (restMeasurable : MeasurableSubstitution sourceEnvironment targetEnvironment rest) :
    MeasurableSubstitution (Sites.context resultType sourceEnvironment count) targetEnvironment
      (Sites.sitesSubst count images rest) where
  pure := sitesSubst_pure count images rest imagesPure restMeasurable.pure
  measurable := sitesSubst_valueMeasurable resultType count images rest imagesPure imagesMeasurable
    restMeasurable

/-- The enclosing variables beneath one new binder evaluate to the enclosing
environment. -/
theorem tail_eval {outer : Ctx} {bound : Ty}
    (pure : ∀ {ty : Ty} (boundVar : Var outer ty),
      Pure (Phrase.var (.tail boundVar) : Val (bound :: outer) ty))
    (value : bound.denote base) (environment : Env base outer) :
    Substitution.eval base (fun boundVar => .var (.tail boundVar)) pure (value, environment) =
      environment :=
  Env.ext base _ _
    fun boundVar => by simp only [Substitution.eval, Var.get_tabulate, phrase_eval, Var.get]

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
variable {continuation : Code (.arrow key result :: outer) grade ty}

theorem find?_finRange {extent : Nat} (holds : Fin extent → Bool) (target : Fin extent)
    (exactly : ∀ position, holds position = true ↔ position = target) :
    (List.finRange extent).find? holds = some target := by
  cases found : (List.finRange extent).find? holds with
  | none =>
      exact absurd ((exactly target).mpr rfl)
        (by simpa using List.find?_eq_none.mp found target (List.mem_finRange target))
  | some position => exact congrArg some ((exactly position).mp (List.find?_some found))

/-- The key tensor holds each site's key at the site's lane. -/
theorem _root_.RePPL.Inference.Memo.Plan.ReadPlan.keyTensor_eval (plan : Plan.ReadPlan continuation)
    (pure : Pure plan.keyTensor) (environment : Env base outer) (position : Fin (plan.count + 1)) :
    plan.keyTensor.eval base pure environment (position, ()) =
      (plan.keys position).eval base (plan.keysPure position) environment := by
  simp only [Plan.ReadPlan.keyTensor, phrase_eval]
  refine (Keys.firstMatch_eval (context := .index [plan.count + 1] :: outer)
      (((plan.keys (Fin.last plan.count)).admitted_rename (Renaming.weaken _)).trans
        (plan.keysPure (Fin.last plan.count)))
      ((position, ()), environment)
      ((List.finRange (plan.count + 1)).map (Plan.keyArm plan.keys plan.keysPure)) _).trans
    ?_
  rw [List.find?_map]
  rw [find?_finRange _ position fun other => by
    simp only [Function.comp, Plan.keyArm, phrase_eval, Var.get]
    change Shape.indexEqual [plan.count + 1] (position, ()) (other, ()) = true ↔ _
    rw [Shape.indexEqual_iff]
    exact ⟨fun same => (congrArg Prod.fst same).symm, fun same => by rw [same]⟩]
  simp only [Option.map_some, Option.getD_some, Plan.keyArm]
  exact weaken_eval _ (plan.keysPure position) _ _ _

/-- Whether the site at `other` has the key of the site at `position`. -/
noncomputable def _root_.RePPL.Inference.Memo.Plan.ReadPlan.sameKey (plan : Plan.ReadPlan continuation)
    (environment : Env base outer) (position other : Fin (plan.count + 1)) : Bool :=
  @decide
    ((plan.keys other).eval base (plan.keysPure other) environment =
      (plan.keys position).eval base (plan.keysPure position) environment)
    (Classical.propDecidable _)

theorem _root_.RePPL.Inference.Memo.Plan.ReadPlan.sameKey_iff (plan : Plan.ReadPlan continuation)
    (environment : Env base outer) (position other : Fin (plan.count + 1)) :
    plan.sameKey environment position other = true ↔
      (plan.keys other).eval base (plan.keysPure other) environment =
        (plan.keys position).eval base (plan.keysPure position) environment :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

/-- The lane a site reads: the first site whose key equals its own. -/
noncomputable def _root_.RePPL.Inference.Memo.Plan.ReadPlan.firstLane (plan : Plan.ReadPlan continuation)
    (environment : Env base outer) (position : Fin (plan.count + 1)) : Fin (plan.count + 1) :=
  ((List.finRange (plan.count + 1)).find? (plan.sameKey environment position)).getD position

theorem _root_.RePPL.Inference.Memo.Plan.ReadPlan.firstLane_key (plan : Plan.ReadPlan continuation)
    (environment : Env base outer) (position : Fin (plan.count + 1)) :
    (plan.keys (plan.firstLane environment position)).eval base
        (plan.keysPure (plan.firstLane environment position)) environment =
      (plan.keys position).eval base (plan.keysPure position) environment := by
  unfold Plan.ReadPlan.firstLane
  cases found : (List.finRange (plan.count + 1)).find? (plan.sameKey environment position) with
  | none => rfl
  | some other => exact (plan.sameKey_iff environment position other).mp (List.find?_some found)

theorem _root_.RePPL.Inference.Memo.Plan.ReadPlan.firstLane_shared (plan : Plan.ReadPlan continuation)
    (environment : Env base outer) (position other : Fin (plan.count + 1))
    (same : (plan.keys position).eval base (plan.keysPure position) environment =
      (plan.keys other).eval base (plan.keysPure other) environment) :
    plan.firstLane environment position = plan.firstLane environment other := by
  have predicate : plan.sameKey environment position = plan.sameKey environment other := by
    funext chosen
    apply Bool.eq_iff_iff.mpr
    rw [plan.sameKey_iff, plan.sameKey_iff, same]
  unfold Plan.ReadPlan.firstLane
  rw [predicate]
  cases found : (List.finRange (plan.count + 1)).find? (plan.sameKey environment other) with
  | none =>
      exact absurd ((plan.sameKey_iff environment other other).mpr rfl)
        (by simpa using List.find?_eq_none.mp found other (List.mem_finRange other))
  | some _ => rfl

/-- The indexed tensor preserves both the position and the original key. -/
theorem _root_.RePPL.Inference.Memo.Plan.ReadPlan.indexedKeys_eval (plan : Plan.ReadPlan continuation)
    (pure : Pure plan.indexedKeys) (input : Env base outer) (position : Fin (plan.count + 1)) :
    plan.indexedKeys.eval base pure input (position, ()) =
      ((position, ()), (plan.keys position).eval base (plan.keysPure position) input) := by
  have weakenedPure : Pure (plan.keyTensor.weaken (.index [plan.count + 1])) := by
    simpa only [Plan.ReadPlan.indexedKeys, Core.Pure, Phrase.admitted, Ty.total, Bool.true_and,
      Bool.and_true] using pure
  have tensorPure : Pure plan.keyTensor :=
    (plan.keyTensor.admitted_rename (Renaming.weaken (.index [plan.count + 1]))).symm.trans
      weakenedPure
  simp only [Plan.ReadPlan.indexedKeys, phrase_eval, Var.get]
  rw [weaken_eval plan.keyTensor tensorPure]
  congr 1
  exact plan.keyTensor_eval _ input position

/-- The bounded search is pure even when a lane has no predecessor. -/
theorem _root_.RePPL.Inference.Memo.Plan.ReadPlan.firstAt_pure (plan : Plan.ReadPlan continuation)
    (keyType : Key key) :
    Pure (plan.firstAt keyType) := by
  have payloadPure : Pure (Val.var (Var.head : Var (.product (.index [plan.count + 1]) key :: outer)
    (.product (.index [plan.count + 1]) key))) := keyType.total
  exact firstIndex_pure _ _ _
    (fun other =>
      Keys.keyEq_pure keyType
        (((plan.keys other).admitted_rename (Renaming.weaken _)).trans (plan.keysPure other))
        (Keys.second_pure rfl keyType.total payloadPure))
    (Keys.first_pure rfl keyType.total payloadPure)

/-- At an indexed lane the syntax search returns precisely its first lane. -/
theorem _root_.RePPL.Inference.Memo.Plan.ReadPlan.firstAt_eval (plan : Plan.ReadPlan continuation)
    (keyType : Key key) (input : Env base outer)
    (position : Fin (plan.count + 1)) :
    (plan.firstAt keyType).eval base (plan.firstAt_pure keyType)
        (((position, ()), (plan.keys position).eval base (plan.keysPure position) input), input) =
      (plan.firstLane input position, ()) := by
  let payload := ((position, ()), (plan.keys position).eval base (plan.keysPure position) input)
  have payloadPure : Pure (Val.var (Var.head : Var (.product (.index [plan.count + 1]) key :: outer)
    (.product (.index [plan.count + 1]) key))) := keyType.total
  let comparison : Fin (plan.count + 1) →
      Val (.product (.index [plan.count + 1]) key :: outer) .bool := fun other =>
        Keys.keyEq keyType ((plan.keys other).weaken _) (.projectSecond (Val.var .head))
  have comparisonPure : ∀ other, Pure (comparison other) := fun other =>
    Keys.keyEq_pure keyType
      (((plan.keys other).admitted_rename (Renaming.weaken _)).trans (plan.keysPure other))
      (Keys.second_pure rfl keyType.total payloadPure)
  have predicate : (fun other =>
        (comparison other).eval base (comparisonPure other) (payload, input)) =
      plan.sameKey input position := by
    funext other
    apply Bool.eq_iff_iff.mpr
    rw [plan.sameKey_iff]
    refine (Keys.keyEq_eval keyType
        ((plan.keys other).weaken (.product (.index [plan.count + 1]) key))
        (.projectSecond (Val.var .head))
        (((plan.keys other).admitted_rename (Renaming.weaken _)).trans (plan.keysPure other))
        (Keys.second_pure rfl keyType.total payloadPure) (comparisonPure other)
        (payload, input)).trans
      ?_
    rw [weaken_eval _ (plan.keysPure other)]
    simp only [phrase_eval, Var.get] <;> rfl
  change (firstIndex (List.finRange (plan.count + 1)) comparison
    (.projectFirst (Val.var .head))).eval base _ (payload, input) = _
  rw [firstIndex_eval _ _ _ comparisonPure (Keys.first_pure rfl keyType.total payloadPure),
    predicate]
  simp only [phrase_eval, Var.get]
  unfold Plan.ReadPlan.firstLane
  cases (List.finRange (plan.count + 1)).find? (plan.sameKey input position) <;> rfl

/-- Replace the body key by the second component of the indexed payload. -/
theorem indexedKeySubst_measurable (extent : Nat) (keyType : Key key)
    (environment : FirstOrderContext outer) :
    MeasurableSubstitution (FirstOrderContext.cons keyType.firstOrder environment)
      (FirstOrderContext.cons (.product (.index [extent]) keyType.firstOrder) environment)
      (Plan.indexedKeySubst extent) where
  pure boundVar := by
    cases boundVar with
    | head => exact Keys.second_pure rfl keyType.total keyType.total
    | tail boundVar => exact (environment.lookup boundVar).total
  measurable boundVar := by
    cases boundVar with
    | head =>
        exact ValueMeasurable.snd (leftType := .index [extent]) (rightType := keyType.firstOrder)
          (ValueMeasurable.var _ .head)
    | tail boundVar => exact ValueMeasurable.var _ (.tail boundVar)

/-- Every enclosing variable read beneath one new binder. -/
theorem tail_measurable {outer : Ctx} {bound : Ty} (environment : FirstOrderContext outer)
    (boundType : FirstOrder bound) :
    MeasurableSubstitution environment (FirstOrderContext.cons boundType environment)
      (fun boundVar => (.var (.tail boundVar) : Val (bound :: outer) _)) where
  pure := fun boundVar => (environment.lookup boundVar).total
  measurable := fun boundVar =>
    ValueMeasurable.var (FirstOrderContext.cons boundType environment) (.tail boundVar)

/-! ### Safety of the rewrite's values -/

/-- Every enclosing variable read beneath one new binder is safe everywhere. -/
theorem tail_safe {outer : Ctx} {bound : Ty} (environment : FirstOrderContext outer) :
    ∀ {ty : Ty} (boundVar : Var outer ty),
      Safe (Phrase.var (.tail boundVar) : Val (bound :: outer) ty) Probability.Measure.Set.univ :=
  fun boundVar =>
    Safe.of_pure (phrase := (Phrase.var (.tail boundVar) : Val (bound :: outer) _))
      (environment.lookup boundVar).total _

/-- The body key from the lane payload, and each enclosing variable, are safe
everywhere. -/
theorem indexedKeySubst_safe (extent : Nat) (keyType : Key key)
    (environment : FirstOrderContext outer) :
    ∀ {ty : Ty} (boundVar : Var (key :: outer) ty),
      Safe (Plan.indexedKeySubst extent boundVar) Probability.Measure.Set.univ :=
  fun boundVar =>
    Safe.of_pure ((indexedKeySubst_measurable extent keyType environment).pure boundVar) _

/-- The site reads are safe everywhere. -/
theorem _root_.RePPL.Inference.Memo.Plan.ReadPlan.readSubst_safe (plan : Plan.ReadPlan continuation)
    (environment : FirstOrderContext outer)
    (readPure : ∀ position,
      Pure (Phrase.app (.var .head) ((plan.keys position).weaken _) : Val
        (.arrow key result :: outer) result)) :
    ∀ {ty : Ty} (boundVar : Var (Sites (plan.count + 1) result outer) ty),
      Safe (plan.readSubst boundVar) Probability.Measure.Set.univ :=
  Sites.sitesSubst_safe (plan.count + 1) _ _
    (fun position => Safe.of_pure (readPure position) (region := _))
    (tail_safe (bound := .arrow key result) environment)

/-- Each site's pick from its first lane is safe everywhere. -/
theorem _root_.RePPL.Inference.Memo.Plan.ReadPlan.pickSubst_safe (plan : Plan.ReadPlan continuation)
    {keyType : Key key}
    {resultTotal : result.total = true} (environment : FirstOrderContext outer) :
    ∀ {ty : Ty} (boundVar : Var (Sites (plan.count + 1) result outer) ty),
      Safe (plan.pickSubst keyType resultTotal boundVar) Probability.Measure.Set.univ :=
  Sites.sitesSubst_safe (plan.count + 1) _ _
    (fun position =>
      Safe.of_pure (Keys.firstMatch_pure (Plan.laneRead_pure resultTotal position) _) (region := _))
    (tail_safe (bound := .tensor [plan.count + 1] result) environment)

/-- The body of a memo allocation read first order is first order. -/
theorem memBody {keyType : Key key} {body : Code (key :: outer) .prob result}
    {continuation : Code (.arrow key result :: outer) grade ty}
    {environment : FirstOrderContext outer} {resultType : FirstOrder ty}
    (valueType : FirstOrder result)
    (source : FirstOrderInterpretation environment resultType
      (.bind (.mem keyType body) continuation)) :
    FirstOrderInterpretation (FirstOrderContext.cons keyType.firstOrder environment) valueType
      body :=
  ⟨safe_restrict body (fun _ _ => trivial)
      (mem_body (source.source (a := .memo keyType valueType)).safe)⟩

/-! ### Interpreting the rewrite without rebuilding the body -/

/-- The original keys already carry purity certificates. -/
theorem _root_.RePPL.Inference.Memo.Plan.ReadPlan.keyTensor_pure (plan : Plan.ReadPlan continuation) :
    Pure plan.keyTensor :=
  Keys.firstMatch_pure
    (((plan.keys (Fin.last plan.count)).admitted_rename (Renaming.weaken _)).trans
      (plan.keysPure (Fin.last plan.count)))
    _

theorem _root_.RePPL.Inference.Memo.Plan.ReadPlan.indexedKeys_pure (plan : Plan.ReadPlan continuation) :
    Pure plan.indexedKeys := by
  simpa only [Plan.ReadPlan.indexedKeys, Core.Pure, Phrase.admitted, Ty.total, Bool.true_and,
    Bool.and_true, Phrase.weaken] using (plan.keyTensor.admitted_rename
      (Renaming.weaken (.index [plan.count + 1]))).trans
    plan.keyTensor_pure

/-- Reuse a body's reading under the executable first-occurrence case. -/
@[trust_claim] theorem _root_.RePPL.Inference.Memo.Plan.ReadPlan.interpretFirstBody
    (plan : Plan.ReadPlan continuation) (keyType : Key key)
    (canonical : Canonical result)
    (canonicalSafe : Safe canonical.value Probability.Measure.Set.univ)
    {environment : FirstOrderContext outer} {valueType : FirstOrder result}
    {body : Code (key :: outer) .prob result}
    (reading : FirstOrderInterpretation (FirstOrderContext.cons keyType.firstOrder environment)
      valueType body) :
    FirstOrderInterpretation
      (FirstOrderContext.cons (.product (.index [plan.count + 1]) keyType.firstOrder) environment)
      valueType (plan.firstBody keyType canonical body) := by
  let indexedEnvironment :=
    FirstOrderContext.cons (.product (.index [plan.count + 1]) keyType.firstOrder) environment
  let original := reading.subst indexedEnvironment (Plan.indexedKeySubst (plan.count + 1))
    (indexedKeySubst_safe _ keyType environment)
  let condition : Val (.product (.index [plan.count + 1]) key :: outer) .bool :=
    .indexEq (plan.firstAt keyType) (.projectFirst (.var .head))
  have conditionPure : Pure condition := Bool.and_eq_true_iff.mpr
    ⟨plan.firstAt_pure keyType, Keys.first_pure rfl keyType.total keyType.total⟩
  let choice := Val.ite condition (Val.inl (right := .unit) Val.unit) (Val.inr Val.unit)
  have choicePure : Pure choice :=
    Bool.and_eq_true_iff.mpr ⟨conditionPure, Bool.and_eq_true_iff.mpr ⟨rfl, rfl⟩⟩
  let default : FirstOrderInterpretation indexedEnvironment valueType
      (.ret (canonical.inContext _)) :=
    ⟨ret (Safe.rename _ _ canonicalSafe)⟩
  exact FirstOrderInterpretation.sumCases .unit .unit choicePure
    (original.rename (Renaming.weaken .unit) (FirstOrderContext.cons .unit indexedEnvironment))
    (default.rename (Renaming.weaken .unit) (FirstOrderContext.cons .unit indexedEnvironment))

/-- Interpret the same abstracted continuation beneath either sampler. -/
@[trust_claim] theorem _root_.RePPL.Inference.Memo.Plan.ReadPlan.interpretDraws
    (plan : Plan.ReadPlan continuation) (keyType : Key key)
    {environment : FirstOrderContext outer}
    {resultType : FirstOrder ty} {valueType : FirstOrder result}
    (abstracted : FirstOrderInterpretation (Sites.context valueType environment (plan.count + 1))
      resultType plan.abstracted)
    {draw : Code outer .prob (.tensor [plan.count + 1] result)}
    (reading : FirstOrderInterpretation environment (.tensor [plan.count + 1] valueType) draw) :
    FirstOrderInterpretation environment resultType
      (.bind draw (plan.abstracted.subst (plan.pickSubst keyType valueType.total))) :=
  reading.bind (abstracted.subst _ _ (plan.pickSubst_safe environment))

/-- The original draw-at-every-site builder reuses its supplied body law. -/
@[trust_claim] theorem _root_.RePPL.Inference.Memo.Plan.ReadPlan.interpretProgram
    (plan : Plan.ReadPlan continuation) (keyType : Key key)
    {environment : FirstOrderContext outer}
    {resultType : FirstOrder ty} {valueType : FirstOrder result}
    {body : Code (key :: outer) .prob result}
    (abstracted : FirstOrderInterpretation (Sites.context valueType environment (plan.count + 1))
      resultType plan.abstracted)
    (reading : FirstOrderInterpretation (FirstOrderContext.cons keyType.firstOrder environment)
      valueType body) :
    FirstOrderInterpretation environment resultType
      (plan.program keyType valueType.total body) :=
  plan.interpretDraws keyType (environment := environment) (valueType := valueType)
    abstracted (FirstOrderInterpretation.vmap keyType.firstOrder plan.keyTensor_pure reading)

/-- The first-occurrence builder also reuses the body, including guarded loops. -/
@[trust_claim] theorem _root_.RePPL.Inference.Memo.Plan.ReadPlan.interpretFirstProgram
    (plan : Plan.ReadPlan continuation) (keyType : Key key)
    (canonical : Canonical result)
    (canonicalSafe : Safe canonical.value Probability.Measure.Set.univ)
    {environment : FirstOrderContext outer} {resultType : FirstOrder ty}
    {valueType : FirstOrder result} {body : Code (key :: outer) .prob result}
    (abstracted : FirstOrderInterpretation (Sites.context valueType environment (plan.count + 1))
      resultType plan.abstracted)
    (reading : FirstOrderInterpretation (FirstOrderContext.cons keyType.firstOrder environment)
      valueType body) :
    FirstOrderInterpretation environment resultType
      (plan.firstProgram keyType valueType.total canonical body) :=
  let argumentType := FirstOrder.product (.index [plan.count + 1]) keyType.firstOrder
  let guard := plan.interpretFirstBody keyType canonical canonicalSafe
    (environment := environment) (valueType := valueType) reading
  plan.interpretDraws keyType (environment := environment) (valueType := valueType)
    abstracted (FirstOrderInterpretation.vmap argumentType plan.indexedKeys_pure guard)

/-- The guard's true branch runs the original body at the lane's key. -/
@[trust_claim] theorem _root_.RePPL.Inference.Memo.Plan.ReadPlan.firstBody_first
    (plan : Plan.ReadPlan continuation) (keyType : Key key)
    (canonical : Canonical result)
    (canonicalSafe : Safe canonical.value Probability.Measure.Set.univ)
    (body : Code (key :: outer) .prob result) {environment : FirstOrderContext outer}
    {valueType : FirstOrder result}
    (bodyInterpretation : FirstOrderInterpretation
      (FirstOrderContext.cons keyType.firstOrder environment) valueType body)
    (guard : FirstOrderInterpretation
      (FirstOrderContext.cons (.product (.index [plan.count + 1]) keyType.firstOrder) environment)
      valueType (plan.firstBody keyType canonical body))
    (input : Env base outer) (position : Fin (plan.count + 1))
    (first : plan.firstLane input position = position) :
    guard.kernel
        (((position, ()), (plan.keys position).eval base (plan.keysPure position) input), input) =
      bodyInterpretation.kernel
        ((plan.keys position).eval base (plan.keysPure position) input, input) := by
  let indexedEnvironment :=
    FirstOrderContext.cons (.product (.index [plan.count + 1]) keyType.firstOrder) environment
  let original := bodyInterpretation.subst indexedEnvironment
    (Plan.indexedKeySubst (plan.count + 1)) (indexedKeySubst_safe _ keyType environment)
  let shifted :=
    original.rename (Renaming.weaken .unit) (FirstOrderContext.cons .unit indexedEnvironment)
  let default :=
    (⟨ret (Safe.rename _ _ canonicalSafe)⟩ :
        FirstOrderInterpretation indexedEnvironment valueType (.ret (canonical.inContext _))).rename
      (Renaming.weaken .unit) (FirstOrderContext.cons .unit indexedEnvironment)
  have conditionPure : Pure
      (Val.indexEq (plan.firstAt keyType) (.projectFirst (.var .head))) :=
    Bool.and_eq_true_iff.mpr
      ⟨plan.firstAt_pure keyType, Keys.first_pure rfl keyType.total keyType.total⟩
  have choicePure : Pure (Val.ite
    (Val.indexEq (plan.firstAt keyType) (.projectFirst (.var .head)))
    (Val.inl (right := .unit) Val.unit) (Val.inr Val.unit)) :=
    Bool.and_eq_true_iff.mpr ⟨conditionPure, Bool.and_eq_true_iff.mpr ⟨rfl, rfl⟩⟩
  erw [FirstOrderInterpretation.kernel_sumCases_apply (e := indexedEnvironment) (o := valueType)
    .unit .unit guard shifted default choicePure]
  have selected := plan.firstAt_eval keyType input position
  rw [first] at selected
  have condition : Shape.indexEqual [plan.count + 1]
        ((plan.firstAt keyType).eval base (plan.firstAt_pure keyType)
          (((position, ()), (plan.keys position).eval base (plan.keysPure position) input), input))
        (position, ()) = true := Shape.indexEqual_iff.mpr selected
  simp only [phrase_eval, Var.get, condition, Sum.elim]
  rw [FirstOrderInterpretation.kernel_rename_apply shifted original, Renaming.eval_weaken,
    FirstOrderInterpretation.kernel_subst_apply original bodyInterpretation
      (indexedKeySubst_measurable _ keyType environment).pure
      (indexedKeySubst_safe _ keyType environment)]
  congr 1
  exact Env.ext base _ _ fun boundVar => by
    simp only [Substitution.eval, Var.get_tabulate]
    cases boundVar with
    | head =>
        change Phrase.eval base (.projectSecond (.var .head)) _ _ = _
        simp only [phrase_eval, Var.get]
    | tail boundVar =>
        change Phrase.eval base (.var (.tail boundVar)) _ _ = _
        simp only [phrase_eval, Var.get]

/-- A site reads its first lane. -/
theorem _root_.RePPL.Inference.Memo.Plan.ReadPlan.pick_eval (plan : Plan.ReadPlan continuation)
    (keyType : Key key)
    (resultTotal : result.total = true) (position : Fin (plan.count + 1))
    (pure : Pure (plan.pick keyType resultTotal position))
    (lanes : Shape.Index [plan.count + 1] → result.denote base) (environment : Env base outer) :
    (plan.pick keyType resultTotal position).eval base pure (lanes, environment) =
      lanes (plan.firstLane environment position, ()) := by
  have predicate : ((fun arm : Keys.Arm (Plan.Lanes plan.count result outer) result =>
          arm.condition.eval base arm.conditionPure (lanes, environment)) ∘
        Plan.pickArm plan keyType resultTotal position) =
      plan.sameKey environment position := by
    funext other
    apply Bool.eq_iff_iff.mpr
    rw [plan.sameKey_iff]
    simp only [Function.comp, Plan.pickArm]
    refine (Keys.keyEq_eval keyType
        ((plan.keys other).weaken (.tensor [plan.count + 1] result))
        ((plan.keys position).weaken (.tensor [plan.count + 1] result))
        (((plan.keys other).admitted_rename (Renaming.weaken _)).trans (plan.keysPure other))
        (((plan.keys position).admitted_rename (Renaming.weaken _)).trans (plan.keysPure position))
        _ (lanes, environment)).trans
      ?_
    rw [weaken_eval _ (plan.keysPure other), weaken_eval _ (plan.keysPure position)]
  refine (Keys.firstMatch_eval (Plan.laneRead_pure resultTotal position) (lanes, environment)
      ((List.finRange (plan.count + 1)).map
        (Plan.pickArm plan keyType resultTotal position))
      pure).trans
    ?_
  rw [List.find?_map, predicate]
  simp only [Plan.laneRead, phrase_eval, Var.get]
  unfold Plan.ReadPlan.firstLane
  cases (List.finRange (plan.count + 1)).find? (plan.sameKey environment position) <;>
    simp only [Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Plan.pickArm,
      Plan.laneRead, phrase_eval, Var.get] <;>
    rfl

/-! ### Soundness -/

/-- The rewritten program has the source's kernel. `abstracted` is the
reading of the continuation with its reads replaced by site variables;
`FirstOrderInterpretation.ofBuildable` supplies it for a closed program. -/
@[trust_claim] theorem _root_.RePPL.Inference.Memo.Plan.ReadPlan.draws_sound
    (plan : Plan.ReadPlan continuation) (keyType : Key key)
    (body : Code (key :: outer) .prob result)
    {environment : FirstOrderContext outer} {resultType : FirstOrder ty}
    (valueType : FirstOrder result)
    (abstracted : FirstOrderInterpretation (Sites.context valueType environment (plan.count + 1))
      resultType plan.abstracted)
    (source : FirstOrderInterpretation environment resultType
      (.bind (.mem keyType body) continuation))
    (bodyInterpretation : FirstOrderInterpretation
      (FirstOrderContext.cons keyType.firstOrder environment) valueType body)
    (keyMeasurable : ∀ position,
      ValueMeasurable environment keyType.firstOrder (plan.keys position) (plan.keysPure position))
    {draw : Code outer .prob (.tensor [plan.count + 1] result)}
    (laneDraws : FirstOrderInterpretation environment (.tensor [plan.count + 1] valueType) draw)
    (laneLaws : Env base outer → Fin (plan.count + 1) → Measure valueType.space)
    (independent : ∀ input,
      Pi.IsProduct
        ((laneDraws.kernel input).map (fun table position => table (position, ()))
          (Space.pi_reindex (fun _ : Shape.Index [plan.count + 1] => valueType.space)
            fun position => (position, ())))
        (laneLaws input))
    (agreeAt : ∀ input position,
      plan.firstLane input position = position →
        laneLaws input position =
          bodyInterpretation.kernel
            ((plan.keys position).eval base (plan.keysPure position) input, input))
    (target : FirstOrderInterpretation environment resultType
      (.bind draw (plan.abstracted.subst (plan.pickSubst keyType valueType.total)))) :
    target.kernel = source.kernel := by
  let tableType : FirstOrder (.arrow key result) := .memo keyType valueType
  let table : FirstOrderInterpretation environment tableType (.mem keyType body) :=
    ⟨Safe.mem_firstOrder keyType bodyInterpretation.safe valueType⟩
  have readPure : ∀ position,
      Pure (Phrase.app (.var .head) ((plan.keys position).weaken _) : Val
        (.arrow key result :: outer) result) := fun position =>
          Bool.and_eq_true_iff.mpr ⟨tableType.total,
            ((plan.keys position).admitted_rename (Renaming.weaken _)).trans
              (plan.keysPure position)⟩
  have readMeasurable : MeasurableSubstitution
      (Sites.context valueType environment (plan.count + 1))
      (FirstOrderContext.cons tableType environment) plan.readSubst :=
    sitesSubst_measurable valueType (plan.count + 1) _ _ readPure
      (fun position =>
        ValueMeasurable.memo_app keyType
          (ValueMeasurable.var (FirstOrderContext.cons tableType environment) .head)
          (ValueMeasurable.rename (keyMeasurable position) _ (Renaming.weaken _)))
      (tail_measurable environment tableType)
  let lanesType : FirstOrder (.tensor [plan.count + 1] result) := .tensor _ valueType
  have pickMeasurable : MeasurableSubstitution
      (Sites.context valueType environment (plan.count + 1))
      (FirstOrderContext.cons lanesType environment)
      (plan.pickSubst keyType valueType.total) :=
    sitesSubst_measurable valueType (plan.count + 1) _ _
      (fun position => Keys.firstMatch_pure (Plan.laneRead_pure valueType.total position) _)
      (fun position =>
        Keys.firstMatch_measurable
          (ValueMeasurable.tensorIndex
            (ValueMeasurable.var (FirstOrderContext.cons lanesType environment) .head)
            (ValueMeasurable.literal _ _ _))
          _ fun arm member => by
            obtain ⟨other, _, rfl⟩ := List.mem_map.mp member
            exact ⟨Keys.keyEq_measurable keyType,
              ValueMeasurable.tensorIndex
                (ValueMeasurable.var (FirstOrderContext.cons lanesType environment) .head)
                (ValueMeasurable.literal _ _ _)⟩) (tail_measurable environment lanesType)
  have readSafe : ∀ {ty : Ty} (boundVar : Var (Sites (plan.count + 1) result outer) ty),
      Safe (plan.readSubst boundVar) Probability.Measure.Set.univ :=
    plan.readSubst_safe environment readPure
  have pickSafe : ∀ {ty : Ty} (boundVar : Var (Sites (plan.count + 1) result outer) ty),
      Safe (plan.pickSubst keyType valueType.total boundVar)
        Probability.Measure.Set.univ := plan.pickSubst_safe environment
  have reconstructedKernel : (table.bind (abstracted.subst _ _ readSafe)).kernel =
      source.kernel := by
    obtain ⟨reading, same⟩ :=
      (bind_congr_lawRefines (.mem keyType body) plan.reconstruct).kernel source
    exact Kernel.ext same
  refine Eq.trans ?_ reconstructedKernel
  change (laneDraws.bind (abstracted.subst _ _ pickSafe)).kernel =
    (table.bind (abstracted.subst _ _ readSafe)).kernel
  apply Kernel.ext
  intro input
  let place : (Fin (plan.count + 1) → result.denote base) →
      Env base (Sites (plan.count + 1) result outer) := fun values =>
        Sites.env (plan.count + 1) values input
  have placeMeasurable : MeasurableMap (Space.pi fun _ : Fin (plan.count + 1) => valueType.space)
      (Sites.context valueType environment (plan.count + 1)).space place :=
    MeasurableMap.comp (Sites.env_measurable valueType environment (plan.count + 1))
      (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ input))
  let continuation := abstracted.kernel.precomp place placeMeasurable
  let keyAt : Fin (plan.count + 1) → key.denote base := fun position =>
    (plan.keys position).eval base (plan.keysPure position) input
  have tableSide : (table.bind (abstracted.subst _ _ readSafe)).kernel input =
      ((table.kernel input).map (fun table position => table (keyAt position))
          (Space.pi_reindex (fun _ : key.denote base => valueType.space) keyAt)).bind
        continuation := by
    rw [Measure.bind_map]
    rw [FirstOrderInterpretation.kernel_bind_apply tableType _ (abstracted.subst _ _ readSafe)]
    congr 1
    apply Kernel.ext
    intro table
    rw [Kernel.precomp_apply, Kernel.precomp_apply, Kernel.precomp_apply,
      FirstOrderInterpretation.kernel_subst_apply _ abstracted readMeasurable.pure readSafe]
    congr 1
    refine (sitesSubst_eval (plan.count + 1) _ _ readPure
        (tail_measurable environment tableType).pure readMeasurable.pure (table, input)).trans
      ?_
    congr 1
    · funext position
      simp only [phrase_eval, Var.get]
      rw [weaken_eval _ (plan.keysPure position)]
    · exact tail_eval _ table input
  have laneSide : (laneDraws.bind (abstracted.subst _ _ pickSafe)).kernel input =
      ((laneDraws.kernel input).map
          (fun table position => table (plan.firstLane input position, ()))
          (Space.pi_reindex (fun _ : Shape.Index [plan.count + 1] => valueType.space)
            fun position => (plan.firstLane input position, ()))).bind
        continuation := by
    rw [Measure.bind_map]
    rw [FirstOrderInterpretation.kernel_bind_apply lanesType _ (abstracted.subst _ _ pickSafe)]
    congr 1
    apply Kernel.ext
    intro table
    rw [Kernel.precomp_apply, Kernel.precomp_apply, Kernel.precomp_apply,
      FirstOrderInterpretation.kernel_subst_apply _ abstracted pickMeasurable.pure pickSafe]
    congr 1
    refine (sitesSubst_eval (plan.count + 1) _ _
        (fun position => Keys.firstMatch_pure (Plan.laneRead_pure valueType.total position) _)
        (tail_measurable environment lanesType).pure pickMeasurable.pure (table, input)).trans
      ?_
    congr 1
    · funext position
      exact plan.pick_eval keyType valueType.total position _ table input
    · exact tail_eval _ table input
  rw [tableSide, laneSide]
  congr 1
  symm
  refine (Pi.IsProduct.reads_mixed
      (FirstOrderInterpretation.kernel_mem_isProduct keyType table bodyInterpretation input) keyAt
      (plan.firstLane input) (plan.firstLane_key input)
      (fun position other same => plan.firstLane_shared input position other same)
      (independent input) (agreeAt input)).trans
    ?_
  rw [Measure.map_comp]

@[trust_claim] theorem _root_.RePPL.Inference.Memo.Plan.ReadPlan.program_sound
    (plan : Plan.ReadPlan continuation) (keyType : Key key)
    (body : Code (key :: outer) .prob result)
    {environment : FirstOrderContext outer} {resultType : FirstOrder ty}
    (valueType : FirstOrder result)
    (abstracted : FirstOrderInterpretation (Sites.context valueType environment (plan.count + 1))
      resultType plan.abstracted)
    (source : FirstOrderInterpretation environment resultType
      (.bind (.mem keyType body) continuation))
    (target : FirstOrderInterpretation environment resultType
      (plan.program keyType valueType.total body)) : target.kernel = source.kernel := by
  let reading := memBody valueType source
  let lanes := FirstOrderInterpretation.vmap (e := environment) (o := valueType) keyType.firstOrder
    plan.keyTensor_pure reading
  refine plan.draws_sound keyType body valueType abstracted source reading
    (fun position => Evidence.valueMeasurable _ _ _ (plan.keysPure position)) lanes
    (fun input position =>
      reading.kernel ((plan.keys position).eval base (plan.keysPure position) input, input))
    ?_ (fun _ _ _ => rfl) target
  intro input
  rw [FirstOrderInterpretation.kernel_vmap_apply keyType.firstOrder lanes reading
      plan.keyTensor_pure]
  exact (GradedKernel.product_lanes_isProduct (plan.count + 1) _ input).congr_laws
    fun position => by
      change reading.kernel (plan.keyTensor.eval base plan.keyTensor_pure input (position, ()), input) = _
      rw [plan.keyTensor_eval]

/-- Only representative lanes need the original body's law; other lanes
may return any deterministic closed value. -/
@[trust_claim] theorem _root_.RePPL.Inference.Memo.Plan.ReadPlan.firstProgram_sound
    (plan : Plan.ReadPlan continuation) (keyType : Key key)
    (canonical : Canonical result)
    (canonicalSafe : Safe canonical.value Probability.Measure.Set.univ)
    (body : Code (key :: outer) .prob result) {environment : FirstOrderContext outer}
    {resultType : FirstOrder ty} (valueType : FirstOrder result)
    (abstracted : FirstOrderInterpretation (Sites.context valueType environment (plan.count + 1))
      resultType plan.abstracted)
    (source : FirstOrderInterpretation environment resultType
      (.bind (.mem keyType body) continuation))
    (target : FirstOrderInterpretation environment resultType
      (plan.firstProgram keyType valueType.total canonical body)) :
    target.kernel = source.kernel := by
  let reading := memBody valueType source
  let argumentType := FirstOrder.product (.index [plan.count + 1]) keyType.firstOrder
  let guard := plan.interpretFirstBody keyType canonical canonicalSafe
    (environment := environment) (valueType := valueType) reading
  let lanes := FirstOrderInterpretation.vmap (e := environment) (o := valueType) argumentType
    plan.indexedKeys_pure guard
  refine plan.draws_sound keyType body valueType abstracted source reading
    (fun position => Evidence.valueMeasurable _ _ _ (plan.keysPure position)) lanes
    (fun input position =>
      guard.kernel (plan.indexedKeys.eval base plan.indexedKeys_pure input (position, ()), input))
    ?_ ?_ target
  · intro input
    rw [FirstOrderInterpretation.kernel_vmap_apply argumentType lanes guard plan.indexedKeys_pure]
    exact GradedKernel.product_lanes_isProduct (plan.count + 1) _ input
  · intro input position first
    rw [plan.indexedKeys_eval]
    exact plan.firstBody_first keyType canonical canonicalSafe body
      (environment := environment) reading guard input position first

@[trust_claim] theorem memReads_interpret (plan : Plan.ReadPlan continuation) (keyType : Key key)
    (built : buildable plan.abstracted = true)
    {body : Code (key :: outer) .prob result} {environment : FirstOrderContext outer}
    {resultType : FirstOrder ty} (valueType : FirstOrder result)
    (source : FirstOrderInterpretation environment resultType
      (.bind (.mem keyType body) continuation)) :
    FirstOrderInterpretation environment resultType
      (plan.rewrite keyType valueType.total body) := by
  let reading := memBody valueType source
  let abstracted := FirstOrderInterpretation.ofBuildable
    (Sites.context valueType environment (plan.count + 1)) resultType plan.abstracted built
  unfold Plan.ReadPlan.rewrite
  cases synthesized : Canonical.synthesize? result with
  | none =>
      exact plan.interpretProgram keyType (environment := environment)
        (valueType := valueType) abstracted reading
  | some canonical =>
      exact plan.interpretFirstProgram keyType canonical
        (CanonicalLaws.synthesize?_safe synthesized) (environment := environment)
        (valueType := valueType) abstracted reading

@[trust_claim] theorem memReads_sound (plan : Plan.ReadPlan continuation) (keyType : Key key)
    (built : buildable plan.abstracted = true)
    {body : Code (key :: outer) .prob result} {environment : FirstOrderContext outer}
    {resultType : FirstOrder ty} (valueType : FirstOrder result)
    (source : FirstOrderInterpretation environment resultType
      (.bind (.mem keyType body) continuation))
    (target : FirstOrderInterpretation environment resultType
      (plan.rewrite keyType valueType.total body)) : target.kernel = source.kernel := by
  let abstracted := FirstOrderInterpretation.ofBuildable
    (Sites.context valueType environment (plan.count + 1)) resultType plan.abstracted built
  revert target
  unfold Plan.ReadPlan.rewrite
  cases synthesized : Canonical.synthesize? result with
  | none =>
      intro target
      exact plan.program_sound keyType body valueType abstracted source target
  | some canonical =>
      intro target
      exact plan.firstProgram_sound keyType canonical
        (CanonicalLaws.synthesize?_safe synthesized) body valueType abstracted source target

end RePPL.Inference.Memo.Reads
