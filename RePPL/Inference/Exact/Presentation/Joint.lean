module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Measurable.ValueEvidence
public import RePPL.Ch.Meaning.Measurable.Substitution
public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Ch.Meaning.Safe.Normalize
public import Probability.Measure.Kernel.Presentation
public import Probability.Measure.Kernel.Composition.Bind.Transport
public import Probability.Measure.Normalization
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# Joint presentations of Church programs

A derived presentation of a program is a joint program on a first-order trace
and a pure return value over the trace, such that the joint pushed forward
through the return is the program's law. `JointEvidence` is the
proof-relevant joint judgment: an inductive family in `Type`, so later folds
eliminate it and read the subpresentations a constructor keeps. `jointPlan`
builds it by one structural fold over `Phrase`, and `joint_pushforward` proves
that every evidence presents its program.
-/

namespace RePPL.Inference.Exact.Presentation.Joint

open Probability.Measure Probability.Measure.Real Probability.Real
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Meaning.Measurable.ValueEvidence RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.Measurable.Substitution RePPL.Ch.Syntax.FirstOrderDecision
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

/-! ### Syntax of the bind presentation -/

/-- Replace the continuation's bound value by the first return, read on the
first trace. -/
@[trust_claim] def headSubstitution {context : Ctx} {first firstTrace : Ty}
    (firstReturn : (context, firstTrace) ⊢ first) :
    RePPL.Ch.Syntax.Binding.Substitution (first :: context) (firstTrace :: context)
  | _, .head => firstReturn
  | _, .tail boundVar => .var (.tail boundVar)

/-- Read the first trace off a pair trace. -/
@[trust_claim] def firstProjection {context : Ctx} {firstTrace restTrace : Ty} :
    RePPL.Ch.Syntax.Binding.Substitution (firstTrace :: context)
      (.product firstTrace restTrace :: context)
  | _, .head => ch% trace ⊢ trace.1
  | _, .tail boundVar => .var (.tail boundVar)

/-- Read a pair trace: the first return on its first projection, and the
continuation's trace on its second. -/
@[trust_claim] def pairSubstitution {context : Ctx} {first firstTrace restTrace : Ty}
    (firstReturn : (context, firstTrace) ⊢ first) :
    RePPL.Ch.Syntax.Binding.Substitution (restTrace :: first :: context)
      (.product firstTrace restTrace :: context)
  | _, .head => ch% trace ⊢ trace.2
  | _, .tail .head => firstReturn.subst firstProjection
  | _, .tail (.tail boundVar) => .var (.tail boundVar)

/-- The pair of the two traces, under both trace binders. -/
@[trust_claim] def tracePair {context : Ctx} {firstTrace restTrace : Ty} :
    (context, firstTrace, restTrace) ⊢ firstTrace × restTrace :=
  ch% firstTraceValue, restTraceValue ⊢ (firstTraceValue, restTraceValue)

/-- The joint of `bind m n`: draw the first trace, then the continuation's
trace at the first return, and keep both. It matches on the continuation's
grade, so `Grade.join right .prob` reduces and no grade cast appears. -/
@[trust_claim] def bindJoint {context : Ctx} {first firstTrace restTrace : Ty} :
    {left right : Grade} →
      Code context left firstTrace →
      ((context, firstTrace) ⊢ first) →
      Code (first :: context) right restTrace →
      Code context (Grade.join left right) (ty% firstTrace × restTrace)
  | _, .prob, firstJoint, firstReturn, restJoint =>
      ch% do
        let firstTraceValue ← firstJoint
        let restTraceValue ← restJoint.subst (headSubstitution firstReturn)
        pure (firstTraceValue, restTraceValue)
  | _, .sfin, firstJoint, firstReturn, restJoint =>
      ch% do
        let firstTraceValue ← firstJoint
        let restTraceValue ← restJoint.subst (headSubstitution firstReturn)
        pure (firstTraceValue, restTraceValue)

/-- The return of `bind m n` on the pair trace. -/
@[trust_claim] def bindReturn {context : Ctx} {first ty firstTrace restTrace : Ty}
    (firstReturn : (context, firstTrace) ⊢ first) (restReturn : (context, first, restTrace) ⊢ ty) :
    (context, firstTrace × restTrace) ⊢ ty :=
  restReturn.subst (pairSubstitution firstReturn)

/-! ### Measurability of the bind presentation -/

section Substitutions

variable {context : Ctx} {first firstTrace restTrace : Ty} {environment : FirstOrderContext context}
  {firstType : FirstOrder first} {firstTraceType : FirstOrder firstTrace}
  {restTraceType : FirstOrder restTrace}

/-- A projection of a first-order pair variable is pure. -/
@[trust_claim] theorem projection_pure (firstTraceType : FirstOrder firstTrace)
    (restTraceType : FirstOrder restTrace) :
    (firstTrace.total && (restTrace.total && (ty% firstTrace × restTrace).total)) = true := by
  simp [Ty.total, firstTraceType.total, restTraceType.total]

@[trust_claim] theorem headSubstitution_measurable {firstReturn : (context, firstTrace) ⊢ first}
    (evidence : ValueEvidence (FirstOrderContext.cons firstTraceType environment) firstType
      firstReturn) :
    MeasurableSubstitution (FirstOrderContext.cons firstType environment)
      (FirstOrderContext.cons firstTraceType environment) (headSubstitution firstReturn) where
  pure := fun boundVar => by
    cases boundVar with
    | head => exact evidence.pure
    | tail boundVar => exact (environment.lookup boundVar).total
  measurable := fun boundVar => by
    cases boundVar with
    | head => exact evidence.measurable
    | tail boundVar =>
        exact ValueMeasurable.var (FirstOrderContext.cons firstTraceType environment)
          (.tail boundVar)

@[trust_claim] theorem firstProjection_measurable :
    MeasurableSubstitution (FirstOrderContext.cons firstTraceType environment)
      (FirstOrderContext.cons (FirstOrder.product firstTraceType restTraceType) environment)
      (firstProjection (restTrace := restTrace)) where
  pure := fun boundVar => by
    cases boundVar with
    | head => exact projection_pure firstTraceType restTraceType
    | tail boundVar => exact (environment.lookup boundVar).total
  measurable := fun boundVar => by
    cases boundVar with
    | head =>
        exact ValueMeasurable.fst (leftType := firstTraceType) (rightType := restTraceType)
          (ValueMeasurable.var
            (FirstOrderContext.cons (FirstOrder.product firstTraceType restTraceType) environment)
            .head)
    | tail boundVar =>
        exact ValueMeasurable.var
          (FirstOrderContext.cons (FirstOrder.product firstTraceType restTraceType) environment)
          (.tail boundVar)

@[trust_claim] theorem pairSubstitution_measurable {firstReturn : (context, firstTrace) ⊢ first}
    (evidence : ValueEvidence (FirstOrderContext.cons firstTraceType environment) firstType
      firstReturn) :
    MeasurableSubstitution
      (FirstOrderContext.cons restTraceType (FirstOrderContext.cons firstType environment))
      (FirstOrderContext.cons (FirstOrder.product firstTraceType restTraceType) environment)
      (pairSubstitution firstReturn) where
  pure := fun boundVar => by
    cases boundVar with
    | head => exact projection_pure firstTraceType restTraceType
    | tail boundVar =>
        cases boundVar with
        | head =>
            exact subst_pure evidence.pure firstProjection
              (firstProjection_measurable (environment := environment)
                (firstTraceType := firstTraceType) (restTraceType := restTraceType)).pure
        | tail boundVar => exact (environment.lookup boundVar).total
  measurable := fun boundVar => by
    cases boundVar with
    | head =>
        exact ValueMeasurable.snd (leftType := firstTraceType) (rightType := restTraceType)
          (ValueMeasurable.var
            (FirstOrderContext.cons (FirstOrder.product firstTraceType restTraceType) environment)
            .head)
    | tail boundVar =>
        cases boundVar with
        | head =>
            exact ValueMeasurable.subst evidence.measurable firstProjection
              (firstProjection_measurable (environment := environment)
                (firstTraceType := firstTraceType) (restTraceType := restTraceType)).pure
              (firstProjection_measurable (environment := environment)
                (firstTraceType := firstTraceType) (restTraceType := restTraceType)).measurable
        | tail boundVar =>
            exact ValueMeasurable.var
              (FirstOrderContext.cons (FirstOrder.product firstTraceType restTraceType) environment)
              (.tail boundVar)

@[trust_claim] theorem tracePair_measurable :
    ValueMeasurable
      (FirstOrderContext.cons restTraceType (FirstOrderContext.cons firstTraceType environment))
      (FirstOrder.product firstTraceType restTraceType) tracePair
      (FirstOrder.product firstTraceType restTraceType).total :=
  ValueMeasurable.pair
    (ValueMeasurable.var
      (FirstOrderContext.cons restTraceType (FirstOrderContext.cons firstTraceType environment))
      (.tail .head))
    (ValueMeasurable.var
      (FirstOrderContext.cons restTraceType (FirstOrderContext.cons firstTraceType environment))
      .head)

/-- The return of a bind presentation is measurable when both returns are. -/
@[trust_claim] noncomputable def bindReturnEvidence {ty : Ty} {result : FirstOrder ty}
    {firstReturn : (context, firstTrace) ⊢ first} {restReturn : (context, first, restTrace) ⊢ ty}
    (firstEvidence : ValueEvidence (FirstOrderContext.cons firstTraceType environment) firstType
      firstReturn)
    (restEvidence : ValueEvidence
      (FirstOrderContext.cons restTraceType (FirstOrderContext.cons firstType environment)) result
      restReturn) :
    ValueEvidence
      (FirstOrderContext.cons (FirstOrder.product firstTraceType restTraceType) environment) result
      (bindReturn firstReturn restReturn) :=
  ⟨subst_pure restEvidence.pure (pairSubstitution firstReturn)
      (pairSubstitution_measurable (environment := environment) (firstType := firstType)
        (firstTraceType := firstTraceType) (restTraceType := restTraceType) firstEvidence).pure,
    ValueMeasurable.subst
      (targetEnvironment := FirstOrderContext.cons (FirstOrder.product firstTraceType restTraceType)
        environment)
      restEvidence.measurable (pairSubstitution firstReturn)
      (pairSubstitution_measurable (environment := environment) (firstType := firstType)
        (firstTraceType := firstTraceType) (restTraceType := restTraceType) firstEvidence).pure
      (pairSubstitution_measurable (environment := environment) (firstType := firstType)
        (firstTraceType := firstTraceType) (restTraceType := restTraceType)
        firstEvidence).measurable⟩

end Substitutions

/-! ### Evidence -/

/-- Every source input is normalizable, which is what promoting `normalizeOk` asks.
The joint of a promoted `normalizeOk` keeps total mass, so this moves to the joint. -/
@[trust_claim] def NormalizableEverywhere {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {source : context ⊢ Measure ty}
    (interpretation : FirstOrderInterpretation environment result source) : Prop :=
  ∀ input, Measure.IsNormalizable ((interpretation).kernel input)

/-- The proof-relevant joint judgment. `program` is presented by `joint` on the
trace type with return `ret`. Leaves carry their measurability evidence, a
promoted `normalizeOk` its source's interpretation and normalizability, and a cut an
interpretation. -/
@[trust_claim] inductive JointEvidence : {context : Ctx} → FirstOrderContext context →
    {grade : Grade} → {ty trace : Ty} → FirstOrder ty → FirstOrder trace →
    Code context grade ty → Code context grade trace → ((context, trace) ⊢ ty) → Type
  | ret {context : Ctx} {environment : FirstOrderContext context} {ty : Ty}
      {result : FirstOrder ty} (value : context ⊢ ty)
      (evidence : ValueEvidence environment result value) :
      JointEvidence environment result FirstOrder.unit (.ret value) (.ret .unit)
        (value.rename (Renaming.weaken (ty% Unit)))
  | uniform {context : Ctx} {environment : FirstOrderContext context} :
      JointEvidence environment (FirstOrder.real .unitInterval) (FirstOrder.real .unitInterval)
        (.prim .uniform .argsNil) (.prim .uniform .argsNil) (.var .head)
  | lift {context : Ctx} {environment : FirstOrderContext context} {ty trace : Ty}
      {result : FirstOrder ty} {traceType : FirstOrder trace}
      {source : context ⊢ Prob ty} {joint : context ⊢ Prob trace}
      {ret : (context, trace) ⊢ ty}
      (inner : JointEvidence environment result traceType source joint ret) :
      JointEvidence environment result traceType (.lift source) (.lift joint) ret
  | score {context : Ctx} {environment : FirstOrderContext context} (weight : context ⊢ ℝ≥0)
      (evidence : ValueEvidence environment (FirstOrder.real .nonneg) weight) :
      JointEvidence environment FirstOrder.unit FirstOrder.unit (.score weight) (.score weight)
        .unit
  | bind {context : Ctx} {environment : FirstOrderContext context}
      {first ty firstTrace restTrace : Ty} {left right : Grade}
      {firstType : FirstOrder first} {result : FirstOrder ty}
      {firstTraceType : FirstOrder firstTrace} {restTraceType : FirstOrder restTrace}
      {source : Code context left first} {continuation : Code (first :: context) right ty}
      {firstJoint : Code context left firstTrace} {firstReturn : (context, firstTrace) ⊢ first}
      {restJoint : Code (first :: context) right restTrace}
      {restReturn : (context, first, restTrace) ⊢ ty}
      (sourceEvidence :
        JointEvidence environment firstType firstTraceType source firstJoint firstReturn)
      (restEvidence : JointEvidence (FirstOrderContext.cons firstType environment) result
        restTraceType continuation restJoint restReturn) :
      JointEvidence environment result (FirstOrder.product firstTraceType restTraceType)
        (.bind source continuation) (bindJoint firstJoint firstReturn restJoint)
        (bindReturn firstReturn restReturn)
  | promoteNormalizeOk {context : Ctx} {environment : FirstOrderContext context} {ty trace : Ty}
      {result : FirstOrder ty} {traceType : FirstOrder trace}
      {source : context ⊢ Measure ty} {joint : context ⊢ Measure trace}
      {ret : (context, trace) ⊢ ty}
      (inner : JointEvidence environment result traceType source joint ret)
      (sourceInterpretation : FirstOrderInterpretation environment result source)
      (normalizable : NormalizableEverywhere sourceInterpretation) :
      JointEvidence environment result traceType (.promote (Code.normalizeOk source)) (.promote (Code.normalizeOk joint)) ret
  | cut {context : Ctx} {environment : FirstOrderContext context} {grade : Grade} {ty : Ty}
      {result : FirstOrder ty} {program : Code context grade ty}
      (interpretation : FirstOrderInterpretation environment result program) :
      JointEvidence environment result result program program (.var .head)

namespace JointEvidence

/-- The return's measurability, built from the evidence. -/
@[trust_claim] noncomputable def retEvidence {context : Ctx}
    {environment : FirstOrderContext context} {grade : Grade} {ty trace : Ty}
    {result : FirstOrder ty} {traceType : FirstOrder trace} {program : Code context grade ty}
    {joint : Code context grade trace} {ret : (context, trace) ⊢ ty} :
    JointEvidence environment result traceType program joint ret →
      ValueEvidence (FirstOrderContext.cons traceType environment) result ret
  | .ret (environment := environment) value evidence =>
      ⟨(value.admitted_rename (Renaming.weaken .unit)).trans evidence.pure,
        ValueMeasurable.rename evidence.measurable
          (FirstOrderContext.cons FirstOrder.unit environment) (Renaming.weaken .unit)⟩
  | .uniform (environment := environment) =>
      ⟨(FirstOrder.real .unitInterval).total,
        ValueMeasurable.var (FirstOrderContext.cons (FirstOrder.real .unitInterval) environment)
          .head⟩
  | .lift inner => inner.retEvidence
  | .score (environment := environment) _ _ =>
      ⟨rfl, ValueMeasurable.unit (FirstOrderContext.cons FirstOrder.unit environment)⟩
  | .bind (environment := environment) (firstType := firstType)
      (firstTraceType := firstTraceType) (restTraceType := restTraceType)
      sourceEvidence restEvidence =>
      bindReturnEvidence (environment := environment) (firstType := firstType)
        (firstTraceType := firstTraceType) (restTraceType := restTraceType)
        sourceEvidence.retEvidence restEvidence.retEvidence
  | .promoteNormalizeOk inner _ _ => inner.retEvidence
  | .cut (environment := environment) (result := result) _ =>
      ⟨result.total, ValueMeasurable.var (FirstOrderContext.cons result environment) .head⟩

/-- The interpretation of the presented program that the evidence determines.
It is the forgetful soundness of the joint judgment. -/
@[trust_claim] theorem sourceInterpretation {context : Ctx}
    {environment : FirstOrderContext context} {grade : Grade} {ty trace : Ty}
    {result : FirstOrder ty} {traceType : FirstOrder trace} {program : Code context grade ty}
    {joint : Code context grade trace} {ret : (context, trace) ⊢ ty} :
    JointEvidence environment result traceType program joint ret →
      FirstOrderInterpretation environment result program
  | .ret value evidence => FirstOrderInterpretation.ret (value := value) evidence.pure
  | .uniform (environment := environment) => FirstOrderInterpretation.uniform (e := environment)
  | .lift inner => FirstOrderInterpretation.lift inner.sourceInterpretation
  | .score weight evidence => FirstOrderInterpretation.score (weight := weight) evidence.pure
  | .bind sourceEvidence restEvidence =>
      FirstOrderInterpretation.bind sourceEvidence.sourceInterpretation
        restEvidence.sourceInterpretation
  | .promoteNormalizeOk _ sourceInterpretation normalizable =>
      FirstOrderInterpretation.promoteNormalizeOk sourceInterpretation normalizable
  | .cut interpretation => interpretation

end JointEvidence

/-! ### The kernel presentation it certifies -/

/-- The kernel-layer return of a Church return: evaluate the value on the
trace and the environment. The two first-order proofs are explicit because
unification never assigns a proof. -/
@[trust_claim] noncomputable def returnMap {context : Ctx} {ty trace : Ty}
    (environment : FirstOrderContext context) (traceType : FirstOrder trace)
    {result : FirstOrder ty} {ret : (context, trace) ⊢ ty}
    (evidence : ValueEvidence (FirstOrderContext.cons traceType environment) result ret) :
    Env base context × trace.denote base → ty.denote base :=
  fun pair => ret.eval base evidence.pure (pair.2, pair.1)

@[trust_claim] theorem returnMap_measurable {context : Ctx} {ty trace : Ty}
    (environment : FirstOrderContext context) (traceType : FirstOrder trace)
    {result : FirstOrder ty} {ret : (context, trace) ⊢ ty}
    (evidence : ValueEvidence (FirstOrderContext.cons traceType environment) result ret) :
    MeasurableMap (Space.product environment.space traceType.space) result.space
      (returnMap environment traceType evidence) :=
  MeasurableMap.comp evidence.measurable (Space.swap_measurable environment.space traceType.space)

/-! ### Evaluation of the bind presentation -/

section Evaluation

variable {context : Ctx} {first firstTrace restTrace : Ty}

@[trust_claim] theorem eval_weaken {ty bound : Ty} (value : context ⊢ ty) (pure : Pure value)
    (renamedPure : Pure (value.rename (Renaming.weaken bound))) (point : bound.denote base)
    (environment : Env base context) :
    (value.rename (Renaming.weaken bound)).eval base renamedPure (point, environment) =
      value.eval base pure environment := by
  have renamed := congrFun (Phrase.eval_rename base value (Renaming.weaken bound) renamedPure)
    (point, environment)
  have tail : Renaming.eval base (Renaming.weaken bound) (point, environment) = environment :=
    Renaming.eval_tail base point environment
  simp only [JDen.comap, tail] at renamed
  exact renamed

@[trust_claim] theorem headSubstitution_eval (firstReturn : (context, firstTrace) ⊢ first)
    (images : ∀ {ty : Ty} (boundVar : Var (first :: context) ty),
      Pure (headSubstitution firstReturn boundVar))
    (point : firstTrace.denote base) (environment : Env base context) :
    RePPL.Ch.Syntax.Binding.Substitution.eval base (headSubstitution firstReturn) images
        (point, environment) =
      (firstReturn.eval base (images .head) (point, environment), environment) := by
  apply Env.ext
  intro ty boundVar
  simp only [RePPL.Ch.Syntax.Binding.Substitution.eval, Var.get_tabulate]
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      change Phrase.eval base (.var (.tail boundVar)) _ _ = _
      simp only [phrase_eval, Var.get]

@[trust_claim] theorem firstProjection_eval
    (images : ∀ {ty : Ty} (boundVar : Var (firstTrace :: context) ty),
      Pure (firstProjection (restTrace := restTrace) boundVar))
    (point : firstTrace.denote base) (rest : restTrace.denote base)
    (environment : Env base context) :
    RePPL.Ch.Syntax.Binding.Substitution.eval base firstProjection images
        ((point, rest), environment) = (point, environment) := by
  apply Env.ext
  intro ty boundVar
  simp only [RePPL.Ch.Syntax.Binding.Substitution.eval, Var.get_tabulate]
  cases boundVar with
  | head =>
      change Phrase.eval base (.projectFirst (.var .head)) _ _ = _
      simp only [phrase_eval, Var.get]
  | tail boundVar =>
      change Phrase.eval base (.var (.tail boundVar)) _ _ = _
      simp only [phrase_eval, Var.get]

@[trust_claim] theorem pairSubstitution_eval (firstReturn : (context, firstTrace) ⊢ first)
    (firstPure : Pure firstReturn)
    (projections : ∀ {ty : Ty} (boundVar : Var (firstTrace :: context) ty),
      Pure (firstProjection (restTrace := restTrace) boundVar))
    (images : ∀ {ty : Ty} (boundVar : Var (restTrace :: first :: context) ty),
      Pure (pairSubstitution firstReturn boundVar))
    (point : firstTrace.denote base) (rest : restTrace.denote base)
    (environment : Env base context) :
    RePPL.Ch.Syntax.Binding.Substitution.eval base (pairSubstitution firstReturn) images
        ((point, rest), environment) =
      (rest, firstReturn.eval base firstPure (point, environment), environment) := by
  apply Env.ext
  intro ty boundVar
  simp only [RePPL.Ch.Syntax.Binding.Substitution.eval, Var.get_tabulate]
  cases boundVar with
  | head =>
      change Phrase.eval base (.projectSecond (.var .head)) _ _ = _
      simp only [phrase_eval, Var.get]
  | tail boundVar =>
      cases boundVar with
      | head =>
          exact (eval_subst_pure firstPure firstProjection projections _ _).trans (congrArg
            (firstReturn.eval base firstPure)
            (firstProjection_eval projections point rest environment))
      | tail boundVar =>
          change Phrase.eval base (.var (.tail boundVar)) _ _ = _
          simp only [phrase_eval, Var.get]

end Evaluation

/-! ### Measure identities -/

@[trust_claim] theorem map_congr_fun {α β : Type} {source : Space α} {target : Space β}
    (measure : Measure source) {left right : α → β} (same : ∀ point, left point = right point)
    (leftMeasurable : MeasurableMap source target left)
    (rightMeasurable : MeasurableMap source target right) :
    measure.map left leftMeasurable = measure.map right rightMeasurable := by
  have equal : left = right := funext same
  subst equal
  rfl

@[trust_claim] theorem normalize_congr {α : Type} {space : Space α} {left right : Measure space}
    (same : left = right) (leftDefined : Measure.IsNormalizable left)
    (rightDefined : Measure.IsNormalizable right) :
    Measure.normalize left leftDefined = Measure.normalize right rightDefined := by
  subst same
  rfl

/-- A pushforward keeps total mass, so a measure is normalizable when its
pushforward is. -/
@[trust_claim] theorem normalizable_of_map {α β : Type} {source : Space α} {target : Space β}
    (measure : Measure source) (function : α → β)
    (measurable : MeasurableMap source target function)
    (defined : Measure.IsNormalizable (measure.map function measurable)) :
    Measure.IsNormalizable measure := by
  have mass : measure Set.univ = (measure.map function measurable) Set.univ := by
    rw [Measure.map_apply _ _ _ target.univ, Set.preimage_univ]
  exact ⟨⟨by rw [mass]; exact defined.finite.univ_finite⟩, by rw [mass]; exact defined.nonzero⟩

/-- A returned value denotes the Dirac measure at its value. -/
@[trust_claim] theorem interpretation_ret_apply {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty} (value : context ⊢ ty)
    {pure : Pure value} (_measurable : ValueMeasurable environment result value pure)
    (input : Env base context) :
    (FirstOrderInterpretation.ret (e := environment) (o := result) (value := value) pure).kernel
        input = Measure.dirac result.space (value.eval base pure input) :=
  FirstOrderInterpretation.kernel_ret_eval pure _ input

/-! ### Soundness of the bind presentation -/

/-- The first return read at one input, as a map into the continuation's
environment. -/
@[trust_claim] theorem firstReturn_section_measurable {context : Ctx} {first firstTrace : Ty}
    (environment : FirstOrderContext context) (firstType : FirstOrder first)
    (firstTraceType : FirstOrder firstTrace) {firstReturn : (context, firstTrace) ⊢ first}
    (firstEvidence : ValueEvidence (FirstOrderContext.cons firstTraceType environment) firstType
      firstReturn)
    (input : Env base context) :
    MeasurableMap firstTraceType.space (FirstOrderContext.cons firstType environment).space
      (fun point => (returnMap environment firstTraceType firstEvidence (input, point), input)) :=
  Space.pair_measurable
    (Kernel.section_measurable (returnMap_measurable environment firstTraceType firstEvidence)
      input)
    (MeasurableMap.constant _ _ input)

/-! ### Law-side readings of the bind presentation -/

section JointReadings

variable {context : Ctx} {first firstTrace restTrace : Ty} {environment : FirstOrderContext context}
  {firstType : FirstOrder first} {firstTraceType : FirstOrder firstTrace}
  {restTraceType : FirstOrder restTrace}

/-- The substituted head is the actual safe return; outer variables stay variables. -/
@[trust_claim] theorem headSubstitution_safe {context : Ctx} {first firstTrace : Ty}
    {ret : (context, firstTrace) ⊢ first} (safe : Meaning.Safe ret Set.univ) :
    ∀ {ty : Ty} (v : Var (first :: context) ty),
      Meaning.Safe (headSubstitution ret v) Set.univ := by
  intro ty v
  cases v with
  | head => exact safe
  | tail boundVar => exact Meaning.Safe.var (.tail boundVar)

/-- The pair of the two traces returned is safe everywhere. -/
private theorem tracePair_safe {context : Ctx} {firstTrace restTrace : Ty} :
    Meaning.Safe
      (Code.ret
        (tracePair (context := context) (firstTrace := firstTrace) (restTrace := restTrace)))
      Set.univ :=
  Meaning.Safe.ret (Meaning.Safe.pair (Meaning.Safe.var _) (Meaning.Safe.var _))

/-- The existing joint syntax is safe using its actual child readings and return. -/
@[trust_claim] theorem bindJointInterpretation {left right : Grade}
    {firstJoint : Code context left firstTrace} {firstReturn : (context, firstTrace) ⊢ first}
    {restJoint : Code (first :: context) right restTrace}
    (firstMeaning : FirstOrderInterpretation environment firstTraceType firstJoint)
    (firstSafe : Meaning.Safe firstReturn Set.univ)
    (restMeaning : FirstOrderInterpretation (FirstOrderContext.cons firstType environment)
      restTraceType restJoint) :
    FirstOrderInterpretation environment (FirstOrder.product firstTraceType restTraceType)
      (bindJoint firstJoint firstReturn restJoint) := by
  cases right <;>
    exact firstMeaning.bind
      ((restMeaning.subst (FirstOrderContext.cons firstTraceType environment)
          (headSubstitution firstReturn) (headSubstitution_safe firstSafe)).bind
        (⟨tracePair_safe⟩ : FirstOrderInterpretation
          (FirstOrderContext.cons restTraceType (FirstOrderContext.cons firstTraceType environment))
          (FirstOrder.product firstTraceType restTraceType) (.ret tracePair)))

/-- Safe joint composition draws both traces at the same captured environment. -/
@[trust_claim] theorem bindJointInterpretation_apply {left right : Grade}
    {firstJoint : Code context left firstTrace} {firstReturn : (context, firstTrace) ⊢ first}
    {restJoint : Code (first :: context) right restTrace}
    (firstMeaning : FirstOrderInterpretation environment firstTraceType firstJoint)
    (firstEvidence : ValueEvidence (FirstOrderContext.cons firstTraceType environment) firstType
      firstReturn)
    (firstSafe : Meaning.Safe firstReturn Set.univ)
    (restMeaning : FirstOrderInterpretation (FirstOrderContext.cons firstType environment)
      restTraceType restJoint)
    (input : Env base context) :
    (RePPL.Inference.Exact.Presentation.Joint.bindJointInterpretation (environment := environment)
          (firstType := firstType) (firstTraceType := firstTraceType)
          (restTraceType := restTraceType) firstMeaning firstSafe restMeaning).kernel
        input =
      (firstMeaning.kernel input).bind (Kernel.attach
        (restMeaning.kernel.precomp _
          (firstReturn_section_measurable environment firstType firstTraceType firstEvidence input))
        (restMeaning.kernel_isSFinite.precomp _
          (firstReturn_section_measurable environment firstType firstTraceType firstEvidence
            input))) := by
  have images : ∀ {ty : Ty} (v : Var (first :: context) ty),
      Meaning.Safe (headSubstitution firstReturn v) Set.univ := headSubstitution_safe firstSafe
  have pure : ∀ {ty : Ty} (v : Var (first :: context) ty), Pure (headSubstitution firstReturn v) :=
    (headSubstitution_measurable (environment := environment) (firstType := firstType)
      (firstTraceType := firstTraceType) firstEvidence).pure
  have pairPure : Pure
      (tracePair (context := context) (firstTrace := firstTrace) (restTrace := restTrace)) :=
    (FirstOrder.product firstTraceType restTraceType).total
  cases right
  all_goals
    let moved : FirstOrderInterpretation
        (FirstOrderContext.cons firstTraceType environment) restTraceType
        (restJoint.subst (headSubstitution firstReturn)) :=
      restMeaning.subst (FirstOrderContext.cons firstTraceType environment)
        (headSubstitution firstReturn) images
    let returned : FirstOrderInterpretation
        (FirstOrderContext.cons restTraceType
          (FirstOrderContext.cons firstTraceType environment))
        (FirstOrder.product firstTraceType restTraceType) (.ret tracePair) :=
      ⟨tracePair_safe⟩
    refine (FirstOrderInterpretation.kernel_bind
      (e := environment) (a := firstTraceType)
      (o := FirstOrder.product firstTraceType restTraceType) firstMeaning
      (moved.bind returned) input).trans
      (congrArg (Measure.bind (firstMeaning.kernel input)) (Kernel.ext fun point => ?_))
    rw [Kernel.precomp_apply, Kernel.attach_apply]
    refine (FirstOrderInterpretation.kernel_bind_ret
      (e := FirstOrderContext.cons firstTraceType environment)
      (o := FirstOrder.product firstTraceType restTraceType)
      (value := tracePair (context := context)
        (firstTrace := firstTrace) (restTrace := restTrace)) restTraceType
      pairPure (moved.bind returned) returned
      (point, input) (by
        simp only [tracePair, phrase_eval, Var.get]
        intro set measurable
        exact Kernel.pair_left_measurable (source := firstTraceType.space)
          (target := restTraceType.space) point measurable)).trans ?_
    rw [FirstOrderInterpretation.kernel_subst_apply
      (e := FirstOrderContext.cons firstType environment)
      (target := FirstOrderContext.cons firstTraceType environment) (o := restTraceType)
      moved restMeaning pure
      images (point, input), headSubstitution_eval firstReturn pure point input]
    simp only [tracePair, phrase_eval, Var.get] <;> rfl

/-- The bind presentation theorem at safe readings, owned with joint composition. -/
@[trust_claim] theorem presentation_bind_kernel {ty : Ty} {left right : Grade}
    {result : FirstOrder ty} {source : Code context left first}
    {continuation : Code (first :: context) right ty} {firstJoint : Code context left firstTrace}
    {firstReturn : (context, firstTrace) ⊢ first}
    {restJoint : Code (first :: context) right restTrace}
    {restReturn : (context, first, restTrace) ⊢ ty}
    (sourceMeaning : FirstOrderInterpretation environment firstType source)
    (continuationMeaning : FirstOrderInterpretation (FirstOrderContext.cons firstType environment)
      result continuation)
    (firstMeaning : FirstOrderInterpretation environment firstTraceType firstJoint)
    (restMeaning : FirstOrderInterpretation (FirstOrderContext.cons firstType environment)
      restTraceType restJoint)
    (firstEvidence : ValueEvidence (FirstOrderContext.cons firstTraceType environment) firstType
      firstReturn)
    (restEvidence : ValueEvidence
      (FirstOrderContext.cons restTraceType (FirstOrderContext.cons firstType environment)) result
      restReturn)
    (firstSafe : Meaning.Safe firstReturn Set.univ)
    (sourcePresents : Kernel.Presents sourceMeaning.kernel firstMeaning.kernel
      (returnMap environment firstTraceType firstEvidence)
      (returnMap_measurable environment firstTraceType firstEvidence))
    (restPresents : Kernel.Presents continuationMeaning.kernel restMeaning.kernel
      (returnMap (FirstOrderContext.cons firstType environment) restTraceType restEvidence)
      (returnMap_measurable (FirstOrderContext.cons firstType environment) restTraceType
        restEvidence)) :
    Kernel.Presents (sourceMeaning.bind continuationMeaning).kernel
      (RePPL.Inference.Exact.Presentation.Joint.bindJointInterpretation (environment := environment)
        (firstType := firstType) (firstTraceType := firstTraceType) (restTraceType := restTraceType)
        firstMeaning firstSafe restMeaning).kernel
      (returnMap environment (FirstOrder.product firstTraceType restTraceType)
        (RePPL.Inference.Exact.Presentation.Joint.bindReturnEvidence (environment := environment)
          (firstType := firstType) (firstTraceType := firstTraceType)
          (restTraceType := restTraceType) firstEvidence restEvidence))
      (returnMap_measurable environment (FirstOrder.product firstTraceType restTraceType)
        (RePPL.Inference.Exact.Presentation.Joint.bindReturnEvidence (environment := environment)
          (firstType := firstType) (firstTraceType := firstTraceType)
          (restTraceType := restTraceType) firstEvidence restEvidence)) := by
  intro input
  rw [RePPL.Inference.Exact.Presentation.Joint.bindJointInterpretation_apply
      (environment := environment) (firstType := firstType) (firstTraceType := firstTraceType)
      (restTraceType := restTraceType) firstMeaning firstEvidence firstSafe restMeaning input]
  refine (Measure.map_bind _ _ _
      (Kernel.section_measurable
        (returnMap_measurable environment (FirstOrder.product firstTraceType restTraceType)
          (RePPL.Inference.Exact.Presentation.Joint.bindReturnEvidence (environment := environment)
            (firstType := firstType) (firstTraceType := firstTraceType)
            (restTraceType := restTraceType) firstEvidence restEvidence))
        input)).trans
    ?_
  refine Eq.trans ?_
    (FirstOrderInterpretation.kernel_bind (e := environment) (a := firstType) (o := result)
      sourceMeaning continuationMeaning input).symm
  rw [← sourcePresents input, Measure.bind_map]
  refine congrArg (Measure.bind _) (Kernel.ext fun point => ?_)
  rw [Kernel.map_apply, Kernel.attach_apply]
  refine (Measure.map_comp _ _ _
      (Kernel.pair_left_measurable (source := firstTraceType.space) (target := restTraceType.space)
        point)
      (Kernel.section_measurable
        (returnMap_measurable environment (FirstOrder.product firstTraceType restTraceType)
          (RePPL.Inference.Exact.Presentation.Joint.bindReturnEvidence (environment := environment)
            (firstType := firstType) (firstTraceType := firstTraceType)
            (restTraceType := restTraceType) firstEvidence restEvidence))
        input)).trans
    ?_
  rw [Kernel.precomp_apply, Kernel.precomp_apply, Kernel.precomp_apply, ← restPresents]
  apply map_congr_fun
  · intro rest
    have substitution := pairSubstitution_measurable (environment := environment)
      (firstType := firstType) (firstTraceType := firstTraceType) (restTraceType := restTraceType)
      firstEvidence
    have projection := firstProjection_measurable (environment := environment)
      (firstTraceType := firstTraceType) (restTraceType := restTraceType)
    exact (eval_subst_pure restEvidence.pure (pairSubstitution firstReturn) substitution.pure _
        ((point, rest), input)).trans
      (congrArg (restReturn.eval base restEvidence.pure)
        (pairSubstitution_eval firstReturn firstEvidence.pure projection.pure substitution.pure
          point rest input))
  · exact Kernel.section_measurable
      (returnMap_measurable (FirstOrderContext.cons firstType environment) restTraceType
        restEvidence)
      _
  · exact Kernel.section_measurable (returnMap_measurable environment firstTraceType firstEvidence)
      input

end JointReadings

namespace JointEvidence

/-- The return of the evidence at the kernel layer. -/
@[trust_claim] noncomputable abbrev returnMap {context : Ctx}
    {environment : FirstOrderContext context} {grade : Grade} {ty trace : Ty}
    {result : FirstOrder ty} {traceType : FirstOrder trace} {program : Code context grade ty}
    {joint : Code context grade trace} {ret : (context, trace) ⊢ ty}
    (evidence : JointEvidence environment result traceType program joint ret) :
    Env base context × trace.denote base → ty.denote base :=
  Joint.returnMap environment traceType evidence.retEvidence

@[trust_claim] theorem returnMap_measurable {context : Ctx}
    {environment : FirstOrderContext context} {grade : Grade} {ty trace : Ty}
    {result : FirstOrder ty} {traceType : FirstOrder trace} {program : Code context grade ty}
    {joint : Code context grade trace} {ret : (context, trace) ⊢ ty}
    (evidence : JointEvidence environment result traceType program joint ret) :
    MeasurableMap (Space.product environment.space traceType.space) result.space
      evidence.returnMap :=
  Joint.returnMap_measurable environment traceType evidence.retEvidence

/-- The joint's interpretation together with the proof that it presents the
program. They are built in one recursion because a promoted `normalizeOk` joint needs its
inner joint's normalizability, which the inner presentation supplies. -/
@[trust_claim] noncomputable def certified {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty trace : Ty} {result : FirstOrder ty} {traceType : FirstOrder trace}
    {program : Code context grade ty} {joint : Code context grade trace}
    {ret : (context, trace) ⊢ ty} :
    (evidence : JointEvidence environment result traceType program joint ret) →
      {jointInterpretation : FirstOrderInterpretation environment traceType joint //
        Kernel.Presents (evidence.sourceInterpretation).kernel (jointInterpretation).kernel
          evidence.returnMap evidence.returnMap_measurable}
  | .ret (environment := environment) value evidence =>
      ⟨FirstOrderInterpretation.ret (value := .unit)
          (show ValueEvidence _ _ .unit from ⟨_, (ValueMeasurable.unit environment)⟩).pure,
        fun input => by
          change Measure.map ((FirstOrderInterpretation.ret (value := Val.unit) (show ValueEvidence _ _ Val.unit from ⟨_, (ValueMeasurable.unit environment)⟩).pure).kernel input)
            _ _ = (FirstOrderInterpretation.ret (e := environment) (o := result) (value := value) evidence.pure).kernel input
          rw [FirstOrderInterpretation.kernel_ret_eval rfl,
            FirstOrderInterpretation.kernel_ret_eval evidence.pure, Measure.map_dirac]
          · exact congrArg (Measure.dirac _)
              (eval_weaken (bound := .unit) value evidence.pure _ () input)
          · exact Kernel.section_measurable (JointEvidence.ret value evidence).returnMap_measurable
              input⟩
  | .uniform (environment := environment) =>
      ⟨FirstOrderInterpretation.uniform (e := environment), fun input => by
        simp only [JointEvidence.returnMap, Joint.returnMap, phrase_eval, Var.get]
        exact ((FirstOrderInterpretation.uniform (e := environment).kernel) input).map_id⟩
  | .lift inner =>
      ⟨FirstOrderInterpretation.lift (certified inner).1, by
        intro input
        simpa only [FirstOrderInterpretation.kernel_lift_apply, JointEvidence.returnMap,
          Joint.returnMap, JointEvidence.retEvidence] using (certified inner).2 input⟩
  | .score weight evidence =>
      ⟨FirstOrderInterpretation.score (weight := weight) evidence.pure,
        fun input =>
          ((FirstOrderInterpretation.score (e := environment) (weight := weight)
              evidence.pure).kernel
            input).map_id⟩
  | .bind (environment := environment) (firstType := firstType) (result := result)
      (firstTraceType := firstTraceType) (restTraceType := restTraceType)
      sourceEvidence restEvidence =>
      have firstSafe := Meaning.Safe.of_pure sourceEvidence.retEvidence.pure (region := Set.univ)
      ⟨bindJointInterpretation (environment := environment) (firstType := firstType)
          (firstTraceType := firstTraceType) (restTraceType := restTraceType)
          (certified sourceEvidence).1 firstSafe (certified restEvidence).1,
        presentation_bind_kernel sourceEvidence.sourceInterpretation
          restEvidence.sourceInterpretation (certified sourceEvidence).1 (certified restEvidence).1
          sourceEvidence.retEvidence restEvidence.retEvidence firstSafe (certified sourceEvidence).2
          (certified restEvidence).2⟩
  | .promoteNormalizeOk (environment := environment) (result := result) (traceType := traceType)
      inner sourceInterpretation normalizable =>
      let inside := certified inner
      have same : ∀ input,
          (inner.sourceInterpretation).kernel input =
            (sourceInterpretation).kernel input := fun _ => rfl
      have jointNormalizable : ∀ input,
          Measure.IsNormalizable ((inside.1).kernel input) := fun input =>
            normalizable_of_map _ _ (Kernel.section_measurable inner.returnMap_measurable input)
              (((inside.2 input).trans (same input)) ▸ normalizable input)
      ⟨FirstOrderInterpretation.promoteNormalizeOk inside.1 jointNormalizable, fun input => by
        have measurable : MeasurableMap traceType.space result.space fun point =>
          (JointEvidence.promoteNormalizeOk inner sourceInterpretation normalizable).returnMap
            (input, point) :=
          Kernel.section_measurable
            (JointEvidence.promoteNormalizeOk inner sourceInterpretation
              normalizable).returnMap_measurable
            input
        refine (congrArg (fun measure => Measure.map measure _ measurable)
            (FirstOrderInterpretation.kernel_promoteNormalizeOk_apply _ inside.1 input
              (jointNormalizable input))).trans
          ?_
        refine (Measure.normalize_map _ (jointNormalizable input) _ measurable).symm.trans ?_
        refine Eq.trans ?_
          (FirstOrderInterpretation.kernel_promoteNormalizeOk_apply _ sourceInterpretation input
            (normalizable input)).symm
        exact normalize_congr ((inside.2 input).trans (same input)) _ _⟩
  | .cut interpretation =>
      ⟨interpretation, fun input => by
        simp only [JointEvidence.returnMap, Joint.returnMap, phrase_eval, Var.get]
        exact ((interpretation).kernel input).map_id⟩

/-- The joint's interpretation, built from the evidence. -/
@[trust_claim] theorem jointInterpretation {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty trace : Ty} {result : FirstOrder ty} {traceType : FirstOrder trace}
    {program : Code context grade ty} {joint : Code context grade trace}
    {ret : (context, trace) ⊢ ty}
    (evidence : JointEvidence environment result traceType program joint ret) :
    FirstOrderInterpretation environment traceType joint :=
  evidence.certified.1

end JointEvidence

/-- Every joint evidence presents its program under any interpretation of it:
the return pushes the joint forward to the program's kernel at every input. -/
@[trust_claim] theorem joint_pushforward {context : Ctx} {grade : Grade} {ty trace : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {traceType : FirstOrder trace} {program : Code context grade ty}
    {joint : Code context grade trace} {ret : (context, trace) ⊢ ty}
    (evidence : JointEvidence environment result traceType program joint ret)
    (interpretation : FirstOrderInterpretation environment result program) :
    Kernel.Presents (interpretation).kernel (evidence.jointInterpretation).kernel evidence.returnMap
      evidence.returnMap_measurable := by
  intro input
  exact evidence.certified.2 input

/-- The forgetful soundness of the joint judgment: evidence yields an
interpretation of its program. -/
@[trust_claim] theorem joint_interpretation {context : Ctx} {grade : Grade} {ty trace : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {traceType : FirstOrder trace} {program : Code context grade ty}
    {joint : Code context grade trace} {ret : (context, trace) ⊢ ty}
    (evidence : JointEvidence environment result traceType program joint ret) :
    Nonempty (FirstOrderInterpretation environment result program) :=
  ⟨evidence.sourceInterpretation⟩

/-! ### The fold -/

/-- A presentation of one program: its trace type, joint, return and evidence. -/
@[trust_claim] structure ChurchPresentation {context : Ctx} {grade : Grade} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (program : Code context grade ty) : Type where
  trace : Ty
  traceType : FirstOrder trace
  joint : Code context grade trace
  ret : (context, trace) ⊢ ty
  evidence : JointEvidence environment result traceType program joint ret

/-- The identity presentation of an interpreted program. -/
@[trust_claim] def ChurchPresentation.cut {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {program : Code context grade ty}
    (interpretation : FirstOrderInterpretation environment result program) :
    ChurchPresentation environment result program :=
  ⟨ty, result, program, .var .head, .cut interpretation⟩

/-- Which nodes expand and which are cut. It is data that derive chooses. -/
@[trust_claim] structure JointPolicy where
  cut : {context : Ctx} → {grade : Grade} → {ty : Ty} → Code context grade ty → Bool

/-- Expand every node that has a joint rule. -/
@[trust_claim] def JointPolicy.expandAll : JointPolicy := ⟨fun _ => false⟩

/-- Cut at the root: the identity presentation of the whole program. -/
@[trust_claim] def JointPolicy.cutAll : JointPolicy := ⟨fun _ => true⟩

/-- What one step of `jointPlan` delivers: a presentation plan at a computation. -/
@[trust_claim] def JointMotive {context : Ctx} :
    {judgment : Judgment} → Phrase context judgment → Type 1
  | .code _ ty, program =>
      (environment : FirstOrderContext context) →
        (result : FirstOrder ty) →
        Refinement.{1, 1} (ChurchPresentation environment result program)
  | .val _, _ => PUnit.{2}
  | .args _, _ => PUnit.{2}

/-- Cut a node: its presentation is the identity, and its premise is exactly
what `Safe.build?` asks for its safety everywhere. -/
@[trust_claim] noncomputable def cutPlan {context : Ctx} {grade : Grade} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (program : Code context grade ty) :
    Refinement.{1, 1} (ChurchPresentation environment result program) :=
  (Meaning.Safe.build? program Set.univ).map fun safe =>
    ChurchPresentation.cut (⟨safe⟩ : FirstOrderInterpretation environment result program)

/-- Cut where the policy says so, and expand otherwise. -/
@[trust_claim] noncomputable def JointPolicy.guard (policy : JointPolicy) {context : Ctx}
    {grade : Grade} {ty : Ty} (environment : FirstOrderContext context) (result : FirstOrder ty)
    (program : Code context grade ty)
    (expand : Refinement.{1, 1} (ChurchPresentation environment result program)) :
    Refinement.{1, 1} (ChurchPresentation environment result program) :=
  if policy.cut program then cutPlan environment result program else expand

mutual

/-- The presentation fold. One structural recursion over `Phrase`. Nodes the
policy cuts, and nodes with no joint rule, are cut through `Safe.build?`, so the
residual premises are the leaves `Safe.build?` asks for, the normalizability of
each expanded promoted `normalizeOk`, and one interpretation premise per cut. -/
@[trust_claim] noncomputable def jointPlan (policy : JointPolicy) :
    {context : Ctx} →
      {judgment : Judgment} →
      (phrase : Phrase context judgment) →
      JointMotive phrase
  | _, _, .ret value =>
      fun environment result =>
        policy.guard environment result _ <|
          (ValueEvidence.build? environment result value).map fun evidence =>
            ⟨.unit, FirstOrder.unit, _, _, .ret value evidence⟩
  | _, _, .prim .uniform .argsNil =>
      fun environment result =>
        policy.guard environment result _ <|
          Refinement.solved ⟨.real .unitInterval, (FirstOrder.real .unitInterval), _, _, .uniform⟩
  | _, _, .lift source =>
      fun environment result =>
        policy.guard environment result _ <|
          (jointPlan policy source environment result).map fun inner =>
            ⟨inner.trace, inner.traceType, .lift inner.joint, inner.ret, .lift inner.evidence⟩
  | _, _, .score weight =>
      fun environment result =>
        policy.guard environment result _ <|
          (ValueEvidence.build? environment (FirstOrder.real .nonneg) weight).map fun evidence =>
            ⟨.unit, FirstOrder.unit, _, _, .score weight evidence⟩
  | _, _, .bind (first := first) source continuation =>
      fun environment result =>
        policy.guard environment result _ <|
          match firstOrder? first with
          | some firstType =>
              Build.pairWith
                (fun (sourcePresentation : ChurchPresentation environment firstType.down
                  source) (restPresentation : ChurchPresentation
                    (FirstOrderContext.cons firstType.down environment) result continuation) =>
                      ⟨.product sourcePresentation.trace restPresentation.trace,
                        FirstOrder.product sourcePresentation.traceType restPresentation.traceType,
                        _, _, .bind sourcePresentation.evidence restPresentation.evidence⟩)
                (jointPlan policy source environment firstType.down)
                (jointPlan policy continuation (FirstOrderContext.cons firstType.down environment)
                  result)
          | none => cutPlan environment result _
  | _, _, .promote body => promotedJointPlan policy body rfl
  | _, .code _ _, program => fun environment result => cutPlan environment result program
  | _, .val _, _ => PUnit.unit
  | _, .args _, _ => PUnit.unit
termination_by structural _ _ phrase => phrase

/-- A promoted body's presentation plan. The body's judgment stays a variable,
so that matching a bind meets its joined grade as an equation on a variable (as
`recognizePromoteAt` does) and the recursion stays structural on `Phrase`. A
promoted `normalizeOk` expands through its inner program, and every other
promoted body is cut. -/
@[trust_claim] noncomputable def promotedJointPlan (policy : JointPolicy) {context : Ctx}
    {ty : Ty} :
    {judgment : Judgment} →
      (body : Phrase context judgment) →
      (code : judgment = .code .sfin ty) →
      (environment : FirstOrderContext context) →
      (result : FirstOrder ty) →
      Refinement.{1, 1} (ChurchPresentation environment result
        (.promote (cast (congrArg (Phrase context) code) body)))
  | _, .bind (left := .prob) (right := .sfin) (.normalizeTotal source)
      (.sumCases (.var .head) (.lift (.force (.var .head))) .fail), rfl =>
      fun environment result =>
        policy.guard environment result _ <|
          Refinement.dependent
            (PLift (∀ interpretation : FirstOrderInterpretation environment result source,
              NormalizableEverywhere interpretation))
            fun normalizable =>
              (jointPlan policy source environment result).map fun inner =>
                ⟨inner.trace, inner.traceType, .promote (Code.normalizeOk inner.joint), inner.ret,
                  .promoteNormalizeOk inner.evidence inner.evidence.sourceInterpretation
                    (normalizable.down inner.evidence.sourceInterpretation)⟩
  | _, _, _code => fun environment result => cutPlan environment result _
termination_by structural _ body => body

end

/-! ### Presentations composed from genuine safe readings -/

@[trust_claim] theorem firstProjection_safe {context : Ctx} {firstTrace restTrace : Ty} :
    ∀ {ty : Ty} (v : Var (firstTrace :: context) ty),
      Meaning.Safe (firstProjection (restTrace := restTrace) v) Set.univ := by
  intro ty v
  cases v with
  | head => exact Meaning.Safe.projectFirst (Meaning.Safe.var .head)
  | tail boundVar => exact Meaning.Safe.var (.tail boundVar)

@[trust_claim] theorem pairSubstitution_safe {context : Ctx} {first firstTrace restTrace : Ty}
    {ret : (context, firstTrace) ⊢ first} (safe : Meaning.Safe ret Set.univ) :
    ∀ {ty : Ty} (v : Var (restTrace :: first :: context) ty),
      Meaning.Safe (pairSubstitution ret v) Set.univ := by
  intro ty v
  cases v with
  | head => exact Meaning.Safe.projectSecond (Meaning.Safe.var .head)
  | tail v =>
      cases v with
      | head => exact Meaning.Safe.subst ret firstProjection firstProjection_safe safe
      | tail boundVar => exact Meaning.Safe.var (.tail boundVar)

/-- A composed return keeps safety as well as its separate raw value evidence. -/
@[trust_claim] theorem bindReturn_safe {context : Ctx} {first ty firstTrace restTrace : Ty}
    {firstReturn : (context, firstTrace) ⊢ first} {restReturn : (context, first, restTrace) ⊢ ty}
    (firstSafe : Meaning.Safe firstReturn Set.univ) (restSafe : Meaning.Safe restReturn Set.univ) :
    Meaning.Safe (bindReturn firstReturn restReturn) Set.univ :=
  Meaning.Safe.subst restReturn (pairSubstitution firstReturn) (pairSubstitution_safe firstSafe)
    restSafe

end RePPL.Inference.Exact.Presentation.Joint
