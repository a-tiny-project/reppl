import RePPL.Ch.Semantics.Build
import RePPL.Ch.Semantics.Renaming
import Problib.Measure.Kernel.Presentation
import Problib.Measure.Kernel.Composition.Bind.Transport
import Problib.Measure.Normalization
import RePPL.Ch.TypeNotation
import Trust.Claim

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

namespace RePPL.Ag.Reflection

open Problib.Measure Problib.Measure.Real Problib.Real
open RePPL.Ch RePPL.Ch.Semantics

/-! ### Syntax of the bind presentation -/

/-- Replace the continuation's bound value by the first return, read on the
first trace. -/
@[trust_claim] def headSubstitution {context : Ctx} {first firstTrace : Ty}
    (firstReturn : (context, firstTrace) ⊢ first) :
    RePPL.Ch.Substitution (first :: context) (firstTrace :: context)
  | _, .head => firstReturn
  | _, .tail boundVar => .var (.tail boundVar)

/-- Read the first trace off a pair trace. -/
@[trust_claim] def firstProjection {context : Ctx} {firstTrace restTrace : Ty} :
    RePPL.Ch.Substitution (firstTrace :: context) (.product firstTrace restTrace :: context)
  | _, .head => .projectFirst (.var .head)
  | _, .tail boundVar => .var (.tail boundVar)

/-- Read a pair trace: the first return on its first projection, and the
continuation's trace on its second. -/
@[trust_claim] def pairSubstitution {context : Ctx} {first firstTrace restTrace : Ty}
    (firstReturn : (context, firstTrace) ⊢ first) :
    RePPL.Ch.Substitution (restTrace :: first :: context)
      (.product firstTrace restTrace :: context)
  | _, .head => .projectSecond (.var .head)
  | _, .tail .head => firstReturn.subst firstProjection
  | _, .tail (.tail boundVar) => .var (.tail boundVar)

/-- The pair of the two traces, under both trace binders. -/
@[trust_claim] def tracePair {context : Ctx} {firstTrace restTrace : Ty} :
    (context, firstTrace, restTrace) ⊢ firstTrace × restTrace :=
  .pair (.var (.tail .head)) (.var .head)

/-- The joint of `bind m n`: draw the first trace, then the continuation's
trace at the first return, and keep both. It matches on the continuation's
grade, so `Grade.join right .prob` reduces and no grade cast appears. -/
@[trust_claim] def bindJoint {context : Ctx} {first firstTrace restTrace : Ty} :
    {left right : Grade} → Code context left firstTrace →
      ((context, firstTrace) ⊢ first) → Code (first :: context) right restTrace →
      Code context (Grade.join left right) (ty% firstTrace × restTrace)
  | _, .prob, firstJoint, firstReturn, restJoint =>
      .bind firstJoint (.bind (restJoint.subst (headSubstitution firstReturn)) (.ret tracePair))
  | _, .sfin, firstJoint, firstReturn, restJoint =>
      .bind firstJoint (.bind (restJoint.subst (headSubstitution firstReturn)) (.ret tracePair))

/-- The return of `bind m n` on the pair trace. -/
@[trust_claim] def bindReturn {context : Ctx} {first ty firstTrace restTrace : Ty}
    (firstReturn : (context, firstTrace) ⊢ first)
    (restReturn : (context, first, restTrace) ⊢ ty) :
    (context, firstTrace × restTrace) ⊢ ty :=
  restReturn.subst (pairSubstitution firstReturn)

/-! ### Measurability of the bind presentation -/

section Substitutions

variable {context : Ctx} {first firstTrace restTrace : Ty}
  {environment : FirstOrderContext context} {firstType : FirstOrder first}
  {firstTraceType : FirstOrder firstTrace} {restTraceType : FirstOrder restTrace}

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
          (ValueMeasurable.var (FirstOrderContext.cons (FirstOrder.product firstTraceType restTraceType) environment) .head)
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
          (ValueMeasurable.var (FirstOrderContext.cons (FirstOrder.product firstTraceType restTraceType) environment) .head)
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
    (ValueMeasurable.var (FirstOrderContext.cons restTraceType
      (FirstOrderContext.cons firstTraceType environment)) (.tail .head))
    (ValueMeasurable.var (FirstOrderContext.cons restTraceType
      (FirstOrderContext.cons firstTraceType environment)) .head)

/-- The return of a bind presentation is measurable when both returns are. -/
@[trust_claim] noncomputable def bindReturnEvidence {ty : Ty} {result : FirstOrder ty}
    {firstReturn : (context, firstTrace) ⊢ first}
    {restReturn : (context, first, restTrace) ⊢ ty}
    (firstEvidence : ValueEvidence (FirstOrderContext.cons firstTraceType environment) firstType
      firstReturn)
    (restEvidence : ValueEvidence
      (FirstOrderContext.cons restTraceType (FirstOrderContext.cons firstType environment))
      result restReturn) :
    ValueEvidence
      (FirstOrderContext.cons (FirstOrder.product firstTraceType restTraceType) environment)
      result (bindReturn firstReturn restReturn) :=
  ⟨subst_pure restEvidence.pure (pairSubstitution firstReturn)
      (pairSubstitution_measurable (environment := environment) (firstType := firstType)
        (firstTraceType := firstTraceType) (restTraceType := restTraceType) firstEvidence).pure,
    ValueMeasurable.subst (targetEnvironment :=
        FirstOrderContext.cons (FirstOrder.product firstTraceType restTraceType) environment) restEvidence.measurable (pairSubstitution firstReturn)
      (pairSubstitution_measurable (environment := environment) (firstType := firstType)
        (firstTraceType := firstTraceType) (restTraceType := restTraceType) firstEvidence).pure
      (pairSubstitution_measurable (environment := environment) (firstType := firstType)
        (firstTraceType := firstTraceType) (restTraceType := restTraceType) firstEvidence).measurable⟩

/-- The joint of a bind presentation is interpreted from its parts. -/
@[trust_claim] noncomputable def bindJointInterpretation :
    {left right : Grade} → {firstJoint : Code context left firstTrace} →
    {firstReturn : (context, firstTrace) ⊢ first} →
    {restJoint : Code (first :: context) right restTrace} →
    Interpretation environment firstTraceType firstJoint →
    ValueEvidence (FirstOrderContext.cons firstTraceType environment) firstType firstReturn →
    Interpretation (FirstOrderContext.cons firstType environment) restTraceType restJoint →
    Interpretation environment (FirstOrder.product firstTraceType restTraceType)
      (bindJoint firstJoint firstReturn restJoint)
  | _, .prob, _, _, _, firstInterpretation, firstEvidence, restInterpretation =>
      Interpretation.bind firstInterpretation
        (Interpretation.bind
          (restInterpretation.subst (FirstOrderContext.cons firstTraceType environment)
            (headSubstitution _) (headSubstitution_measurable (environment := environment)
              (firstType := firstType) (firstTraceType := firstTraceType) firstEvidence))
          (Interpretation.ret tracePair (tracePair_measurable (environment := environment)
            (firstTraceType := firstTraceType) (restTraceType := restTraceType))))
  | _, .sfin, _, _, _, firstInterpretation, firstEvidence, restInterpretation =>
      Interpretation.bind firstInterpretation
        (Interpretation.bind
          (restInterpretation.subst (FirstOrderContext.cons firstTraceType environment)
            (headSubstitution _) (headSubstitution_measurable (environment := environment)
              (firstType := firstType) (firstTraceType := firstTraceType) firstEvidence))
          (Interpretation.ret tracePair (tracePair_measurable (environment := environment)
            (firstTraceType := firstTraceType) (restTraceType := restTraceType))))

end Substitutions

/-! ### Evidence -/

/-- Every source input is normalizable, which is what `NormalizeReady` asks.
The joint of a `normalize` keeps total mass, so this moves to the joint. -/
@[trust_claim] def NormalizableEverywhere {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {source : context ⊢ Measure ty}
    (interpretation : Interpretation environment result source) : Prop :=
  ∀ input, Measure.IsNormalizable (⟦interpretation⟧ input)

/-- The proof-relevant joint judgment. `program` is presented by `joint` on the
trace type with return `ret`. Leaves carry their measurability evidence, a
`normalize` its source's interpretation and normalizability, and a cut an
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
      JointEvidence environment FirstOrder.unitInterval FirstOrder.unitInterval
        (.prim .uniform .argsNil) (.prim .uniform .argsNil) (.var .head)
  | lift {context : Ctx} {environment : FirstOrderContext context} {ty trace : Ty}
      {result : FirstOrder ty} {traceType : FirstOrder trace}
      {source : context ⊢ Prob ty} {joint : context ⊢ Prob trace}
      {ret : (context, trace) ⊢ ty}
      (inner : JointEvidence environment result traceType source joint ret) :
      JointEvidence environment result traceType (.lift source) (.lift joint) ret
  | score {context : Ctx} {environment : FirstOrderContext context} (weight : context ⊢ ℝ≥0)
      (evidence : ValueEvidence environment FirstOrder.nnreal weight) :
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
  | normalize {context : Ctx} {environment : FirstOrderContext context} {ty trace : Ty}
      {result : FirstOrder ty} {traceType : FirstOrder trace}
      {source : context ⊢ Measure ty} {joint : context ⊢ Measure trace}
      {ret : (context, trace) ⊢ ty}
      (inner : JointEvidence environment result traceType source joint ret)
      (sourceInterpretation : Interpretation environment result source)
      (normalizable : NormalizableEverywhere sourceInterpretation) :
      JointEvidence environment result traceType (.normalize source) (.normalize joint) ret
  | cut {context : Ctx} {environment : FirstOrderContext context} {grade : Grade} {ty : Ty}
      {result : FirstOrder ty} {program : Code context grade ty}
      (interpretation : Interpretation environment result program) :
      JointEvidence environment result result program program (.var .head)

namespace JointEvidence

/-- The return's measurability, built from the evidence. -/
@[trust_claim] noncomputable def retEvidence {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty trace : Ty} {result : FirstOrder ty} {traceType : FirstOrder trace}
    {program : Code context grade ty} {joint : Code context grade trace}
    {ret : (context, trace) ⊢ ty} :
    JointEvidence environment result traceType program joint ret →
    ValueEvidence (FirstOrderContext.cons traceType environment) result ret
  | .ret (environment := environment) value evidence =>
      ⟨(value.admitted_rename (Renaming.weaken .unit)).trans evidence.pure,
        ValueMeasurable.rename evidence.measurable
          (FirstOrderContext.cons FirstOrder.unit environment) (Renaming.weaken .unit)⟩
  | .uniform (environment := environment) =>
      ⟨FirstOrder.unitInterval.total, ValueMeasurable.var
        (FirstOrderContext.cons FirstOrder.unitInterval environment) .head⟩
  | .lift inner => inner.retEvidence
  | .score (environment := environment) _ _ =>
      ⟨rfl, ValueMeasurable.unit (FirstOrderContext.cons FirstOrder.unit environment)⟩
  | .bind (environment := environment) (firstType := firstType)
      (firstTraceType := firstTraceType) (restTraceType := restTraceType)
      sourceEvidence restEvidence =>
      bindReturnEvidence (environment := environment) (firstType := firstType)
        (firstTraceType := firstTraceType) (restTraceType := restTraceType)
        sourceEvidence.retEvidence restEvidence.retEvidence
  | .normalize inner _ _ => inner.retEvidence
  | .cut (environment := environment) (result := result) _ =>
      ⟨result.total, ValueMeasurable.var (FirstOrderContext.cons result environment) .head⟩

/-- The interpretation of the presented program that the evidence determines.
It is the forgetful soundness of the joint judgment. -/
@[trust_claim] noncomputable def sourceInterpretation {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty trace : Ty} {result : FirstOrder ty} {traceType : FirstOrder trace}
    {program : Code context grade ty} {joint : Code context grade trace}
    {ret : (context, trace) ⊢ ty} :
    JointEvidence environment result traceType program joint ret →
    Interpretation environment result program
  | .ret value evidence => Interpretation.ret value evidence.measurable
  | .uniform (environment := environment) => Interpretation.uniform environment
  | .lift inner => Interpretation.lift inner.sourceInterpretation
  | .score weight evidence => Interpretation.score weight evidence.measurable
  | .bind sourceEvidence restEvidence =>
      Interpretation.bind sourceEvidence.sourceInterpretation restEvidence.sourceInterpretation
  | .normalize _ sourceInterpretation normalizable =>
      Interpretation.normalize sourceInterpretation normalizable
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
  MeasurableMap.comp evidence.measurable
    (Space.swap_measurable environment.space traceType.space)

/-! ### Evaluation of the bind presentation -/

section Evaluation

variable {context : Ctx} {first firstTrace restTrace : Ty}

@[trust_claim] theorem eval_weaken {ty bound : Ty} (value : context ⊢ ty) (pure : Pure value)
    (renamedPure : Pure (value.rename (Renaming.weaken bound))) (point : bound.denote base)
    (environment : Env base context) :
    (value.rename (Renaming.weaken bound)).eval base renamedPure (point, environment) =
      value.eval base pure environment := by
  have renamed := congrFun
    (Phrase.eval_rename base value (Renaming.weaken bound) renamedPure) (point, environment)
  have tail : Renaming.eval base (Renaming.weaken bound) (point, environment) = environment :=
    Renaming.eval_tail base point environment
  simp only [JDen.comap, tail] at renamed
  exact renamed

@[trust_claim] theorem headSubstitution_eval (firstReturn : (context, firstTrace) ⊢ first)
    (images : ∀ {ty : Ty} (boundVar : Var (first :: context) ty),
      Pure (headSubstitution firstReturn boundVar))
    (point : firstTrace.denote base) (environment : Env base context) :
    RePPL.Ch.Substitution.eval base (headSubstitution firstReturn) images (point, environment) =
      (firstReturn.eval base (images .head) (point, environment), environment) := by
  apply Env.ext
  intro ty boundVar
  simp only [RePPL.Ch.Substitution.eval, Var.get_tabulate]
  cases boundVar <;> rfl

@[trust_claim] theorem firstProjection_eval
    (images : ∀ {ty : Ty} (boundVar : Var (firstTrace :: context) ty),
      Pure (firstProjection (restTrace := restTrace) boundVar))
    (point : firstTrace.denote base) (rest : restTrace.denote base)
    (environment : Env base context) :
    RePPL.Ch.Substitution.eval base firstProjection images ((point, rest), environment) =
      (point, environment) := by
  apply Env.ext
  intro ty boundVar
  simp only [RePPL.Ch.Substitution.eval, Var.get_tabulate]
  cases boundVar <;> rfl

@[trust_claim] theorem pairSubstitution_eval (firstReturn : (context, firstTrace) ⊢ first)
    (firstPure : Pure firstReturn)
    (projections : ∀ {ty : Ty} (boundVar : Var (firstTrace :: context) ty),
      Pure (firstProjection (restTrace := restTrace) boundVar))
    (images : ∀ {ty : Ty} (boundVar : Var (restTrace :: first :: context) ty),
      Pure (pairSubstitution firstReturn boundVar))
    (point : firstTrace.denote base) (rest : restTrace.denote base)
    (environment : Env base context) :
    RePPL.Ch.Substitution.eval base (pairSubstitution firstReturn) images
        ((point, rest), environment) =
      (rest, firstReturn.eval base firstPure (point, environment), environment) := by
  apply Env.ext
  intro ty boundVar
  simp only [RePPL.Ch.Substitution.eval, Var.get_tabulate]
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      cases boundVar with
      | head =>
          exact (eval_subst_pure firstPure firstProjection projections _ _).trans
            (congrArg (firstReturn.eval base firstPure)
              (firstProjection_eval projections point rest environment))
      | tail boundVar => rfl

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
    (measure : Measure source) (function : α → β) (measurable : MeasurableMap source target function)
    (defined : Measure.IsNormalizable (measure.map function measurable)) :
    Measure.IsNormalizable measure := by
  have mass : measure Set.univ = (measure.map function measurable) Set.univ := by
    rw [Measure.map_apply _ _ _ target.univ, Set.preimage_univ]
  exact ⟨⟨by rw [mass]; exact defined.finite.univ_finite⟩, by rw [mass]; exact defined.nonzero⟩

/-- A returned value denotes the Dirac measure at its value. -/
@[trust_claim] theorem interpretation_ret_apply {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (value : context ⊢ ty) {pure : Pure value}
    (measurable : ValueMeasurable environment result value pure) (input : Env base context) :
    ⟦Interpretation.ret value measurable⟧ input =
      Measure.dirac result.space (value.eval base pure input) :=
  Kernel.deterministic_apply _ measurable input

/-! ### Soundness of the bind presentation -/

/-- The first return read at one input, as a map into the continuation's
environment. -/
@[trust_claim] theorem firstReturn_section_measurable {context : Ctx} {first firstTrace : Ty}
    (environment : FirstOrderContext context) (firstType : FirstOrder first)
    (firstTraceType : FirstOrder firstTrace) {firstReturn : (context, firstTrace) ⊢ first}
    (firstEvidence :
      ValueEvidence (FirstOrderContext.cons firstTraceType environment) firstType firstReturn)
    (input : Env base context) :
    MeasurableMap firstTraceType.space (FirstOrderContext.cons firstType environment).space
      (fun point => (returnMap environment firstTraceType firstEvidence (input, point), input)) :=
  Space.pair_measurable
    (Kernel.section_measurable (returnMap_measurable environment firstTraceType firstEvidence) input)
    (MeasurableMap.constant _ _ input)

/-- The joint of a bind presentation at one input draws the first trace and
attaches the continuation's trace, read at the first return. -/
@[trust_claim] theorem bindJointInterpretation_apply {context : Ctx} {first firstTrace restTrace : Ty}
    {left right : Grade} {environment : FirstOrderContext context}
    {firstType : FirstOrder first}
    {firstTraceType : FirstOrder firstTrace} {restTraceType : FirstOrder restTrace}
    {firstJoint : Code context left firstTrace} {firstReturn : (context, firstTrace) ⊢ first}
    {restJoint : Code (first :: context) right restTrace}
    (firstInterpretation : Interpretation environment firstTraceType firstJoint)
    (firstEvidence :
      ValueEvidence (FirstOrderContext.cons firstTraceType environment) firstType firstReturn)
    (restInterpretation :
      Interpretation (FirstOrderContext.cons firstType environment) restTraceType restJoint)
    (input : Env base context) :
    ⟦bindJointInterpretation (environment := environment) (firstType := firstType)
        (firstTraceType := firstTraceType) (restTraceType := restTraceType)
        firstInterpretation firstEvidence restInterpretation⟧ input =
      (⟦firstInterpretation⟧ input).bind (Kernel.attach
        (⟦restInterpretation⟧.precomp _
          (firstReturn_section_measurable environment firstType firstTraceType firstEvidence input))
        (restInterpretation.meaning.sfinite.precomp _
          (firstReturn_section_measurable environment firstType firstTraceType firstEvidence
            input))) := by
  cases right <;>
  · refine (Meaning.bind_apply firstInterpretation.meaning _ input).trans
      (congrArg (Measure.bind (⟦firstInterpretation⟧ input)) (Kernel.ext fun point => ?_))
    rw [Kernel.precomp_apply, Kernel.attach_apply]
    refine (Meaning.bind_apply
      (restInterpretation.subst (FirstOrderContext.cons firstTraceType environment)
        (headSubstitution _) (headSubstitution_measurable (environment := environment)
          (firstType := firstType) (firstTraceType := firstTraceType) firstEvidence)).meaning
      (Interpretation.ret tracePair (tracePair_measurable (environment := environment)
        (firstTraceType := firstTraceType) (restTraceType := restTraceType))).meaning
      (context := firstTrace :: context) (point, input)).trans ?_
    have substituted := congrArg restInterpretation.meaning.kernel
      (headSubstitution_eval firstReturn
        (headSubstitution_measurable (environment := environment) (firstType := firstType)
          (firstTraceType := firstTraceType) firstEvidence).pure point input)
    refine (congrArg (fun measure => Measure.bind measure _) substituted).trans ?_
    refine (congrArg (Measure.bind _) (Kernel.ext fun rest => ?_)).trans
      (Measure.bind_deterministic _ (fun rest => (point, rest))
        (Kernel.pair_left_measurable (source := firstTraceType.space)
          (target := restTraceType.space) point))
    rw [Kernel.precomp_apply, Kernel.deterministic_apply]
    rfl

/-- The meaning-level bind rule of presentations: if the two presentations
present their programs, their bind presentation presents the bind. -/
@[trust_claim] theorem presentation_bind_sound {context : Ctx} {first ty firstTrace restTrace : Ty}
    {left right : Grade} {environment : FirstOrderContext context}
    {firstType : FirstOrder first} {result : FirstOrder ty}
    {firstTraceType : FirstOrder firstTrace} {restTraceType : FirstOrder restTrace}
    {source : Code context left first} {continuation : Code (first :: context) right ty}
    {firstJoint : Code context left firstTrace} {firstReturn : (context, firstTrace) ⊢ first}
    {restJoint : Code (first :: context) right restTrace}
    {restReturn : (context, first, restTrace) ⊢ ty}
    (sourceInterpretation : Interpretation environment firstType source)
    (continuationInterpretation :
      Interpretation (FirstOrderContext.cons firstType environment) result continuation)
    (firstInterpretation : Interpretation environment firstTraceType firstJoint)
    (restInterpretation :
      Interpretation (FirstOrderContext.cons firstType environment) restTraceType restJoint)
    (firstEvidence :
      ValueEvidence (FirstOrderContext.cons firstTraceType environment) firstType firstReturn)
    (restEvidence : ValueEvidence
      (FirstOrderContext.cons restTraceType (FirstOrderContext.cons firstType environment))
      result restReturn)
    (sourcePresents : Kernel.Presents ⟦sourceInterpretation⟧ ⟦firstInterpretation⟧
      (returnMap environment firstTraceType firstEvidence)
      (returnMap_measurable environment firstTraceType firstEvidence))
    (restPresents : Kernel.Presents ⟦continuationInterpretation⟧ ⟦restInterpretation⟧
      (returnMap (FirstOrderContext.cons firstType environment) restTraceType restEvidence)
      (returnMap_measurable (FirstOrderContext.cons firstType environment) restTraceType
        restEvidence)) :
    Kernel.Presents ⟦Interpretation.bind sourceInterpretation continuationInterpretation⟧
      ⟦bindJointInterpretation (environment := environment) (firstType := firstType)
        (firstTraceType := firstTraceType) (restTraceType := restTraceType)
        firstInterpretation firstEvidence restInterpretation⟧
      (returnMap environment (FirstOrder.product firstTraceType restTraceType)
        (bindReturnEvidence (environment := environment) (firstType := firstType)
          (firstTraceType := firstTraceType) (restTraceType := restTraceType)
          firstEvidence restEvidence))
      (returnMap_measurable environment (FirstOrder.product firstTraceType restTraceType)
        (bindReturnEvidence (environment := environment) (firstType := firstType)
          (firstTraceType := firstTraceType) (restTraceType := restTraceType)
          firstEvidence restEvidence)) := by
  intro input
  rw [bindJointInterpretation_apply]
  refine (Measure.map_bind _ _ _ (Kernel.section_measurable
    (returnMap_measurable environment (FirstOrder.product firstTraceType restTraceType)
      (bindReturnEvidence (environment := environment) (firstType := firstType)
        (firstTraceType := firstTraceType) (restTraceType := restTraceType)
        firstEvidence restEvidence)) input)).trans ?_
  refine Eq.trans ?_ (Meaning.bind_apply (environment := environment) (firstType := firstType)
    (result := result) sourceInterpretation.meaning continuationInterpretation.meaning input).symm
  rw [← sourcePresents input, Measure.bind_map]
  refine congrArg (Measure.bind _) (Kernel.ext fun point => ?_)
  rw [Kernel.map_apply, Kernel.attach_apply]
  refine (Measure.map_comp _ _ _
    (Kernel.pair_left_measurable (source := firstTraceType.space)
      (target := restTraceType.space) point)
    (Kernel.section_measurable
      (returnMap_measurable environment (FirstOrder.product firstTraceType restTraceType)
        (bindReturnEvidence (environment := environment) (firstType := firstType)
          (firstTraceType := firstTraceType) (restTraceType := restTraceType)
          firstEvidence restEvidence)) input)).trans ?_
  rw [Kernel.precomp_apply, Kernel.precomp_apply, Kernel.precomp_apply, ← restPresents]
  apply map_congr_fun
  intro rest
  have substitution := pairSubstitution_measurable (environment := environment)
    (firstType := firstType) (firstTraceType := firstTraceType)
    (restTraceType := restTraceType) firstEvidence
  have projection := firstProjection_measurable (environment := environment)
    (firstTraceType := firstTraceType) (restTraceType := restTraceType)
  exact (eval_subst_pure restEvidence.pure (pairSubstitution firstReturn) substitution.pure _
      ((point, rest), input)).trans
    (congrArg (restReturn.eval base restEvidence.pure)
      (pairSubstitution_eval firstReturn firstEvidence.pure projection.pure substitution.pure
        point rest input))
  exact Kernel.section_measurable
    (returnMap_measurable (FirstOrderContext.cons firstType environment) restTraceType
      restEvidence) _
  exact Kernel.section_measurable (returnMap_measurable environment firstTraceType firstEvidence)
    input

namespace JointEvidence

/-- The return of the evidence at the kernel layer. -/
@[trust_claim] noncomputable abbrev returnMap {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty trace : Ty} {result : FirstOrder ty} {traceType : FirstOrder trace}
    {program : Code context grade ty} {joint : Code context grade trace}
    {ret : (context, trace) ⊢ ty}
    (evidence : JointEvidence environment result traceType program joint ret) :
    Env base context × trace.denote base → ty.denote base :=
  Reflection.returnMap environment traceType evidence.retEvidence

@[trust_claim] theorem returnMap_measurable {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty trace : Ty} {result : FirstOrder ty} {traceType : FirstOrder trace}
    {program : Code context grade ty} {joint : Code context grade trace}
    {ret : (context, trace) ⊢ ty}
    (evidence : JointEvidence environment result traceType program joint ret) :
    MeasurableMap (Space.product environment.space traceType.space) result.space
      evidence.returnMap :=
  Reflection.returnMap_measurable environment traceType evidence.retEvidence

/-- The joint's interpretation together with the proof that it presents the
program. They are built in one recursion because a `normalize` joint needs its
inner joint's normalizability, which the inner presentation supplies. -/
@[trust_claim] noncomputable def certified {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty trace : Ty} {result : FirstOrder ty} {traceType : FirstOrder trace}
    {program : Code context grade ty} {joint : Code context grade trace}
    {ret : (context, trace) ⊢ ty} :
    (evidence : JointEvidence environment result traceType program joint ret) →
    {jointInterpretation : Interpretation environment traceType joint //
      Kernel.Presents ⟦evidence.sourceInterpretation⟧ ⟦jointInterpretation⟧
        evidence.returnMap evidence.returnMap_measurable}
  | .ret (environment := environment) value evidence =>
      ⟨Interpretation.ret .unit (ValueMeasurable.unit environment), fun input => by
        change Measure.map (⟦Interpretation.ret Val.unit (ValueMeasurable.unit environment)⟧ input)
          _ _ = ⟦Interpretation.ret value evidence.measurable⟧ input
        rw [interpretation_ret_apply, interpretation_ret_apply, Measure.map_dirac]
        · exact congrArg (Measure.dirac _)
            (eval_weaken (bound := .unit) value evidence.pure _ () input)
        · exact Kernel.section_measurable (JointEvidence.ret value evidence).returnMap_measurable
            input⟩
  | .uniform (environment := environment) =>
      ⟨Interpretation.uniform environment, fun input =>
        (⟦Interpretation.uniform environment⟧ input).map_id⟩
  | .lift inner => ⟨Interpretation.lift (certified inner).1, (certified inner).2⟩
  | .score weight evidence =>
      ⟨Interpretation.score weight evidence.measurable, fun input =>
        (⟦Interpretation.score weight evidence.measurable⟧ input).map_id⟩
  | .bind (environment := environment) (firstType := firstType) (result := result)
      (firstTraceType := firstTraceType) (restTraceType := restTraceType)
      sourceEvidence restEvidence =>
      ⟨bindJointInterpretation (environment := environment) (firstType := firstType)
          (firstTraceType := firstTraceType) (restTraceType := restTraceType)
          (certified sourceEvidence).1 sourceEvidence.retEvidence (certified restEvidence).1,
        presentation_bind_sound sourceEvidence.sourceInterpretation
          restEvidence.sourceInterpretation (certified sourceEvidence).1
          (certified restEvidence).1 sourceEvidence.retEvidence restEvidence.retEvidence
          (certified sourceEvidence).2 (certified restEvidence).2⟩
  | .normalize (environment := environment) (result := result) (traceType := traceType)
      inner sourceInterpretation normalizable =>
      let inside := certified inner
      have same : ∀ input, ⟦inner.sourceInterpretation⟧ input = ⟦sourceInterpretation⟧ input :=
        fun input => congrArg (fun kernel : Kernel _ _ => kernel input)
          (Interpretation.unique inner.sourceInterpretation sourceInterpretation)
      have jointNormalizable : ∀ input, Measure.IsNormalizable (⟦inside.1⟧ input) :=
        fun input => normalizable_of_map _ _
          (Kernel.section_measurable inner.returnMap_measurable input)
          (((inside.2 input).trans (same input)) ▸ normalizable input)
      ⟨Interpretation.normalize inside.1 jointNormalizable, fun input => by
        have measurable : MeasurableMap traceType.space result.space fun point =>
            (JointEvidence.normalize inner sourceInterpretation normalizable).returnMap
              (input, point) := Kernel.section_measurable
          (JointEvidence.normalize inner sourceInterpretation normalizable).returnMap_measurable
          input
        refine (congrArg (fun measure => Measure.map measure _ measurable)
          (Meaning.normalize_apply inside.1.meaning jointNormalizable input)).trans ?_
        refine (Measure.normalize_map _ (jointNormalizable input) _ measurable).symm.trans ?_
        refine Eq.trans ?_ (Meaning.normalize_apply sourceInterpretation.meaning
          normalizable input).symm
        exact normalize_congr ((inside.2 input).trans (same input)) _ _⟩
  | .cut interpretation =>
      ⟨interpretation, fun input => (⟦interpretation⟧ input).map_id⟩

/-- The joint's interpretation, built from the evidence. -/
@[trust_claim] noncomputable def jointInterpretation {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty trace : Ty} {result : FirstOrder ty} {traceType : FirstOrder trace}
    {program : Code context grade ty} {joint : Code context grade trace}
    {ret : (context, trace) ⊢ ty}
    (evidence : JointEvidence environment result traceType program joint ret) :
    Interpretation environment traceType joint :=
  evidence.certified.1

end JointEvidence

/-- Every joint evidence presents its program under any interpretation of it:
the return pushes the joint forward to the program's kernel at every input. -/
@[trust_claim] theorem joint_pushforward {context : Ctx} {grade : Grade} {ty trace : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {traceType : FirstOrder trace} {program : Code context grade ty}
    {joint : Code context grade trace} {ret : (context, trace) ⊢ ty}
    (evidence : JointEvidence environment result traceType program joint ret)
    (interpretation : Interpretation environment result program) :
    Kernel.Presents ⟦interpretation⟧ ⟦evidence.jointInterpretation⟧
      evidence.returnMap evidence.returnMap_measurable := by
  intro input
  exact (evidence.certified.2 input).trans (congrArg (fun kernel : Kernel _ _ => kernel input)
    (Interpretation.unique evidence.sourceInterpretation interpretation))

/-- The forgetful soundness of the joint judgment: evidence yields an
interpretation of its program. -/
@[trust_claim] theorem joint_interpretation {context : Ctx} {grade : Grade} {ty trace : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {traceType : FirstOrder trace} {program : Code context grade ty}
    {joint : Code context grade trace} {ret : (context, trace) ⊢ ty}
    (evidence : JointEvidence environment result traceType program joint ret) :
    Nonempty (Interpretation environment result program) :=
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
    {program : Code context grade ty} (interpretation : Interpretation environment result program) :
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
@[trust_claim] def JointMotive {context : Ctx} : {judgment : Judgment} → Phrase context judgment → Type 1
  | .code _ ty, program => (environment : FirstOrderContext context) → (result : FirstOrder ty) →
      Refinement.{1, 1} (ChurchPresentation environment result program)
  | .val _, _ => PUnit.{2}
  | .args _, _ => PUnit.{2}

/-- Cut a node: its presentation is the identity, and its premise is exactly
what `buildPlan` asks for its interpretation. -/
@[trust_claim] noncomputable def cutPlan {context : Ctx} {grade : Grade} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (program : Code context grade ty) :
    Refinement.{1, 1} (ChurchPresentation environment result program) :=
  (Interpretation.build? environment result program).map ChurchPresentation.cut

/-- Cut where the policy says so, and expand otherwise. -/
@[trust_claim] noncomputable def JointPolicy.guard (policy : JointPolicy) {context : Ctx} {grade : Grade}
    {ty : Ty} (environment : FirstOrderContext context) (result : FirstOrder ty)
    (program : Code context grade ty)
    (expand : Refinement.{1, 1} (ChurchPresentation environment result program)) :
    Refinement.{1, 1} (ChurchPresentation environment result program) :=
  if policy.cut program then cutPlan environment result program else expand

/-- The presentation fold. One structural recursion over `Phrase`. Nodes the
policy cuts, and nodes with no joint rule, are cut through `buildPlan`, so the
residual premises are the leaves `buildPlan` asks for, the normalizability of
each expanded `normalize`, and one interpretation premise per cut. -/
@[trust_claim] noncomputable def jointPlan (policy : JointPolicy) : {context : Ctx} → {judgment : Judgment} →
    (phrase : Phrase context judgment) → JointMotive phrase
  | _, _, .ret value => fun environment result =>
      policy.guard environment result _ <|
        (ValueEvidence.build? environment result value).map fun evidence =>
          ⟨.unit, FirstOrder.unit, _, _, .ret value evidence⟩
  | _, _, .prim .uniform .argsNil => fun environment result =>
      policy.guard environment result _ <|
        Refinement.solved ⟨.unitInterval, FirstOrder.unitInterval, _, _, .uniform⟩
  | _, _, .lift source => fun environment result =>
      policy.guard environment result _ <|
        (jointPlan policy source environment result).map fun inner =>
          ⟨inner.trace, inner.traceType, .lift inner.joint, inner.ret, .lift inner.evidence⟩
  | _, _, .score weight => fun environment result =>
      policy.guard environment result _ <|
        (ValueEvidence.build? environment FirstOrder.nnreal weight).map fun evidence =>
          ⟨.unit, FirstOrder.unit, _, _, .score weight evidence⟩
  | _, _, .bind (first := first) source continuation => fun environment result =>
      policy.guard environment result _ <|
        match firstOrder? first with
        | some firstType =>
            Build.pairWith
              (fun (sourcePresentation : ChurchPresentation environment firstType.down source)
                  (restPresentation : ChurchPresentation
                    (FirstOrderContext.cons firstType.down environment) result continuation) =>
                ⟨.product sourcePresentation.trace restPresentation.trace,
                  FirstOrder.product sourcePresentation.traceType restPresentation.traceType, _, _,
                  .bind sourcePresentation.evidence restPresentation.evidence⟩)
              (jointPlan policy source environment firstType.down)
              (jointPlan policy continuation (FirstOrderContext.cons firstType.down environment)
                result)
        | none => cutPlan environment result _
  | _, _, .normalize source => fun environment result =>
      policy.guard environment result _ <|
        Refinement.dependent
            (PLift (∀ interpretation : Interpretation environment result source,
              NormalizableEverywhere interpretation)) fun normalizable =>
          (jointPlan policy source environment result).map fun inner =>
            ⟨inner.trace, inner.traceType, .normalize inner.joint, inner.ret,
              .normalize inner.evidence inner.evidence.sourceInterpretation
                (normalizable.down inner.evidence.sourceInterpretation)⟩
  | _, .code _ _, program => fun environment result => cutPlan environment result program
  | _, .val _, _ => PUnit.unit
  | _, .args _, _ => PUnit.unit
termination_by structural _ _ phrase => phrase

end RePPL.Ag.Reflection
