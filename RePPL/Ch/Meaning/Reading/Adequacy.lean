module

public import RePPL.Ch.Meaning.Reading.Pointwise
public import RePPL.Ch.Meaning.Reading.LawOn
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-! # Forward adequacy on laws

The pointwise graph and the region semantics agree. On any region where code
is safe, at an input the region holds, every output the graph assigns is the
law of the code's meaning there (`eval_eq_meaningOn`). Where the code is
also in the graph fragment, that law is an output (`eval_meaningOn`).
Both go by induction on the code, over regions: a bind's continuation is read
on its own region, which the source's law almost surely enters, and a case
branch on the payloads its side receives.

A first-order reading is safety on every environment, so its kernel is the
graph's one output wherever the code is in the fragment
(`church_adequacy_reading`), and any output is its kernel
(`church_adequacy_reading_unique`). `fix`, `rankFix` and `memRec` observe
their region laws, and `fail` and `foldM` are read compositionally, so the
theorems cover recursion and folds as well as straight-line code.

This is agreement of denotational observations, not a theorem about recursive
execution steps or native execution. The regional laws the induction consumes
are in `Reading.LawOn`, proved through the quasi-Borel monad, glue, sum,
product and fold laws together with the first-order reading boundary.
-/

namespace RePPL.Ch.Meaning.Reading.Adequacy

open Probability Probability.QuasiBorel

open Pointwise (Eval GraphFragment)

variable {context : Syntax.Core.Ctx}

/-! ### Adequacy over regions -/

/-- The uniqueness obligation at each judgment: an output at an input is the
code's law on any region where it is safe, at a point holding the input. -/
def Reads {context : Syntax.Core.Ctx} :
    {judgment : Syntax.Core.Judgment} → Syntax.Core.Phrase context judgment → Prop
  | .code grade ty, code =>
      ∀ {environment : Carrier.Space.FirstOrderContext context} {result : Syntax.FirstOrder ty}
        {γ : Syntax.Core.Env Carrier.Base.base context} {μ : Measure.Measure result.space}
        {region : Safe.Region context} (safe : Safe code region) (point : region.space.Carrier),
        point.val = FirstOrder.Values.ofAtomicEnvironmentHom environment γ →
          Eval code environment result γ μ →
          μ = FirstOrder.Values.lawMeasure grade result (Safe.meaningOn code region safe point)
  | .val _, _ => True
  | .args _, _ => True

/-- The existence obligation at each judgment: in the fragment, the code's law
on any region where it is safe, at a point holding the input, is an output. -/
def Supplies {context : Syntax.Core.Ctx} :
    {judgment : Syntax.Core.Judgment} → Syntax.Core.Phrase context judgment → Prop
  | .code grade ty, code =>
      GraphFragment code →
        ∀ {environment : Carrier.Space.FirstOrderContext context} {result : Syntax.FirstOrder ty}
          {γ : Syntax.Core.Env Carrier.Base.base context} {region : Safe.Region context}
          (safe : Safe code region) (point : region.space.Carrier),
          point.val = FirstOrder.Values.ofAtomicEnvironmentHom environment γ →
            Eval code environment result γ
              (FirstOrder.Values.lawMeasure grade result (Safe.meaningOn code region safe point))
  | .val _, _ => True
  | .args _, _ => True

/-- A pure scrutinee's meaning on a region, read on the carriers, is its raw
evaluation. -/
theorem scrutinee_read {left right : Syntax.Type.Ty} (leftType : Syntax.FirstOrder left)
    (rightType : Syntax.FirstOrder right) {environment : Carrier.Space.FirstOrderContext context}
    {scrutinee : Syntax.Core.Phrase context (.val (.sum left right))}
    (pure : Syntax.Core.Pure scrutinee) {region : Safe.Region context}
    (safe : Safe scrutinee region) (point : region.space.Carrier)
    {γ : Syntax.Core.Env Carrier.Base.base context}
    (located : point.val = FirstOrder.Values.ofAtomicEnvironmentHom environment γ) :
    Space.Comparison.toAtomic (.sum leftType rightType)
        (Safe.meaningOn scrutinee region safe point) = scrutinee.eval Carrier.Base.base pure γ := by
  rw [Safe.Meaning.meaningOn_eq_meaning scrutinee (Safe.of_pure pure _) safe point, located]
  exact Safe.FirstOrder.toAtomic_meaning_ofAtomic environment _ scrutinee pure (Safe.of_pure pure _)
    γ

/-- A lane of a pure tensor, as an environment, holds the lane's raw entry
beside the input. -/
private theorem lane_located {shape : Syntax.Type.Shape} {argument : Syntax.Type.Ty}
    (argumentType : Syntax.FirstOrder argument)
    {environment : Carrier.Space.FirstOrderContext context}
    {values : Syntax.Core.Phrase context (.val (.tensor shape argument))}
    (pure : Syntax.Core.Pure values) {region : Safe.Region context} (safe : Safe values region)
    (point : region.space.Carrier) {γ : Syntax.Core.Env Carrier.Base.base context}
    (located : point.val = FirstOrder.Values.ofAtomicEnvironmentHom environment γ)
    (index : Syntax.Type.Shape.Index shape) :
    (Safe.Region.laneMap region (Safe.meaningOn values region safe) index point).val =
      FirstOrder.Values.ofAtomicEnvironmentHom
        (Carrier.Space.FirstOrderContext.cons argumentType environment)
        (values.eval Carrier.Base.base pure γ index, γ) := by
  have entry : Space.Comparison.toAtomic argumentType
        (Safe.meaningOn values region safe point index) =
      values.eval Carrier.Base.base pure γ index := by
    have read := congrFun
      (Safe.FirstOrder.toAtomic_meaning_ofAtomic environment
        (Syntax.FirstOrder.tensor shape argumentType) values pure (Safe.of_pure pure _) γ)
      index
    rw [← located,
      ← Safe.Meaning.meaningOn_eq_meaning values (Safe.of_pure pure _) safe point] at read
    exact read
  show (Safe.meaningOn values region safe point index, point.val) =
    (Space.Comparison.ofAtomic argumentType (values.eval Carrier.Base.base pure γ index),
      FirstOrder.Values.ofAtomicEnvironmentHom environment γ)
  rw [← entry, Space.Comparison.ofAtomic_toAtomic, located]

/-- A pure list's meaning on a region, read on the carriers, is its raw
evaluation. -/
private theorem rows_read {element : Syntax.Type.Ty} (elementType : Syntax.FirstOrder element)
    {environment : Carrier.Space.FirstOrderContext context}
    {rows : Syntax.Core.Phrase context (.val (.list element))}
    (pure : Syntax.Core.Pure rows) {region : Safe.Region context}
    (safe : Safe rows region) (point : region.space.Carrier)
    {γ : Syntax.Core.Env Carrier.Base.base context}
    (located : point.val = FirstOrder.Values.ofAtomicEnvironmentHom environment γ) :
    Space.Comparison.toAtomic (.list elementType) (Safe.meaningOn rows region safe point) =
      rows.eval Carrier.Base.base pure γ := by
  rw [Safe.Meaning.meaningOn_eq_meaning rows (Safe.of_pure pure _) safe point, located]
  exact Safe.FirstOrder.toAtomic_meaning_ofAtomic environment (.list elementType) rows pure
    (Safe.of_pure pure _) γ

private theorem reads_at {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) : Reads phrase := by
  induction phrase with
  | ret value =>
      intro environment result γ _ _ safe point located evaluation
      obtain ⟨pure, equal⟩ := evaluation
      have reading : Safe.FirstOrder.FirstOrderInterpretation environment result
          (Syntax.Core.Code.ret value) := ⟨Safe.ret (Safe.of_pure pure _)⟩
      rw [equal, LawOn.kernel_eq_meaningOn reading safe point located,
        Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_eval pure]
  | score weight =>
      intro environment result γ _ _ safe point located evaluation
      obtain ⟨pure, equal⟩ := evaluation
      have reading : Safe.FirstOrder.FirstOrderInterpretation environment result
          (Syntax.Core.Code.score weight) := ⟨Safe.score (Safe.of_pure pure _)⟩
      rw [equal, LawOn.kernel_eq_meaningOn reading safe point located,
        Safe.FirstOrder.FirstOrderInterpretation.kernel_score_apply reading pure]
  | prim primitive arguments =>
      cases primitive with
      | uniform =>
          cases arguments
          intro environment result γ _ _ safe point located evaluation
          have reading : Safe.FirstOrder.FirstOrderInterpretation environment result
              Syntax.Core.Uniform := ⟨Safe.prim _ Safe.argsNil⟩
          rw [evaluation]
          exact ((LawOn.kernel_eq_meaningOn reading safe point located).trans
            (Safe.FirstOrder.FirstOrderInterpretation.kernel_uniform_apply reading γ)).symm
      | require requirement =>
          cases arguments with
          | argsCons value rest =>
              cases rest
              intro environment result γ _ _ safe point located evaluation
              obtain ⟨pure, equal⟩ := evaluation
              have reading : Safe.FirstOrder.FirstOrderInterpretation environment result
                  (Syntax.Core.Code.require requirement value) :=
                ⟨Safe.require requirement (Safe.of_pure pure _)⟩
              rw [equal]
              exact ((LawOn.kernel_eq_meaningOn reading safe point located).trans
                (Safe.FirstOrder.FirstOrderInterpretation.kernel_require_apply requirement reading
                  pure γ)).symm
  | lift source induction =>
      intro _ result _ _ _ safe point located evaluation
      rw [LawOn.lawMeasure_liftOn source safe result point]
      exact induction (Safe.lift_body safe) point located evaluation
  | bind source continuation sourceInduction continuationInduction =>
      intro environment result γ _ _ safe point located evaluation
      obtain ⟨firstType, output, kernel, sourceEval, continuationEval, equal⟩ := evaluation
      obtain ⟨sourceSafe, _, measurable, bodySafe, mass⟩ := Safe.bind_safe_witness safe
      have sourceOutput := sourceInduction sourceSafe point located sourceEval
      subst sourceOutput
      rw [equal,
        LawOn.lawMeasure_bindOn source continuation safe sourceSafe measurable bodySafe mass
          firstType result point kernel]
      refine continuationEval.mono fun value evaluation member => ?_
      exact continuationInduction
        (environment := Carrier.Space.FirstOrderContext.cons firstType environment)
        (γ := (value, γ)) bodySafe ⟨_, member⟩
        (congrArg (Prod.mk (Space.Comparison.ofAtomic firstType value)) located) evaluation
  | sumCases scrutinee first second _ firstInduction secondInduction =>
      intro environment result γ _ _ safe point located evaluation
      obtain ⟨leftType, rightType, pure, evaluation⟩ := evaluation
      have scrutineeSafe := Safe.sumCases_scrutinee safe
      have firstSafe := Safe.sumCases_first safe
      have secondSafe := Safe.sumCases_second safe
      have read := scrutinee_read leftType rightType pure scrutineeSafe point located
      generalize tagged : Safe.meaningOn scrutinee _ scrutineeSafe point = tag at read
      cases tag with
      | inl value =>
          rw [← read] at evaluation
          have evaluation : Eval first (Carrier.Space.FirstOrderContext.cons leftType environment)
              result (Space.Comparison.toAtomic leftType value, γ) _ := evaluation
          rw [LawOn.lawMeasure_sumCasesOn_left scrutinee first second safe scrutineeSafe firstSafe
              result point tagged]
          exact firstInduction firstSafe _ (by
              show (value, point.val) =
                (Space.Comparison.ofAtomic leftType (Space.Comparison.toAtomic leftType value),
                  FirstOrder.Values.ofAtomicEnvironmentHom environment γ)
              rw [Space.Comparison.ofAtomic_toAtomic, located]) evaluation
      | inr value =>
          rw [← read] at evaluation
          have evaluation : Eval second (Carrier.Space.FirstOrderContext.cons rightType environment)
              result (Space.Comparison.toAtomic rightType value, γ) _ := evaluation
          rw [LawOn.lawMeasure_sumCasesOn_right scrutinee first second safe scrutineeSafe secondSafe
              result point tagged]
          exact secondInduction secondSafe _ (by
              show (value, point.val) =
                (Space.Comparison.ofAtomic rightType (Space.Comparison.toAtomic rightType value),
                  FirstOrder.Values.ofAtomicEnvironmentHom environment γ)
              rw [Space.Comparison.ofAtomic_toAtomic, located]) evaluation
  | superpose countable body bodyInduction =>
      intro environment result γ _ _ safe point located evaluation
      obtain ⟨family, bodyEval, equal⟩ := evaluation
      rw [equal, LawOn.lawMeasure_superposeOn countable body safe result point]
      apply congrArg Measure.Measure.sum
      funext position
      cases (countable.enumeration Carrier.Base.base).decode position with
      | none => rfl
      | some value =>
          exact bodyInduction (Safe.superpose_body safe) _ (congrArg (Prod.mk _) located)
            (bodyEval value)
  | memRec key order rank body =>
      intro _ result _ _ _ safe point located evaluation
      obtain ⟨_, otherSafe, member, equal⟩ := evaluation
      rw [equal]
      exact congrArg (FirstOrder.Values.lawMeasure .prob result)
        ((Safe.meaningOn_coherent _ otherSafe safe member (located ▸ point.property)).trans
          (congrArg
            (fun inside => Safe.meaningOn (Syntax.Core.Phrase.memRec key order rank body) _ safe
              inside)
            (Subtype.ext located.symm)))
  | mem key body bodyInduction =>
      intro environment result γ _ _ safe point located evaluation
      obtain ⟨family, bodyEval, product⟩ := evaluation
      refine product.ext
        ((LawOn.lawMeasure_memOn key body safe result point).congr_laws fun value => ?_)
      exact (bodyInduction (Safe.mem_body safe) _ (congrArg (Prod.mk _) located)
        (bodyEval value)).symm
  | vmap values body _ bodyInduction =>
      intro environment result γ _ _ safe point located evaluation
      obtain ⟨argumentType, pure, factors, bodyEval, equal⟩ := evaluation
      rw [equal]
      refine (LawOn.lawMeasure_vmapOn values body safe result point factors fun index => ?_).symm
      exact bodyInduction (Safe.FirstOrder.FirstOrderInterpretation.vmap_body_safe safe) _
        (lane_located argumentType pure
          (Safe.FirstOrder.FirstOrderInterpretation.vmap_values_safe safe) point located index)
        (bodyEval index)
  | promote body induction =>
      intro _ result _ _ _ safe point located evaluation
      rw [LawOn.lawMeasure_promoteOn body safe (Safe.promote_body safe) result point]
      exact induction (Safe.promote_body safe) point located evaluation.1
  | fail =>
      intro _ result _ _ _ safe point _ evaluation
      rw [evaluation, LawOn.lawMeasure_failOn safe result point]
  | fix init body =>
      intro _ result _ _ _ safe point located evaluation
      obtain ⟨_, otherSafe, member, equal⟩ := evaluation
      rw [equal]
      exact congrArg (FirstOrder.Values.lawMeasure .sfin result)
        ((Safe.meaningOn_coherent _ otherSafe safe member (located ▸ point.property)).trans
          (congrArg (fun inside => Safe.meaningOn (Syntax.Core.Phrase.fix init body) _ safe inside)
            (Subtype.ext located.symm)))
  | rankFix order rank init body =>
      intro _ result _ _ _ safe point located evaluation
      obtain ⟨_, otherSafe, member, equal⟩ := evaluation
      rw [equal]
      exact congrArg (FirstOrder.Values.lawMeasure _ result)
        ((Safe.meaningOn_coherent _ otherSafe safe member (located ▸ point.property)).trans
          (congrArg
            (fun inside => Safe.meaningOn (Syntax.Core.Phrase.rankFix order rank init body) _ safe
              inside)
            (Subtype.ext located.symm)))
  | foldM initial step rows initialInduction stepInduction _ =>
      intro environment result γ _ _ safe point located evaluation
      obtain ⟨elementType, pure, initMeasure, stepKernels, initEval, stepEval, equal⟩ := evaluation
      have initEq := initialInduction safe.foldM_initial point located initEval
      subst initEq
      have decoded := rows_read elementType pure safe.foldM_rows point located
      rw [equal, ← decoded]
      refine (LawOn.lawMeasure_foldMOn initial step rows safe elementType result point stepKernels
          fun item mem current => ?_).symm
      rw [decoded] at mem
      exact stepInduction
        (environment := Carrier.Space.FirstOrderContext.cons elementType
          (Carrier.Space.FirstOrderContext.cons result environment))
        (γ := (item, current, γ))
        safe.foldM_step _
        (congrArg (Prod.mk (Space.Comparison.ofAtomic elementType item))
          (congrArg (Prod.mk (Space.Comparison.ofAtomic result current)) located))
        (stepEval item mem current)
  | force | normalizeTotal =>
      intro _ _ _ _ _ _ _ _ evaluation
      exact False.elim evaluation
  | _ => trivial

private theorem supplies_at {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) : Supplies phrase := by
  induction phrase with
  | ret value =>
      intro pure environment result γ _ safe point located
      have reading : Safe.FirstOrder.FirstOrderInterpretation environment result
          (Syntax.Core.Code.ret value) := ⟨Safe.ret (Safe.of_pure pure _)⟩
      exact ⟨pure,
        by
          rw [LawOn.kernel_eq_meaningOn reading safe point located,
            Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_eval pure]⟩
  | score weight =>
      intro pure environment result γ _ safe point located
      have reading : Safe.FirstOrder.FirstOrderInterpretation environment result
          (Syntax.Core.Code.score weight) := ⟨Safe.score (Safe.of_pure pure _)⟩
      exact ⟨pure,
        by
          rw [LawOn.kernel_eq_meaningOn reading safe point located,
            Safe.FirstOrder.FirstOrderInterpretation.kernel_score_apply reading pure]⟩
  | prim primitive arguments =>
      cases primitive with
      | uniform =>
          cases arguments
          intro _ environment result γ _ safe point located
          have reading : Safe.FirstOrder.FirstOrderInterpretation environment result
              Syntax.Core.Uniform := ⟨Safe.prim _ Safe.argsNil⟩
          exact (LawOn.kernel_eq_meaningOn reading safe point located).trans
            (Safe.FirstOrder.FirstOrderInterpretation.kernel_uniform_apply reading γ)
      | require requirement =>
          cases arguments with
          | argsCons value rest =>
              cases rest
              intro pure environment result γ _ safe point located
              have pure : Syntax.Core.Pure value := pure
              have reading : Safe.FirstOrder.FirstOrderInterpretation environment result
                  (Syntax.Core.Code.require requirement value) :=
                ⟨Safe.require requirement (Safe.of_pure pure _)⟩
              exact ⟨pure,
                (LawOn.kernel_eq_meaningOn reading safe point located).trans
                  (Safe.FirstOrder.FirstOrderInterpretation.kernel_require_apply requirement reading
                    pure γ)⟩
  | lift source induction =>
      intro fragment _ result _ _ safe point located
      show Eval source _ _ _ _
      rw [LawOn.lawMeasure_liftOn source safe result point]
      exact induction fragment (Safe.lift_body safe) point located
  | bind source continuation sourceInduction continuationInduction =>
      intro fragment environment result γ _ safe point located
      obtain ⟨firstType, sourceFragment, continuationFragment⟩ := fragment
      obtain ⟨sourceSafe, _, measurable, bodySafe, mass⟩ := Safe.bind_safe_witness safe
      obtain ⟨reading, readingEq⟩ : ∃ reading : Measure.Kernel firstType.space result.space,
          ∀ value (member : _), reading value =
            FirstOrder.Values.lawMeasure _ result (Safe.meaningOn continuation _ bodySafe ⟨(Space.Comparison.ofAtomic firstType value,
              point.val), member⟩) :=
        ⟨_, LawOn.bindReading_apply continuation measurable bodySafe firstType result point⟩
      refine ⟨firstType, _, reading, sourceInduction sourceFragment sourceSafe point located, ?_,
        LawOn.lawMeasure_bindOn source continuation safe sourceSafe measurable bodySafe mass
          firstType result point reading
          (Measure.Measure.ae_of_forall fun value member => readingEq value member)⟩
      refine (LawOn.bind_enters source sourceSafe measurable mass firstType point).mono
        fun value member => ?_
      rw [readingEq value member]
      exact continuationInduction continuationFragment bodySafe ⟨_, member⟩
        (congrArg (Prod.mk (Space.Comparison.ofAtomic firstType value)) located)
  | sumCases scrutinee first second _ firstInduction secondInduction =>
      intro fragment environment result γ _ safe point located
      obtain ⟨leftType, rightType, pure, firstFragment, secondFragment⟩ := fragment
      have scrutineeSafe := Safe.sumCases_scrutinee safe
      have firstSafe := Safe.sumCases_first safe
      have secondSafe := Safe.sumCases_second safe
      have read := scrutinee_read leftType rightType pure scrutineeSafe point located
      refine ⟨leftType, rightType, pure, ?_⟩
      generalize tagged : Safe.meaningOn scrutinee _ scrutineeSafe point = tag at read
      cases tag with
      | inl value =>
          rw [← read]
          show Eval first (Carrier.Space.FirstOrderContext.cons leftType environment) result
            (Space.Comparison.toAtomic leftType value, γ) _
          rw [LawOn.lawMeasure_sumCasesOn_left scrutinee first second safe scrutineeSafe firstSafe
              result point tagged]
          exact firstInduction firstFragment firstSafe _ (by
            show (value, point.val) =
              (Space.Comparison.ofAtomic leftType (Space.Comparison.toAtomic leftType value),
                FirstOrder.Values.ofAtomicEnvironmentHom environment γ)
            rw [Space.Comparison.ofAtomic_toAtomic, located])
      | inr value =>
          rw [← read]
          show Eval second (Carrier.Space.FirstOrderContext.cons rightType environment) result
            (Space.Comparison.toAtomic rightType value, γ) _
          rw [LawOn.lawMeasure_sumCasesOn_right scrutinee first second safe scrutineeSafe secondSafe
              result point tagged]
          exact secondInduction secondFragment secondSafe _ (by
            show (value, point.val) =
              (Space.Comparison.ofAtomic rightType (Space.Comparison.toAtomic rightType value),
                FirstOrder.Values.ofAtomicEnvironmentHom environment γ)
            rw [Space.Comparison.ofAtomic_toAtomic, located])
  | superpose countable body bodyInduction =>
      intro fragment environment result γ _ safe point located
      refine ⟨fun value =>
          FirstOrder.Values.lawMeasure .sfin result
            (Safe.meaningOn body _ (Safe.superpose_body safe)
              ⟨(Space.Comparison.ofAtomic countable.firstOrder value, point.val), point.property⟩),
        fun value =>
          bodyInduction fragment (Safe.superpose_body safe) _ (congrArg (Prod.mk _) located),
        LawOn.lawMeasure_superposeOn countable body safe result point⟩
  | memRec key order rank body =>
      intro _ _ result _ region safe point located
      exact ⟨region, safe, located ▸ point.property,
        congrArg (FirstOrder.Values.lawMeasure .prob result)
          (congrArg
            (fun inside => Safe.meaningOn (Syntax.Core.Phrase.memRec key order rank body) region
              safe inside)
            (Subtype.ext located))⟩
  | mem key body bodyInduction =>
      intro fragment environment result γ _ safe point located
      exact ⟨_,
        fun value => bodyInduction fragment (Safe.mem_body safe) _ (congrArg (Prod.mk _) located),
        LawOn.lawMeasure_memOn key body safe result point⟩
  | vmap values body _ bodyInduction =>
      intro fragment environment result γ _ safe point located
      obtain ⟨argumentType, pure, bodyFragment⟩ := fragment
      let factors := fun index =>
        LawOn.lawGraded _ result.tensor_element
          (Safe.meaningOn body _ (Safe.FirstOrder.FirstOrderInterpretation.vmap_body_safe safe)
            (Safe.Region.laneMap _
              (Safe.meaningOn values _
                (Safe.FirstOrder.FirstOrderInterpretation.vmap_values_safe safe))
              index point))
      refine ⟨argumentType, pure, factors, fun index => ?_,
        LawOn.lawMeasure_vmapOn values body safe result point factors fun index =>
          LawOn.lawGraded_apply _ _ _ ()⟩
      rw [LawOn.lawGraded_apply]
      exact bodyInduction bodyFragment
        (Safe.FirstOrder.FirstOrderInterpretation.vmap_body_safe safe) _
        (lane_located argumentType pure
          (Safe.FirstOrder.FirstOrderInterpretation.vmap_values_safe safe) point located index)
  | promote body induction =>
      intro fragment _ result _ _ safe point located
      rw [LawOn.lawMeasure_promoteOn body safe (Safe.promote_body safe) result point]
      exact ⟨induction fragment (Safe.promote_body safe) point located, by
        rw [← LawOn.lawMeasure_promoteOn body safe (Safe.promote_body safe) result point]
        exact LawOn.lawMeasure_prob_isProbability result _⟩
  | fail =>
      intro _ _ result _ _ safe point _
      exact LawOn.lawMeasure_failOn safe result point
  | fix init body =>
      intro _ _ result _ region safe point located
      exact ⟨region, safe, located ▸ point.property,
        congrArg (FirstOrder.Values.lawMeasure .sfin result)
          (congrArg
            (fun inside => Safe.meaningOn (Syntax.Core.Phrase.fix init body) region safe inside)
            (Subtype.ext located))⟩
  | rankFix order rank init body =>
      intro _ _ result _ region safe point located
      exact ⟨region, safe, located ▸ point.property,
        congrArg (FirstOrder.Values.lawMeasure _ result)
          (congrArg
            (fun inside => Safe.meaningOn (Syntax.Core.Phrase.rankFix order rank init body) region
              safe inside)
            (Subtype.ext located))⟩
  | foldM initial step rows initialInduction stepInduction _ =>
      intro fragment environment result γ _ safe point located
      obtain ⟨elementType, pure, initialFragment, stepFragment⟩ := fragment
      let stepKernels := LawOn.foldStepReading step safe.foldM_step elementType result point
      have decoded := rows_read elementType pure safe.foldM_rows point located
      refine ⟨elementType, pure, _, stepKernels,
        initialInduction initialFragment safe.foldM_initial point located, ?_, ?_⟩
      · intro item _ current
        rw [LawOn.foldStepReading_apply]
        exact stepInduction
          (environment := Carrier.Space.FirstOrderContext.cons elementType
            (Carrier.Space.FirstOrderContext.cons result environment))
          (γ := (item, current, γ))
          stepFragment safe.foldM_step _
          (congrArg (Prod.mk (Space.Comparison.ofAtomic elementType item))
            (congrArg (Prod.mk (Space.Comparison.ofAtomic result current)) located))
      · rw [← decoded]
        exact LawOn.lawMeasure_foldMOn initial step rows safe elementType result point stepKernels
          fun item _ current => LawOn.foldStepReading_apply step safe.foldM_step elementType result
            point item current
  | normalizeTotal _ =>
      intro _ _ result
      exact False.elim (by cases result.sum_left)
  | force =>
      intro fragment
      exact False.elim fragment
  | _ => trivial

/-- Every output the graph assigns at an input is the code's law on any region
where it is safe, at a point holding the input. -/
@[trust_claim] theorem eval_eq_meaningOn {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    {environment : Carrier.Space.FirstOrderContext context} {result : Syntax.FirstOrder ty}
    {code : Syntax.Core.Code context grade ty} {γ : Syntax.Core.Env Carrier.Base.base context}
    {μ : Measure.Measure result.space} {region : Safe.Region context} (safe : Safe code region)
    (point : region.space.Carrier)
    (located : point.val = FirstOrder.Values.ofAtomicEnvironmentHom environment γ)
    (evaluation : Eval code environment result γ μ) :
    μ = FirstOrder.Values.lawMeasure grade result (Safe.meaningOn code region safe point) :=
  reads_at code safe point located evaluation

/-- In the graph fragment, the code's law on any region where it is safe, at a
point holding an input, is an output there. -/
@[trust_claim] theorem eval_meaningOn {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    {environment : Carrier.Space.FirstOrderContext context} {result : Syntax.FirstOrder ty}
    {code : Syntax.Core.Code context grade ty} (fragment : GraphFragment code)
    {γ : Syntax.Core.Env Carrier.Base.base context} {region : Safe.Region context}
    (safe : Safe code region) (point : region.space.Carrier)
    (located : point.val = FirstOrder.Values.ofAtomicEnvironmentHom environment γ) :
    Eval code environment result γ
      (FirstOrder.Values.lawMeasure grade result (Safe.meaningOn code region safe point)) :=
  supplies_at code fragment safe point located

/-! ### First-order readings -/

/-- A first-order reading's kernel at any input is an output its pointwise
graph assigns there, wherever the code is in the graph fragment, including
recursive code. -/
@[trust_claim] theorem church_adequacy_reading {context : Syntax.Core.Ctx}
    {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    {environment : Carrier.Space.FirstOrderContext context} {result : Syntax.FirstOrder ty}
    {code : Syntax.Core.Code context grade ty}
    (reading : Safe.FirstOrder.FirstOrderInterpretation environment result code)
    (γ : Syntax.Core.Env Carrier.Base.base context) (fragment : GraphFragment code) :
    Eval code environment result γ (reading.kernel γ) := by
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_apply, Safe.Meaning.meaning_apply]
  exact eval_meaningOn fragment reading.safe
    ⟨FirstOrder.Values.ofAtomicEnvironmentHom environment γ, trivial⟩ rfl

/-- An output at an input is the reading's kernel there. -/
@[trust_claim] theorem church_adequacy_reading_unique {context : Syntax.Core.Ctx}
    {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    {environment : Carrier.Space.FirstOrderContext context} {result : Syntax.FirstOrder ty}
    {code : Syntax.Core.Code context grade ty}
    (reading : Safe.FirstOrder.FirstOrderInterpretation environment result code)
    {γ : Syntax.Core.Env Carrier.Base.base context} {μ : Measure.Measure result.space}
    (evaluation : Eval code environment result γ μ) : μ = reading.kernel γ :=
  ((eval_eq_meaningOn reading.safe ⟨FirstOrder.Values.ofAtomicEnvironmentHom environment γ, trivial⟩
        rfl evaluation).trans
      (congrArg (FirstOrder.Values.lawMeasure grade result)
        (Safe.Meaning.meaning_apply code reading.safe _).symm)).trans
    (Safe.FirstOrder.FirstOrderInterpretation.kernel_apply reading γ).symm

/-- In the graph fragment, the outputs at an input are exactly the reading's
kernel there. -/
@[trust_claim] theorem church_adequacy_reading_iff {context : Syntax.Core.Ctx}
    {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    {environment : Carrier.Space.FirstOrderContext context} {result : Syntax.FirstOrder ty}
    {code : Syntax.Core.Code context grade ty}
    (reading : Safe.FirstOrder.FirstOrderInterpretation environment result code)
    (γ : Syntax.Core.Env Carrier.Base.base context) (fragment : GraphFragment code)
    (μ : Measure.Measure result.space) : Eval code environment result γ μ ↔ μ = reading.kernel γ :=
  ⟨church_adequacy_reading_unique reading,
    fun same => same ▸ church_adequacy_reading reading γ fragment⟩

/-- A promoted state loop is in the graph fragment whatever its step: the
fragment admits every `fix`, so adequacy covers loops. -/
@[trust_claim] theorem stateLoop_graphed {context : Syntax.Core.Ctx} {state ty : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade} (init : Syntax.Core.Val context state)
    (step : Syntax.Core.Code (state :: context) grade (.sum state ty)) :
    GraphFragment (Syntax.Core.Code.stateLoop init step) :=
  trivial

end RePPL.Ch.Meaning.Reading.Adequacy
