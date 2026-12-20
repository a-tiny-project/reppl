module

public import RePPL.Inference.Density.Densities.Joint
public import Probability.Measure.Kernel.RadonNikodym.Retained
public import RePPL.Inference.Density.Inversions
import RePPL.Inference.Density.Registry
import RePPL.Ch.Syntax.EvalSimp
meta import RePPL.Inference.Density.Registry
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # The density of a bind against a bind of the same shape

`x ← p; k` is weighed against `x ← p'; k'`, with no reference measure on the
result. When the result keeps the bound value, so that a value phrase `recover`
reads it back from the result and the parameters, the density is `p`'s against
`p'` at the recovered value, times `k`'s against `k'` there.

* `Retains` says a program puts its mass where `recover`, read at its result,
  returns a stated value of its environment. It is proved by the program's
  shape: `Retains.ret` at a return whose value `recover` inverts
  (`Ch.Meaning.Inversion.Inverts`, proved by the registered rules of
  `Registry.Inversions`), `Retains.bind` through a further draw.
* `retainedDerivative` is the certificate. Its premises are the two densities,
  the body's requested with the bound value above the parameters
  (`Joint.jointEncode`), and `Retained`: the reference bind puts its mass
  where `recover` reads the bound value, at almost every value it draws.
  `Retains.retained` proves that from the reference's body. Nothing is asked
  of the compared bind: it has a density against the reference's.

The result may lie on a set every product measure calls null, as a returned
`(x, x)` does. No derivative of `recover` appears, because both programs are
pushed through the same return: `return (2 * x - 3)` and `return (exp x)` are
weighed like `return x`, at the value the inversion reads back.

* `sameDerivative` is the base case: a program against itself has density
  one, delivered by `unitRealizer`.
* `retainedRealizer` delivers the certificate's density as Church code: it
  reads the bound value from the point, runs the two density codes there, and
  multiplies.

The kernel fact is Probability's `RadonNikodymDerivative.bindRetained`.
-/

set_option autoImplicit false

namespace RePPL.Inference.Density.Densities.Retained

open Probability.Measure Probability.Measure.Real Probability.Real
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Space.ValueMeasurable Ch.Meaning.Space Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Joint (jointEncode jointEncode_measurable)
open Ch.Meaning.Inversion (Inverts)

section Retention

variable {context scope : Ctx} {kept result : Ty} {grade : Grade}
  {environment : FirstOrderContext context}

/-- A program puts its mass where `recover`, read at its result above the
parameters `outer` of its environment, returns `expected` of its environment. -/
def Retains {scopeType : FirstOrderContext scope} {resultType : FirstOrder result}
    {program : Code scope grade result}
    (interpretation : FirstOrderInterpretation scopeType resultType program)
    (expected : Env base scope → kept.denote base) (outer : Env base scope → Env base context)
    (recover : Phrase (result :: context) (.val kept)) (pure : Pure recover) : Prop :=
  ∀ input, (interpretation.kernel input).AE fun point =>
    recover.eval base pure (point, outer input) = expected input

/-- A return retains what `recover` reads from its value: `recover` inverts
the value, starting from the result itself. -/
theorem Retains.ret {scopeType : FirstOrderContext scope} {resultType : FirstOrder result}
    {value : Phrase scope (.val result)} {valuePure : Pure value}
    (interpretation : FirstOrderInterpretation scopeType resultType (.ret value))
    {expected : Env base scope → kept.denote base} {outer : Env base scope → Env base context}
    {recover : Phrase (result :: context) (.val kept)} {pure : Pure recover}
    {headPure : Pure (Phrase.var (Var.head : Var (result :: context) result))}
    (inverse : Inverts value valuePure expected outer (.var .head) headPure recover pure) :
    Retains interpretation expected outer recover pure := by
  intro input
  rw [FirstOrderInterpretation.kernel_ret_eval valuePure interpretation input]
  exact Measure.ae_dirac_of_point (resultType.singleton_measurable _) (inverse input _ (by simp only [phrase_eval]; rfl))

/-- A bind retains what its body retains at every drawn value. -/
theorem Retains.bind {scopeType : FirstOrderContext scope} {resultType : FirstOrder result}
    {drawn : Ty} {left : Grade} (drawnType : FirstOrder drawn) (keptType : FirstOrder kept)
    {source : Code scope left drawn} {body : Code (drawn :: scope) grade result}
    (interpretation : FirstOrderInterpretation scopeType resultType (.bind source body))
    (bodyInterpretation : FirstOrderInterpretation (FirstOrderContext.cons drawnType scopeType)
      resultType body)
    {expected : Env base scope → kept.denote base} {outer : Env base scope → Env base context}
    {recover : Phrase (result :: context) (.val kept)} {pure : Pure recover}
    (recoverMeasurable : ValueMeasurable (FirstOrderContext.cons resultType environment) keptType
      recover pure)
    (retained : Retains bodyInterpretation (fun pair => expected pair.2)
      (fun pair => outer pair.2) recover pure) :
    Retains interpretation expected outer recover pure := by
  intro input
  rw [FirstOrderInterpretation.kernel_bind_apply drawnType interpretation bodyInterpretation input]
  refine Measure.ae_bind ?_ (Measure.ae_of_forall fun _ => trivial) fun value _ =>
    retained (value, input)
  exact resultType.space.complement
    (MeasurableMap.comp recoverMeasurable
      (Space.pair_measurable (MeasurableMap.identity resultType.space)
        (MeasurableMap.constant resultType.space environment.space (outer input)))
      (keptType.singleton_measurable (expected input)))

end Retention

section Certificate

variable {α : Type} {source : Space α} {context : Ctx} {first second : Ty}
  {environment : FirstOrderContext context}
  {left right leftReference rightReference : Grade}
  {firstProgram : Code context left first} {body : Code (first :: context) right second}
  {firstProposal : Code context leftReference first}
  {bodyProposal : Code (first :: context) rightReference second}

/-- The reference bind puts its mass where `recover` reads the bound value: at
almost every value the reference draws, at almost every result of its body. -/
def Retained {firstType : FirstOrder first} {result : FirstOrder second}
    (firstReference : FirstOrderInterpretation environment firstType firstProposal)
    (bodyReference : FirstOrderInterpretation (FirstOrderContext.cons firstType environment)
      result bodyProposal)
    (encode : α → Env base context) (recover : Phrase (second :: context) (.val first))
    (pure : Pure recover) : Prop :=
  ∀ parameter, (firstReference.kernel (encode parameter)).AE fun value =>
    (bodyReference.kernel (value, encode parameter)).AE fun point =>
      recover.eval base pure (point, encode parameter) = value

/-- A body that retains its bound value at every value does so at almost
every one, whatever draws it. -/
theorem Retains.retained {firstType : FirstOrder first} {result : FirstOrder second}
    (firstReference : FirstOrderInterpretation environment firstType firstProposal)
    {bodyReference : FirstOrderInterpretation (FirstOrderContext.cons firstType environment)
      result bodyProposal}
    (encode : α → Env base context) {recover : Phrase (second :: context) (.val first)}
    {pure : Pure recover}
    (retains : Retains bodyReference (fun pair => pair.1) (fun pair => pair.2) recover pure) :
    Retained firstReference bodyReference encode recover pure :=
  fun parameter => Measure.ae_of_forall fun value => retains (value, encode parameter)

/-- The bound value read back from the result and the parameters. -/
noncomputable def recovered (encode : α → Env base context) (recover : Phrase (second :: context) (.val first))
    (pure : Pure recover) : α × second.denote base → first.denote base :=
  fun pair => recover.eval base pure (pair.2, encode pair.1)

/-- The density of a bind that keeps its bound value: the bound value's
density at the recovered value, times the body's there. The recovery phrase
comes first, so a rule stated at this density is matched from the phrase's
type before either density is read. -/
noncomputable def retainedReading (encode : α → Env base context)
    (recover : Phrase (second :: context) (.val first)) (pure : Pure recover)
    (outerDensity : α → first.denote base → ENNReal)
    (innerDensity : α × first.denote base → second.denote base → ENNReal) :
    α → second.denote base → ENNReal :=
  Kernel.retainedDensity outerDensity innerDensity (recovered encode recover pure)

/-- A bind whose result keeps its bound value has, against a bind of the same
shape, the product of the two parts' densities at the recovered value. -/
@[church]
noncomputable def retainedDerivative (firstType : FirstOrder first) {result : FirstOrder second}
    (interpretation : FirstOrderInterpretation environment result (.bind firstProgram body))
    (referenceInterpretation : FirstOrderInterpretation environment result
      (.bind firstProposal bodyProposal))
    (firstInterpretation : FirstOrderInterpretation environment firstType firstProgram)
    (firstReference : FirstOrderInterpretation environment firstType firstProposal)
    (bodyInterpretation : FirstOrderInterpretation (FirstOrderContext.cons firstType environment)
      result body)
    (bodyReference : FirstOrderInterpretation (FirstOrderContext.cons firstType environment)
      result bodyProposal)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    (outer : Kernel.RadonNikodymDerivative (firstInterpretation.kernel.precomp encode measurable)
      (firstReference.kernel.precomp encode measurable))
    (inner : Kernel.RadonNikodymDerivative
      (bodyInterpretation.kernel.precomp (jointEncode encode)
        (jointEncode_measurable firstType measurable))
      (bodyReference.kernel.precomp (jointEncode encode)
        (jointEncode_measurable firstType measurable)))
    (recover : Phrase (second :: context) (.val first)) {pure : Pure recover}
    (recoverMeasurable : ValueMeasurable (FirstOrderContext.cons result environment) firstType
      recover pure)
    (retained : Retained firstReference bodyReference encode recover pure) :
    Kernel.RadonNikodymDerivative (interpretation.kernel.precomp encode measurable)
      (referenceInterpretation.kernel.precomp encode measurable) :=
  let certificate := Kernel.RadonNikodymDerivative.bindRetained
    (composed := interpretation.kernel.precomp encode measurable)
    (composedReference := referenceInterpretation.kernel.precomp encode measurable)
    (fun input =>
      (FirstOrderInterpretation.kernel_bind_apply firstType interpretation bodyInterpretation
        (encode input)).trans
        (congrArg (Measure.bind _) (Kernel.ext fun _ => rfl)))
    (fun input =>
      (FirstOrderInterpretation.kernel_bind_apply firstType referenceInterpretation bodyReference
        (encode input)).trans
        (congrArg (Measure.bind _) (Kernel.ext fun _ => rfl)))
    outer inner (recovered encode recover pure)
    (MeasurableMap.comp recoverMeasurable (jointEncode_measurable result measurable))
    retained
  { density := retainedReading encode recover pure outer.density inner.density
    density_measurable := certificate.density_measurable
    reconstruct := certificate.reconstruct }

end Certificate

section Same

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}
  {environment : FirstOrderContext context}

/-- The density of a law against itself. -/
noncomputable def unitDensity {β : Type} : α → β → ENNReal := fun _ _ => ENNReal.one

/-- A program's law has density one against itself. The two interpretations
are of one program, so they have one kernel. -/
noncomputable def sameDerivative {grade : Grade} {program : Code context grade ty}
    {result : FirstOrder ty}
    (interpretation referenceInterpretation : FirstOrderInterpretation environment result program)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative (interpretation.kernel.precomp encode measurable)
      (referenceInterpretation.kernel.precomp encode measurable) where
  density := unitDensity
  density_measurable := ENNRealMeasurable.constant _ _
  reconstruct :=
    (Kernel.RadonNikodymDerivative.identity
      (interpretation.kernel.precomp encode measurable)).reconstruct

/-- The weight one, as a value over any environment. -/
def unitValue : Exact.Plan.ChurchValue environment (.real .nonneg) where
  value := .literal (.real .nonneg) ⟨1, by decide⟩
  evidence := ⟨rfl, ValueMeasurable.literal environment (.real .nonneg) ⟨1, by decide⟩⟩

/-- The unit density as a Church value. -/
@[church]
def unitRealizer {result : FirstOrder ty} {encode : α → Env base context} :
    Core.Request.Realizer (Exact.Plan.churchDensityFamily environment result encode)
      (unitDensity (β := ty.denote base)) where
  exhibit := unitValue
  realization := fun _ _ => by
    simp only [Exact.Plan.ChurchValue.eval, unitValue, unitDensity, phrase_eval]
    exact ENNReal.ofRat_one

/-- The unit density as Church code. -/
@[church, macro_inline]
def unitCodeRealizer {result : FirstOrder ty} {encode : α → Env base context} :
    Core.Request.Realizer (Exact.Deterministic.churchDensityCode environment result encode)
      (unitDensity (β := ty.denote base)) :=
  Exact.Deterministic.densityValueRealizer unitRealizer

end Same

section Realizer

variable {α : Type} {context : Ctx} {first second : Ty} {environment : FirstOrderContext context}

open Joint (beneathThree beneathThree_eval)

/-- The density's code: read the bound value from the point, run the bound
value's density code there and the body's at both, and multiply. -/
def retainedDensityCode (recover : Phrase (second :: context) (.val first))
    (outerCode : Code (first :: context) .prob (.real .nonneg))
    (innerCode : Code (second :: first :: context) .prob (.real .nonneg)) :
    Code (second :: context) .prob (.real .nonneg) :=
  ch% point ⊢ do
    let value ← (Code.ret recover : Code (second :: context) .prob first)
    let outerWeight ← outerCode.rename (Renaming.lift (Renaming.weaken _))
    let valueAgain ← pure value
    let pointAgain ← pure point
    let innerWeight ← innerCode.rename (Renaming.lift (Renaming.lift beneathThree))
    pure (outerWeight * innerWeight)

section Interpretation

variable {firstType : FirstOrder first} {secondType : FirstOrder second}
  {recover : Phrase (second :: context) (.val first)} (recoverPure : Pure recover)
  {outerCode : Code (first :: context) .prob (.real .nonneg)}
  {innerCode : Code (second :: first :: context) .prob (.real .nonneg)}
  (outerInner : FirstOrderInterpretation (FirstOrderContext.cons firstType environment)
    (.real .nonneg) outerCode)
  (innerInner : FirstOrderInterpretation
    (FirstOrderContext.cons secondType (FirstOrderContext.cons firstType environment))
    (.real .nonneg) innerCode)

include recoverPure outerInner innerInner in
/-- The interpretation of the density's code. Its returns read pure values. -/
theorem retainedDensityInterpretation :
    FirstOrderInterpretation (FirstOrderContext.cons secondType environment)
      (.real .nonneg) (retainedDensityCode recover outerCode innerCode) :=
  FirstOrderInterpretation.bind (a := firstType) (FirstOrderInterpretation.ret recoverPure)
    ((outerInner.rename (Renaming.lift (Renaming.weaken _)) _).bind
      (FirstOrderInterpretation.bind (a := firstType)
        (FirstOrderInterpretation.ret (by exact firstType.total))
        (FirstOrderInterpretation.bind (a := secondType)
          (FirstOrderInterpretation.ret (by exact secondType.total))
          ((innerInner.rename (Renaming.lift (Renaming.lift beneathThree)) _).bind
            (FirstOrderInterpretation.ret rfl)))))

/-- When both density codes return weights at the recovered value, the code
returns their product. -/
theorem retainedDensityInterpretation_apply
    {outerWeight innerWeight : (Ty.real .nonneg).denote base}
    (point : second.denote base) (input : Env base context)
    (outerLaw : outerInner.kernel (recover.eval base recoverPure (point, input), input) =
      Measure.dirac (FirstOrder.real .nonneg).space outerWeight)
    (innerLaw : innerInner.kernel
        (point, (recover.eval base recoverPure (point, input), input)) =
      Measure.dirac (FirstOrder.real .nonneg).space innerWeight) :
    (retainedDensityInterpretation (environment := environment) (firstType := firstType)
          (secondType := secondType) recoverPure outerInner innerInner).kernel
        (point, input) =
      Measure.dirac (FirstOrder.real .nonneg).space (NNReal.mul outerWeight innerWeight) := by
  refine (FirstOrderInterpretation.kernel_bind_point firstType _
      (FirstOrderInterpretation.ret recoverPure)
      ((outerInner.rename (Renaming.lift (Renaming.weaken _)) _).bind
        (FirstOrderInterpretation.bind (a := firstType)
          (FirstOrderInterpretation.ret (by exact firstType.total))
          (FirstOrderInterpretation.bind (a := secondType)
            (FirstOrderInterpretation.ret (by exact secondType.total))
            ((innerInner.rename (Renaming.lift (Renaming.lift beneathThree)) _).bind
              (FirstOrderInterpretation.ret rfl)))))
      (FirstOrderInterpretation.kernel_ret_eval recoverPure _ _)).trans
    ?_
  refine (FirstOrderInterpretation.kernel_bind_point (FirstOrder.real .nonneg) _
      (outerInner.rename (Renaming.lift (Renaming.weaken _)) _)
      (FirstOrderInterpretation.bind (a := firstType)
        (FirstOrderInterpretation.ret (by exact firstType.total))
        (FirstOrderInterpretation.bind (a := secondType)
          (FirstOrderInterpretation.ret (by exact secondType.total))
          ((innerInner.rename (Renaming.lift (Renaming.lift beneathThree)) _).bind
            (FirstOrderInterpretation.ret rfl))))
      (value := outerWeight) ?_).trans
    ?_
  · refine (FirstOrderInterpretation.kernel_rename outerInner _ _ _).trans ?_
    rw [Renaming.eval_lift, Renaming.eval_weaken]
    exact outerLaw
  refine (FirstOrderInterpretation.kernel_bind_point firstType _
      (FirstOrderInterpretation.ret (by exact firstType.total))
      (FirstOrderInterpretation.bind (a := secondType)
        (FirstOrderInterpretation.ret (by exact secondType.total))
        ((innerInner.rename (Renaming.lift (Renaming.lift beneathThree)) _).bind
          (FirstOrderInterpretation.ret rfl)))
      (FirstOrderInterpretation.kernel_ret_eval (by exact firstType.total) _ _)).trans
    ?_
  refine (FirstOrderInterpretation.kernel_bind_point secondType _
      (FirstOrderInterpretation.ret (by exact secondType.total))
      ((innerInner.rename (Renaming.lift (Renaming.lift beneathThree)) _).bind
        (FirstOrderInterpretation.ret rfl))
      (FirstOrderInterpretation.kernel_ret_eval (by exact secondType.total) _ _)).trans
    ?_
  refine (FirstOrderInterpretation.kernel_bind_point (FirstOrder.real .nonneg) _
      (innerInner.rename (Renaming.lift (Renaming.lift beneathThree)) _)
      (FirstOrderInterpretation.ret rfl) (value := innerWeight) ?_).trans
    ?_
  · refine (FirstOrderInterpretation.kernel_rename innerInner _ _ _).trans ?_
    rw [Renaming.eval_lift, Renaming.eval_lift, beneathThree_eval]
    simp only [phrase_eval, Var.get]
    exact innerLaw
  exact (FirstOrderInterpretation.kernel_ret_eval
      (by exact rfl) _ _).trans (by simp only [phrase_eval, Var.get, BinaryOp.eval] <;> rfl)

end Interpretation

/-- The two density codes, run at the recovered value and multiplied, deliver
the density of a bind that keeps its bound value. -/
@[church, macro_inline]
def retainedRealizer {firstType : FirstOrder first} {result : FirstOrder second}
    {encode : α → Env base context}
    {outerDensity : α → first.denote base → ENNReal}
    {innerDensity : α × first.denote base → second.denote base → ENNReal}
    {recover : Phrase (second :: context) (.val first)} {pure : Pure recover}
    (outerRealizer : Core.Request.Realizer
      (Exact.Deterministic.churchDensityCode environment firstType encode) outerDensity)
    (innerRealizer : Core.Request.Realizer
      (Exact.Deterministic.churchDensityCode
        (FirstOrderContext.cons firstType environment) result (jointEncode encode))
      innerDensity) :
    Core.Request.Realizer (Exact.Deterministic.churchDensityCode environment result encode)
      (retainedReading encode recover pure outerDensity innerDensity) where
  exhibit := retainedDensityCode recover outerRealizer.exhibit innerRealizer.exhibit
  realization := by
    obtain ⟨outerWeight, ⟨outerInner, outerLaw⟩, outerAgreement⟩ := outerRealizer.realization
    obtain ⟨innerWeight, ⟨innerInner, innerLaw⟩, innerAgreement⟩ := innerRealizer.realization
    refine ⟨fun pair =>
        NNReal.mul (outerWeight (pair.1, recovered encode recover pure pair))
          (innerWeight ((pair.1, recovered encode recover pure pair), pair.2)),
      ⟨retainedDensityInterpretation (environment := environment) (firstType := firstType)
          (secondType := result) pure outerInner innerInner,
        fun pair => ?_⟩,
      ?_⟩
    · exact retainedDensityInterpretation_apply (environment := environment)
        (firstType := firstType) (secondType := result) pure outerInner innerInner pair.2
        (encode pair.1) (outerLaw (pair.1, recovered encode recover pure pair))
        (innerLaw ((pair.1, recovered encode recover pure pair), pair.2))
    · intro parameter point
      refine (ENNReal.finite_mul_finite _ _).symm.trans ?_
      rw [outerAgreement, innerAgreement]
      rfl

end Realizer

section Extensions

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space
open Ch.Meaning.Inversion Probability.Measure Probability.Real
open Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)

theorem Retains.lift {context scope : Ctx} {kept result : Ty}
    {scopeType : FirstOrderContext scope} {resultType : FirstOrder result}
    {source : Code scope .prob result}
    (interpretation : FirstOrderInterpretation scopeType resultType (.lift source))
    {expected : Env base scope → kept.denote base}
    {outer : Env base scope → Env base context}
    {recover : Phrase (result :: context) (.val kept)} {pure : Pure recover}
    (body : Retains (⟨interpretation.safe.lift_body⟩ :
      FirstOrderInterpretation scopeType resultType source) expected outer recover pure) :
    Retains interpretation expected outer recover pure := by
  intro input
  rw [FirstOrderInterpretation.kernel_lift_apply]
  exact body input

theorem Retains.promote {context scope : Ctx} {kept result : Ty}
    {scopeType : FirstOrderContext scope} {resultType : FirstOrder result}
    {source : Code scope .sfin result}
    (interpretation : FirstOrderInterpretation scopeType resultType (.promote source))
    {expected : Env base scope → kept.denote base}
    {outer : Env base scope → Env base context}
    {recover : Phrase (result :: context) (.val kept)} {pure : Pure recover}
    (body : Retains (⟨interpretation.safe.promote_body⟩ :
      FirstOrderInterpretation scopeType resultType source) expected outer recover pure) :
    Retains interpretation expected outer recover pure := by
  intro input
  rw [FirstOrderInterpretation.kernel_promote_apply interpretation
    (⟨interpretation.safe.promote_body⟩ : FirstOrderInterpretation scopeType resultType source) input]
  exact body input

theorem Retains.score {context scope : Ctx} {kept : Ty}
    {scopeType : FirstOrderContext scope}
    {weight : Val scope (.real .nonneg)} {weightPure : Pure weight}
    (interpretation : FirstOrderInterpretation scopeType .unit (.score weight))
    {expected : Env base scope → kept.denote base}
    {outer : Env base scope → Env base context}
    {recover : Phrase (.unit :: context) (.val kept)} {pure : Pure recover}
    {unitPure : Pure (.unit : Val scope .unit)}
    {headPure : Pure (.var .head : Val (.unit :: context) .unit)}
    (inverse : Inverts (.unit : Val scope .unit) unitPure expected outer
      (.var .head) headPure recover pure) :
    Retains interpretation expected outer recover pure := by
  intro input
  rw [FirstOrderInterpretation.kernel_score_apply interpretation weightPure input]
  change (Measure.smul _ (Measure.dirac FirstOrder.unit.space ()))
    (Set.complement fun point => recover.eval base pure (point, outer input) = expected input) =
    ENNReal.zero
  have recovered : recover.eval base pure ((), outer input) = expected input :=
    inverse input () rfl
  refine Measure.NullSet.mono ((Measure.smul _ (Measure.dirac FirstOrder.unit.space ())).null_empty)
    fun point failure => ?_
  cases point
  exact failure recovered

theorem Retains.condition {context scope : Ctx} {kept result : Ty}
    {scopeType : FirstOrderContext scope} {resultType : FirstOrder result}
    {source : Code scope .prob result} {likelihood : Val (result :: scope) (.real .nonneg)}
    (interpretation : FirstOrderInterpretation scopeType resultType (Code.condition source likelihood))
    {likelihoodPure : Pure likelihood}
    {expected : Env base scope → kept.denote base}
    {outer : Env base scope → Env base context}
    {recover : Phrase (result :: context) (.val kept)} {pure : Pure recover}
    (body : Retains (⟨interpretation.safe.bind_source⟩ :
      FirstOrderInterpretation scopeType resultType source) expected outer recover pure) :
    Retains interpretation expected outer recover pure := by
  intro input
  let scored : FirstOrderInterpretation (.cons resultType scopeType) .unit (.score likelihood) :=
    ⟨Meaning.Safe.score (Meaning.Safe.of_pure likelihoodPure _)⟩
  let tailMeaning : FirstOrderInterpretation (.cons resultType scopeType) resultType
      (Code.bind (.score likelihood) (.ret (.var (.tail .head)))) :=
    scored.bind (FirstOrderInterpretation.ret resultType.total)
  rw [FirstOrderInterpretation.kernel_condition_apply interpretation
    (⟨interpretation.safe.bind_source⟩ : FirstOrderInterpretation scopeType resultType source)
    tailMeaning likelihoodPure input]
  exact Measure.AbsolutelyContinuous.ae (Measure.absolutelyContinuous_withDensity _ _) (body input)

theorem Retains.sumCases {context scope : Ctx} {kept left right result : Ty} {grade : Grade}
    {scopeType : FirstOrderContext scope} {resultType : FirstOrder result}
    (leftType : FirstOrder left) (rightType : FirstOrder right)
    {scrutinee : Val scope (.sum left right)} {scrutineePure : Pure scrutinee}
    {first : Code (left :: scope) grade result} {second : Code (right :: scope) grade result}
    (interpretation : FirstOrderInterpretation scopeType resultType (.sumCases scrutinee first second))
    (firstInterpretation : FirstOrderInterpretation (.cons leftType scopeType) resultType first)
    (secondInterpretation : FirstOrderInterpretation (.cons rightType scopeType) resultType second)
    {expected : Env base scope → kept.denote base}
    {outer : Env base scope → Env base context}
    {recover : Phrase (result :: context) (.val kept)} {pure : Pure recover}
    (onLeft : Retains firstInterpretation (fun pair => expected pair.snd)
      (fun pair => outer pair.snd) recover pure)
    (onRight : Retains secondInterpretation (fun pair => expected pair.snd)
      (fun pair => outer pair.snd) recover pure) :
    Retains interpretation expected outer recover pure := by
  intro input
  rw [FirstOrderInterpretation.kernel_sumCases_apply leftType rightType interpretation
    firstInterpretation secondInterpretation scrutineePure input]
  cases scrutinee.eval base scrutineePure input with
  | inl value => exact onLeft (value, input)
  | inr value => exact onRight (value, input)

end Extensions

end RePPL.Inference.Density.Densities.Retained

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
