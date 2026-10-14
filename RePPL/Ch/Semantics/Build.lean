import RePPL.Ch.Semantics.List
import RePPL.Ch.Semantics.Keys
import RePPL.Ch.Semantics.Interpretation
import RePPL.Ch.Semantics.Loop
import RePPL.Ch.Semantics.FirstOrderDecision
import RePPL.Refinement
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! Reflecting a continuous Church program into its interpretation.

`Interpretation.build?` is the continuous analogue of `reflectFinite`. One
structural fold walks the typed source and returns, at a computation, the
interpretation as a `Refinement`: a premise type and a reconstruction
function. The fold descends at every constructor the continuous semantic graph
gives a clause, so the premise it leaves is the evidence the graph itself
demands and nothing else.

A `normalize` node asks `Meaning.NormalizeReady`: its source's mass is finite
and nonzero at every input. That is an analytic fact about the source that no
total reflector supplies, so the fold leaves it as the node's premise. A law
that reads a normalized kernel at one input asks normalizability at that input
alone. Every other clause of the fragment is discharged here: value
measurability is decided from the value's own syntax, and a first-order carrier
is decided from its type.

A constructor the fold does not descend at leaves `Refinement.identity`, whose
premise is the whole result. That is a typed hole, not a refusal, so a later
semantic rule fills it without changing the shape of this module. `superpose`
was such a hole and is one no longer: its arm needs no carrier lookup, because
`Countable.firstOrder` proves every countable index first order, and it adds no
premise of its own, because a superposition leaves the grade at `.sfin`.
`recur` is no longer a hole either. A guarded loop asks for its attempt's
interpretation and positive acceptance. Any other positive body asks for its
children and, at probability grade, `AlmostSureRecur`.
-/

set_option autoImplicit false

namespace RePPL.Ch.Semantics

open Problib.Measure Problib.Measure.Real Problib.Real

/-- A pure source value together with its measurability. Both fields are
propositions, so the pair is the smallest datum a `Meaning` constructor takes. -/
structure ValueEvidence {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (value : context ⊢ ty) : Type where
  pure : Pure value
  measurable : ValueMeasurable environment result value pure

namespace Build

/-- Combine two plans and keep both premises, in source order. -/
def pairWith {First Second Target : Type} (combine : First → Second → Target)
    (first : Refinement.{1, 1} First) (second : Refinement.{1, 1} Second) :
    Refinement.{1, 1} Target :=
  (first.pair second).map fun bundle => combine bundle.1 bundle.2

/-- Combine three plans and keep every premise, in source order. -/
def tripleWith {First Second Third Target : Type}
    (combine : First → Second → Third → Target) (first : Refinement.{1, 1} First)
    (second : Refinement.{1, 1} Second) (third : Refinement.{1, 1} Third) :
    Refinement.{1, 1} Target :=
  ((first.pair second).pair third).map fun bundle =>
    combine bundle.1.1 bundle.1.2 bundle.2

end Build

/-- A code for an atom, injective by the pairing bijection on its characters. -/
private def atomCode : List Char → Nat
  | [] => 0
  | head :: tail => Problib.Countable.Pair.encode (head.toNat, atomCode tail) + 1

private theorem atomCode_injective : (left right : List Char) →
    atomCode left = atomCode right → left = right
  | [], [], _ => rfl
  | [], _ :: _, equal => by simp [atomCode] at equal
  | _ :: _, [], equal => by simp [atomCode] at equal
  | head :: tail, other :: rest, equal => by
    have pairs := Problib.Countable.Pair.encode_injective (Nat.succ.inj equal)
    rw [Char.toNat_inj.mp (Prod.mk.inj pairs).1,
      atomCode_injective tail rest (Prod.mk.inj pairs).2]

private theorem atomEq_pure {context : Ctx} {left right : context ⊢ String}
    (leftPure : Pure left) (rightPure : Pure right) : Pure (Phrase.atomEq left right) :=
  Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩

/-- Atom equality is measurable. The atoms are countable, so the set where two
measurable atoms agree is the union, over codes, of the inputs where both take
the atom with that code. -/
@[trust_claim] theorem ValueMeasurable.atomEq {context : Ctx} {environment : FirstOrderContext context}
    {left right : context ⊢ String} {leftPure : Pure left} {rightPure : Pure right}
    (leftMeasurable : ValueMeasurable environment .atom left leftPure)
    (rightMeasurable : ValueMeasurable environment .atom right rightPure) :
    ValueMeasurable environment .bool (.atomEq left right) (atomEq_pure leftPure rightPure) := by
  let agree : Set (Env base context) := fun input =>
    left.eval base leftPure input = right.eval base rightPure input
  have union : agree = Set.iUnion fun code =>
      Set.inter (Set.preimage (left.eval base leftPure) fun atom => atomCode atom.toList = code)
        (Set.preimage (right.eval base rightPure) fun atom => atomCode atom.toList = code) := by
    apply Set.ext
    intro input
    exact ⟨fun same =>
        ⟨_, rfl, congrArg (fun atom : String => atomCode atom.toList) same.symm⟩,
      fun ⟨_, first, second⟩ =>
        String.toList_inj.mp (atomCode_injective _ _ (first.trans second.symm))⟩
  have measurable : environment.space.Measurable agree := by
    rw [union]
    exact environment.space.iUnion fun code =>
      environment.space.inter (leftMeasurable trivial) (rightMeasurable trivial)
  have same : (Phrase.atomEq left right).eval base (atomEq_pure leftPure rightPure) =
      boolIndicator agree := by
    funext input
    show (String.decEq _ _).decide = @decide _ (Classical.propDecidable _)
    exact decide_eq_decide.mpr Iff.rfl
  have indicator : MeasurableMap environment.space (Space.discrete Bool) (boolIndicator agree) :=
    boolIndicator_measurable measurable
  unfold ValueMeasurable
  rw [same]
  exact fun {set} => indicator (set := set)

/-- A redex of an abstraction evaluates to its body at the argument and the
captured environment. -/
@[trust_claim] theorem Phrase.eval_beta {context : Ctx} {argument result : Ty}
    {body : (context, argument) ⊢ result} {value : context ⊢ argument}
    (pure : Pure (Phrase.app (.lam body) value)) (input : Env base context) :
    (Phrase.app (.lam body) value).eval base pure input =
      body.eval base (Pure.right (Pure.right (Pure.left pure)))
        (value.eval base (Pure.right pure) input, input) :=
  rfl

private theorem beta_pure {context : Ctx} {argument result : Ty}
    {body : (context, argument) ⊢ result} {value : context ⊢ argument}
    (argumentType : FirstOrder argument) (resultType : FirstOrder result)
    (bodyPure : Pure body) (valuePure : Pure value) : Pure (Phrase.app (.lam body) value) :=
  Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨argumentType.total,
      Bool.and_eq_true_iff.mpr ⟨resultType.total, bodyPure⟩⟩, valuePure⟩

/-- A redex of an abstraction over a first-order argument is measurable when its
body is, at the extended environment, and its argument is (`Phrase.eval_beta`). -/
@[trust_claim] theorem ValueMeasurable.beta {context : Ctx} {environment : FirstOrderContext context}
    {argument result : Ty} {argumentType : FirstOrder argument} {resultType : FirstOrder result}
    {body : (context, argument) ⊢ result} {value : context ⊢ argument}
    {bodyPure : Pure body} {valuePure : Pure value}
    (bodyMeasurable :
      ValueMeasurable (FirstOrderContext.cons argumentType environment) resultType body bodyPure)
    (valueMeasurable : ValueMeasurable environment argumentType value valuePure) :
    ValueMeasurable environment resultType (Phrase.app (.lam body) value)
      (beta_pure argumentType resultType bodyPure valuePure) :=
  MeasurableMap.comp bodyMeasurable
    (Space.pair_measurable valueMeasurable (MeasurableMap.identity environment.space))

/-! ### Recursion premises

A recursive program's premises are goals `derive` reflects: interpretations of
the independent children, their admission, value measurability, and a named
termination fact. The recognizer's own premise is rebuilt from them only in
the reconstruction, so no cast stands in a premise type. -/

namespace Interpretation

/-- The guarded loop asks for its attempt's interpretation, the attempt's
admission, and positive acceptance at every parameter. -/
@[trust_claim] noncomputable def loopPlan {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (attempt : context ⊢ Prob (Option ty)) :
    Refinement.{1, 1} (Interpretation environment result (Code.loop attempt)) :=
  Refinement.dependent (Interpretation environment (.sum .unit result) attempt)
    fun interpretation => Refinement.dependent (attempt.admitted = true) fun admitted =>
      { Premise := Meaning.LoopReady result interpretation.meaning
        reconstruct := Interpretation.loop result interpretation admitted }

end Interpretation

/-- A substitution is measurable when each image is a measurable pure value,
asked one parameter at a time as value evidence `derive` reflects. -/
@[trust_claim] noncomputable def MeasurableSubstitution.build? : {source : Ctx} →
    (sourceEnvironment : FirstOrderContext source) → {target : Ctx} →
    (targetEnvironment : FirstOrderContext target) →
    (substitution : RePPL.Ch.Substitution source target) →
    Refinement.{0, 1} (MeasurableSubstitution sourceEnvironment targetEnvironment substitution)
  | [], _, _, _, _ => Refinement.solved ⟨(fun boundVar => nomatch boundVar),
      (fun boundVar => nomatch boundVar)⟩
  | _ :: _, sourceEnvironment, _, targetEnvironment, substitution =>
      { Premise := PProd
          (ValueEvidence targetEnvironment sourceEnvironment.1 (substitution .head))
          (MeasurableSubstitution.build? sourceEnvironment.2 targetEnvironment
            fun boundVar => substitution (.tail boundVar)).Premise
        reconstruct := fun premise =>
          let rest := (MeasurableSubstitution.build? sourceEnvironment.2 targetEnvironment
            fun boundVar => substitution (.tail boundVar)).reconstruct premise.2
          { pure := by
              intro _ boundVar
              cases boundVar with
              | head => exact premise.1.pure
              | tail other => exact rest.pure other
            measurable := by
              intro _ boundVar
              cases boundVar with
              | head => exact premise.1.measurable
              | tail other => exact rest.measurable other } }

/-- Positive acceptance moves through a measurable substitution: the
substituted attempt accepts at a parameter exactly where the attempt accepts
at the parameter the substitution evaluates to. -/
@[trust_claim] theorem Interpretation.loop_ready_of_accepts_subst {source target : Ctx} {ty : Ty}
    {sourceEnvironment : FirstOrderContext source} (result : FirstOrder ty)
    {attempt : source ⊢ Prob (Option ty)}
    (registered : Interpretation sourceEnvironment (.sum .unit result) attempt)
    (accepts : Interpretation.LoopAccepts result registered)
    {targetEnvironment : FirstOrderContext target}
    (substitution : RePPL.Ch.Substitution source target)
    (evidence : (MeasurableSubstitution.build? sourceEnvironment targetEnvironment
      substitution).Premise)
    (interpretation : Interpretation targetEnvironment (.sum .unit result)
      (attempt.subst substitution)) :
    Meaning.LoopReady result interpretation.meaning :=
  let measurable := (MeasurableSubstitution.build? sourceEnvironment targetEnvironment
    substitution).reconstruct evidence
  Interpretation.loop_ready_of_accepts result
    (registered.subst targetEnvironment substitution measurable)
    (fun input => accepts (substitution.eval base measurable.pure input)) interpretation

namespace PositiveBody

/-- A child that omits the recursive thunk asks for its interpretation and its
admission, which moves its reading to the loop-free graph. Any other child asks
what its open plan asks. -/
@[trust_claim] noncomputable def refineChild
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty)
    {current : Ctx} (scope : RecurScope environment grade ty current)
    {childGrade : Grade} {childTy : Ty} (childResult : FirstOrder childTy)
    (code : Code current childGrade childTy)
    (openPlan : Refinement.{1, 1}
      (recognizeOpen result Derivation.flat code scope childResult).Premise) :
    Refinement.{1, 1} (recognize result Derivation.flat scope childResult code).Premise :=
  match found : Finite.renameOption code scope.drop with
  | some dropped =>
      { Premise := PProd (Interpretation scope.firstOrder childResult dropped)
          (dropped.admitted = true)
        reconstruct := fun premise =>
          cast (congrArg PositiveBodyPlan.Premise (recognize_of_some result Derivation.flat
              scope childResult code dropped found).symm)
            ⟨premise.1.meaning, Derivation.transfer Derivation.flat Derivation.noLoop dropped
              premise.2 premise.1.derivation⟩ }
  | none =>
      openPlan.map (cast (congrArg PositiveBodyPlan.Premise (recognize_of_none result
        Derivation.flat scope childResult code found).symm))

/-- The syntax-indexed motive of the premise refinement. -/
def RefineMotive {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (current : Ctx) :
    (judgment : Judgment) → Phrase current judgment → Type 1
  | .code _ childTy, code =>
      (scope : RecurScope environment grade ty current) →
      (childResult : FirstOrder childTy) →
      Refinement.{1, 1} (recognizeOpen result Derivation.flat code scope childResult).Premise
  | .val _, _ => PUnit
  | .args _, _ => PUnit

/-- Ask for the open recognizer's premise one construct at a time. A bind asks
for both children and a case split for its scrutinee's measurability and both
branches, each as a pair `derive` splits. A call asks nothing, and an
unsupported body asks for the named `UnsupportedRecurBody`. -/
@[trust_claim] noncomputable def refineOpen
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty)
    {current : Ctx} {judgment : Judgment} (phrase : Phrase current judgment) :
    RefineMotive (environment := environment) (grade := grade) result current judgment
      phrase := by
  induction phrase
  case bind source continuation sourceInduction continuationInduction =>
    intro scope childResult
    exact match found : firstOrder? _ with
      | none => Refinement.identity _
      | some firstType =>
          { Premise := PProd
              (refineChild result scope firstType.down source
                (sourceInduction scope firstType.down)).Premise
              (refineChild result (scope.cons firstType.down) childResult continuation
                (continuationInduction (scope.cons firstType.down) childResult)).Premise
            reconstruct := fun premise =>
              cast (congrArg PositiveBodyPlan.Premise (recognizeOpen_bind result
                  Derivation.flat source continuation scope childResult firstType found).symm)
                ((refineChild result scope firstType.down source
                    (sourceInduction scope firstType.down)).reconstruct premise.1,
                  (refineChild result (scope.cons firstType.down) childResult continuation
                    (continuationInduction (scope.cons firstType.down)
                      childResult)).reconstruct premise.2) }
  case sumCases scrutinee first second _ firstInduction secondInduction =>
    intro scope childResult
    exact match leftFound : firstOrder? _, rightFound : firstOrder? _ with
      | some leftType, some rightType =>
          match found : Finite.renameOption scrutinee scope.drop with
          | some dropped =>
              { Premise := PProd
                  (ValueEvidence scope.firstOrder (.sum leftType.down rightType.down) dropped)
                  (PProd
                    (refineChild result (scope.cons leftType.down) childResult first
                      (firstInduction (scope.cons leftType.down) childResult)).Premise
                    (refineChild result (scope.cons rightType.down) childResult second
                      (secondInduction (scope.cons rightType.down) childResult)).Premise)
                reconstruct := fun premise =>
                  cast (congrArg PositiveBodyPlan.Premise (recognizeOpen_sumCases result
                      Derivation.flat scrutinee first second scope childResult leftType
                      rightType leftFound rightFound dropped found).symm)
                    (⟨premise.1.pure, premise.1.measurable⟩,
                      (refineChild result (scope.cons leftType.down) childResult first
                        (firstInduction (scope.cons leftType.down)
                          childResult)).reconstruct premise.2.1,
                      (refineChild result (scope.cons rightType.down) childResult second
                        (secondInduction (scope.cons rightType.down)
                          childResult)).reconstruct premise.2.2) }
          | none => Refinement.identity _
      | _, _ => Refinement.identity _
  all_goals first
    | exact ⟨⟩
    | exact fun _ _ => Refinement.identity _

/-- The recognizer's premise as goals `derive` reflects. -/
@[trust_claim] noncomputable def refine
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty)
    {current : Ctx} (scope : RecurScope environment grade ty current)
    {childGrade : Grade} {childTy : Ty} (childResult : FirstOrder childTy)
    (code : Code current childGrade childTy) :
    Refinement.{1, 1} (recognize result Derivation.flat scope childResult code).Premise :=
  refineChild result scope childResult code (refineOpen result code scope childResult)

end PositiveBody

/-- The generic recursive reading asks for the refined body premise and, at
probability grade, almost-sure termination. -/
@[trust_claim] noncomputable def RecognizedRecur.buildPlan
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty)
    (body : Code (.thunk grade ty :: context) grade ty)
    (notLoop : NotLoopBody grade body) :
    Refinement.{0, 1} (RecognizedRecur (environment := environment)
      result Derivation.flat body) := by
  cases grade with
  | prob =>
      exact Refinement.dependent
        (PositiveBody.refine result (RecurScope.root environment .prob ty) result body).Premise
        fun children =>
          { Premise := AlmostSureRecur environment result body
            reconstruct := fun ready => RecognizedRecur.of_children result notLoop
              ((PositiveBody.refine result (RecurScope.root environment .prob ty) result
                body).reconstruct children) (fun _ => ready) }
  | sfin =>
      exact (PositiveBody.refine result (RecurScope.root environment .sfin ty) result
        body).map fun children =>
          RecognizedRecur.of_children result notLoop children (fun impossible => nomatch impossible)

/-- How the fold reads a probabilistic `recur` body: as the guarded loop of an
attempt, or as a body outside that shape. The shape is a premise, so the fold
never computes the attempt to find it: `derive` reads it from the call. -/
inductive LoopShape {context : Ctx} {ty : Ty}
    (body : Code (Code.loopThunk ty :: context) .prob ty) : Type where
  | loop (attempt : context ⊢ Prob (Option ty)) (same : body = Code.loopBody attempt)
  | other (notLoop : NotLoopBody .prob body)

/-- The shape by computation, as `loopShape?` decides it. -/
def LoopShape.compute {context : Ctx} {ty : Ty}
    (body : Code (Code.loopThunk ty :: context) .prob ty) : LoopShape body :=
  match missing : Code.loopShape? body with
  | some ⟨attempt, same⟩ => .loop attempt same
  | none => .other (Code.notLoop_of_loopShape?_none missing)

/-- A called guarded loop is the guarded loop of the called attempt. -/
theorem _root_.RePPL.Ch.Code.subst_loopBody {context target : Ctx} {ty : Ty}
    (attempt : context ⊢ Prob (Option ty)) (substitution : Substitution context target) :
    (Code.loopBody attempt).subst substitution.lift =
      Code.loopBody (attempt.subst substitution) := by
  unfold Code.loopBody
  simp only [Phrase.subst]
  congr 1
  rw [Phrase.weaken, Phrase.weaken, Phrase.subst_rename, Phrase.rename_subst]
  rfl

/-- A guarded loop called again is the guarded loop of its attempt under the
calls' substitutions composed. -/
theorem _root_.RePPL.Ch.Code.loopBody_subst_step {context middle target : Ctx} {ty : Ty}
    {inner : Code (Code.loopThunk ty :: middle) .prob ty}
    {attempt : context ⊢ Prob (Option ty)} {composed : Substitution context middle}
    (same : inner = Code.loopBody (attempt.subst composed))
    (next : Substitution middle target) :
    inner.subst next.lift = Code.loopBody (attempt.subst (composed.comp next)) := by
  rw [same, Code.subst_loopBody, Phrase.subst_comp]

/-- The fold's reading of a probabilistic `recur` once its body's shape is
known: the guarded loop's plan, or the generic recursive reading. -/
noncomputable def recurArm {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (body : Code (Code.loopThunk ty :: context) .prob ty) :
    LoopShape body → Refinement.{1, 1} (Interpretation environment result (.recur body))
  | .loop attempt shape =>
      (Interpretation.loopPlan environment result attempt).map fun interpretation =>
        by rw [shape]; exact interpretation
  | .other notLoop =>
      (RecognizedRecur.buildPlan result body notLoop).map Interpretation.recurRecognized

/-- What one step of the fold delivers at each judgment. A value delivers its
measurability plan, a computation its interpretation plan, and an argument
tuple nothing: a primitive's arm reads its arguments itself. -/
def BuildMotive {context : Ctx} : {judgment : Judgment} → Phrase context judgment → Type 1
  | .val ty, value => (environment : FirstOrderContext context) → (result : FirstOrder ty) →
      Refinement.{1, 1} (ValueEvidence environment result value)
  | .code _ ty, program => (environment : FirstOrderContext context) →
      (result : FirstOrder ty) → Refinement.{1, 1} (Interpretation environment result program)
  | .args _, _ => PUnit.{2}

open Build in
/-- The fold itself: one structural recursion over `Phrase`. At a value it
decides measurability, at a computation it applies the semantic rule its head
constructor names, and everywhere else it leaves the result as the premise. -/
@[trust_claim] noncomputable def buildPlan : {context : Ctx} → {judgment : Judgment} →
    (phrase : Phrase context judgment) → BuildMotive phrase
  | _, _, .var boundVar => fun environment _ =>
      Refinement.solved ⟨_, ValueMeasurable.var environment boundVar⟩
  | _, _, .unit => fun environment _ =>
      Refinement.solved ⟨_, ValueMeasurable.unit environment⟩
  | _, _, .bool value => fun environment _ =>
      Refinement.solved ⟨_, ValueMeasurable.bool environment value⟩
  | _, _, .atom value => fun environment _ =>
      Refinement.solved ⟨_, ValueMeasurable.atom environment value⟩
  | _, _, .nat value => fun environment _ =>
      Refinement.solved ⟨_, ValueMeasurable.nat environment value⟩
  | _, _, .real value => fun environment _ =>
      Refinement.solved ⟨_, ValueMeasurable.real environment value⟩
  | _, _, .nnrat value => fun environment _ =>
      Refinement.solved ⟨_, ValueMeasurable.nnrat environment value⟩
  | _, _, .positive value => fun environment _ =>
      Refinement.solved ⟨_, ValueMeasurable.positive environment value⟩
  | _, _, .interval value => fun environment _ =>
      Refinement.solved ⟨_, ValueMeasurable.interval environment value⟩
  | _, _, .literal form value => fun environment _ =>
      Refinement.solved ⟨_, ValueMeasurable.literal environment form value⟩
  | _, _, .nullary op => fun environment _ =>
      Refinement.solved ⟨_, ValueMeasurable.nullary environment op⟩
  | _, _, .pair (left := left) (right := right) leftValue rightValue => fun environment _ =>
      match firstOrder? left, firstOrder? right with
      | some leftType, some rightType =>
          pairWith
            (fun leftEvidence rightEvidence =>
              ⟨_, ValueMeasurable.pair leftEvidence.measurable rightEvidence.measurable⟩)
            (buildPlan leftValue environment leftType.down)
            (buildPlan rightValue environment rightType.down)
      | _, _ => Refinement.identity _
  | _, _, .projectFirst (right := right) child => fun environment result =>
      match firstOrder? right with
      | some rightType =>
          (buildPlan child environment (.product result rightType.down)).map fun evidence =>
            ⟨_, ValueMeasurable.fst (leftType := result) (rightType := rightType.down)
              evidence.measurable⟩
      | none => Refinement.identity _
  | _, _, .projectSecond (left := left) child => fun environment result =>
      match firstOrder? left with
      | some leftType =>
          (buildPlan child environment (.product leftType.down result)).map fun evidence =>
            ⟨_, ValueMeasurable.snd (leftType := leftType.down) (rightType := result)
              evidence.measurable⟩
      | none => Refinement.identity _
  | _, _, .inl (left := left) (right := right) child => fun environment _ =>
      match firstOrder? left, firstOrder? right with
      | some leftType, some rightType =>
          (buildPlan child environment leftType.down).map fun evidence =>
            ⟨_, ValueMeasurable.inl rightType.down evidence.measurable⟩
      | _, _ => Refinement.identity _
  | _, _, .inr (left := left) (right := right) child => fun environment _ =>
      match firstOrder? left, firstOrder? right with
      | some leftType, some rightType =>
          (buildPlan child environment rightType.down).map fun evidence =>
            ⟨_, ValueMeasurable.inr leftType.down evidence.measurable⟩
      | _, _ => Refinement.identity _
  | _, _, .valueSumCases (left := left) (right := right) scrutinee firstBranch secondBranch =>
      fun environment result =>
      match firstOrder? left, firstOrder? right with
      | some leftType, some rightType =>
          tripleWith
            (fun scrutineeEvidence firstEvidence secondEvidence =>
              ⟨_, ValueMeasurable.sumCases leftType.down rightType.down
                scrutineeEvidence.measurable firstEvidence.measurable
                secondEvidence.measurable⟩)
            (buildPlan scrutinee environment (.sum leftType.down rightType.down))
            (buildPlan firstBranch (FirstOrderContext.cons leftType.down environment) result)
            (buildPlan secondBranch (FirstOrderContext.cons rightType.down environment) result)
      | _, _ => Refinement.identity _
  | _, _, .ite condition thenValue elseValue => fun environment result =>
      tripleWith
        (fun conditionEvidence thenEvidence elseEvidence =>
          ⟨_, ValueMeasurable.ite conditionEvidence.measurable thenEvidence.measurable
            elseEvidence.measurable⟩)
        (buildPlan condition environment .bool) (buildPlan thenValue environment result)
        (buildPlan elseValue environment result)
  | _, _, .unary op child => fun environment _ =>
      (buildPlan child environment op.operand_firstOrder).map fun evidence =>
        ⟨_, ValueMeasurable.unary op evidence.measurable⟩
  | _, _, .binary op left right => fun environment _ =>
      pairWith
        (fun leftEvidence rightEvidence =>
          ⟨_, ValueMeasurable.binary op leftEvidence.measurable rightEvidence.measurable⟩)
        (buildPlan left environment op.left_firstOrder)
        (buildPlan right environment op.right_firstOrder)
  | _, _, .reduce op numeric tensor => fun environment result =>
      (buildPlan tensor environment (.tensor _ result)).map fun evidence =>
        ⟨_, ValueMeasurable.reduce op numeric evidence.measurable⟩
  | _, _, .tabulate body => fun environment result =>
      (buildPlan body (FirstOrderContext.cons (.index _) environment)
        result.tensor_element).map fun evidence =>
          ⟨_, ValueMeasurable.tabulate evidence.measurable⟩
  | _, _, .tensorIndex tensor index => fun environment result =>
      pairWith
        (fun tensorEvidence indexEvidence =>
          ⟨_, ValueMeasurable.tensorIndex tensorEvidence.measurable indexEvidence.measurable⟩)
        (buildPlan tensor environment (.tensor _ result))
        (buildPlan index environment (.index _))
  | _, _, .atomEq left right => fun environment _ =>
      pairWith
        (fun leftEvidence rightEvidence =>
          ⟨_, ValueMeasurable.atomEq leftEvidence.measurable rightEvidence.measurable⟩)
        (buildPlan left environment .atom) (buildPlan right environment .atom)
  | _, _, .indexEq left right => fun environment _ =>
      pairWith
        (fun leftEvidence rightEvidence =>
          ⟨_, ValueMeasurable.indexEq leftEvidence.measurable rightEvidence.measurable⟩)
        (buildPlan left environment (.index _)) (buildPlan right environment (.index _))
  | _, _, .indexArith op left right => fun environment _ =>
      pairWith
        (fun leftEvidence rightEvidence =>
          ⟨_, ValueMeasurable.indexArith op leftEvidence.measurable rightEvidence.measurable⟩)
        (buildPlan left environment (.index _)) (buildPlan right environment (.index _))
  | _, _, .lam (argument := argument) body => fun environment result =>
      match Key.infer argument with
      | some key =>
          (buildPlan body (FirstOrderContext.cons key.countable.firstOrder environment)
            result.memo_result).map
            (fun evidence => ⟨_, ValueMeasurable.memo_lam key evidence.measurable⟩)
      | none => Refinement.identity _
  | _, _, .app (argument := argument) (.lam body) value => fun environment result =>
      match firstOrder? argument with
      | some argumentType =>
          pairWith
            (fun bodyEvidence valueEvidence =>
              ⟨_, ValueMeasurable.beta bodyEvidence.measurable valueEvidence.measurable⟩)
            (buildPlan body (FirstOrderContext.cons argumentType.down environment) result)
            (buildPlan value environment argumentType.down)
      | none => Refinement.identity _
  | _, _, .app (argument := argument) function value => fun environment result =>
      match Key.infer argument with
      | some key =>
          pairWith (fun functionEvidence keyEvidence =>
            ⟨_, ValueMeasurable.memo_app key functionEvidence.measurable keyEvidence.measurable⟩)
            (buildPlan function environment (.memo key result))
            (buildPlan value environment key.countable.firstOrder)
      | none => Refinement.identity _
  | _, _, .thunk _ => fun _ _ => Refinement.identity _
  | _, _, .ret value => fun environment result =>
      (buildPlan value environment result).map fun evidence =>
        Interpretation.ret value evidence.measurable
  | _, _, .realFn function argument => fun environment _ =>
      (buildPlan argument environment .real).map fun evidence =>
        Interpretation.realFn function argument evidence.measurable
  | _, _, .prim .uniform .argsNil => fun environment _ =>
      Refinement.solved (Interpretation.uniform environment)
  | _, _, .prim (.categorical count nonzero positive) (.argsCons weights .argsNil) =>
      fun environment _ =>
      (buildPlan weights environment (.tensor [count] .nnreal)).map fun evidence =>
        @Interpretation.categorical count nonzero _ environment weights _ evidence.measurable
          positive
  | _, _, .lift source => fun environment result =>
      (buildPlan source environment result).map Interpretation.lift
  | _, _, .bind (first := first) source continuation => fun environment result =>
      match firstOrder? first with
      | some firstType =>
          pairWith Interpretation.bind (buildPlan source environment firstType.down)
            (buildPlan continuation (FirstOrderContext.cons firstType.down environment) result)
      | none => Refinement.identity _
  | _, _, .score weight => fun environment _ =>
      (buildPlan weight environment .nnreal).map fun evidence =>
        Interpretation.score weight evidence.measurable
  | _, _, .normalize source => fun environment result =>
      let inner := buildPlan source environment result
      Refinement.dependent inner.Premise fun premise =>
        { Premise := (inner.reconstruct premise).meaning.NormalizeReady
          reconstruct := fun ready => (inner.reconstruct premise).normalize ready }
  | _, _, .sumCases (left := left) (right := right) scrutinee firstBranch secondBranch =>
      fun environment result =>
      match firstOrder? left, firstOrder? right with
      | some leftType, some rightType =>
          tripleWith
            (fun scrutineeEvidence firstInterpretation secondInterpretation =>
              Interpretation.sumCases leftType.down rightType.down scrutinee
                scrutineeEvidence.measurable firstInterpretation secondInterpretation)
            (buildPlan scrutinee environment (.sum leftType.down rightType.down))
            (buildPlan firstBranch (FirstOrderContext.cons leftType.down environment) result)
            (buildPlan secondBranch (FirstOrderContext.cons rightType.down environment) result)
      | _, _ => Refinement.identity _
  | _, _, .vmap (argument := argument) values body => fun environment result =>
      match firstOrder? argument with
      | some argumentType =>
          pairWith
            (fun valueEvidence bodyInterpretation =>
              ⟨Meaning.vmap argumentType.down values valueEvidence.measurable
                  bodyInterpretation.meaning,
                Derivation.vmap argumentType.down valueEvidence.measurable
                  bodyInterpretation.derivation⟩)
            (buildPlan values environment (.tensor _ argumentType.down))
            (buildPlan body (FirstOrderContext.cons argumentType.down environment)
              result.tensor_element)
      | none => Refinement.identity _
  | _, _, .superpose countable body => fun environment result =>
      (buildPlan body (FirstOrderContext.cons countable.firstOrder environment) result).map
        (Interpretation.superpose environment countable)
  | _, _, .mem key body => fun environment result =>
      (buildPlan body (FirstOrderContext.cons key.countable.firstOrder environment)
        result.memo_result).map (Interpretation.mem key)
  | _, _, .force _ => fun _ _ => Refinement.identity _
  | _, _, .recur (grade := .prob) body => fun environment result =>
      Refinement.dependent.{1, 1, 1} (LoopShape body) (recurArm environment result body)
  | _, _, .recur (grade := .sfin) body => fun environment result =>
      (RecognizedRecur.buildPlan (environment := environment) result body
        True.intro).map Interpretation.recurRecognized
  | _, _, .listNil => fun environment result =>
      Refinement.solved ⟨_, ValueMeasurable.listNil environment result.list_element⟩
  | _, _, .listCons head tail => fun environment result =>
      pairWith (fun first rest => ⟨_, ValueMeasurable.listCons first.measurable rest.measurable⟩)
        (buildPlan head environment result.list_element) (buildPlan tail environment result)
  | _, _, .listView (element := element) child => fun environment _ =>
      match firstOrder? element with
      | some item => (buildPlan child environment (.list item.down)).map
          (fun evidence => ⟨_, ValueMeasurable.listView (item := item.down) evidence.measurable⟩)
      | none => Refinement.identity _
  | _, _, .listFold (element := element) (.lam (.lam body)) initial values =>
      fun environment result =>
      match firstOrder? element with
      | some item =>
          tripleWith
            (fun bodyEvidence initialEvidence valuesEvidence =>
              ⟨_, ValueMeasurable.listFold_lam (item := item.down) bodyEvidence.measurable
                initialEvidence.measurable valuesEvidence.measurable⟩)
            (buildPlan body
              (FirstOrderContext.cons result (FirstOrderContext.cons item.down environment))
              result)
            (buildPlan initial environment result)
            (buildPlan values environment (.list item.down))
      | none => Refinement.identity _
  | _, _, .listFold _ _ _ => fun _ _ => Refinement.identity _
  | _, _, .argsNil => ⟨⟩
  | _, _, .argsCons _ _ => ⟨⟩
termination_by structural _ _ phrase => phrase

/-- Reflect a continuous Church computation into its interpretation. -/
@[trust_claim] noncomputable abbrev Interpretation.build? {context : Ctx} {grade : Grade} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (program : Code context grade ty) :
    Refinement.{1, 1} (Interpretation environment result program) :=
  buildPlan program environment result

/-- Dispatch by the body's syntax. The exact guarded-loop shape belongs to
`Interpretation.build?`; every other supported positive body belongs to this
builder. Thus a program selects one reading. -/
noncomputable def RecognizedRecur.build?
    {context : Ctx} {grade : Grade} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (body : Code (.thunk grade ty :: context) grade ty) :
    Refinement.{0, 1} (RecognizedRecur (environment := environment)
      result Derivation.flat body) := by
  cases grade with
  | sfin =>
      exact RecognizedRecur.buildPlan result body True.intro
  | prob =>
      exact match missing : Code.loopShape? body with
      | none =>
          RecognizedRecur.buildPlan result body (Code.notLoop_of_loopShape?_none missing)
      | some _ => Refinement.unsupported

/-- Reflect a continuous Church value into its measurability evidence. -/
@[trust_claim] noncomputable abbrev ValueEvidence.build? {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (value : context ⊢ ty) : Refinement.{1, 1} (ValueEvidence environment result value) :=
  buildPlan value environment result

/-- Reflect the measurability half alone. A semantic law takes the
measurability of its values as an explicit argument, and that argument sits in
a proof field of the kernel it builds, so unification cannot recover it from a
goal. Rewriting with such a law leaves the measurability behind as a side
condition, and this plan is what decides it. -/
@[trust_claim] noncomputable abbrev ValueMeasurable.build? {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (value : context ⊢ ty) (pure : Pure value) :
    Refinement.{0, 1} (ValueMeasurable environment result value pure) :=
  (ValueEvidence.build? environment result value).map ValueEvidence.measurable

/-- The kernel an interpretation denotes. `Interpretation.unique` makes it
independent of which derivation produced the interpretation, so a law written
against this projection holds of every derivation of the same program. -/
noncomputable abbrev Interpretation.kernel {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {source : Code context grade ty}
    (interpretation : Interpretation environment result source) :
    Kernel environment.space result.space :=
  interpretation.meaning.kernel

@[inherit_doc Interpretation.kernel]
notation:max "⟦" interpretation "⟧" => Interpretation.kernel interpretation

/-- The interpretation the fold reconstructs once its premises are supplied.
`⟦built environment result program premise⟧` is the built kernel. -/
@[trust_claim] noncomputable def Interpretation.built {context : Ctx} {grade : Grade} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (program : Code context grade ty)
    (premise : (Interpretation.build? environment result program).Premise) :
    Interpretation environment result program :=
  (Interpretation.build? environment result program).reconstruct premise

/-- A built kernel is the kernel of every other derivation of the same program,
so a hand-built interpretation transports to the reflected one and back. -/
@[trust_claim] theorem Interpretation.built_kernel {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {program : Code context grade ty}
    (premise : (Interpretation.build? environment result program).Premise)
    (interpretation : Interpretation environment result program) :
    ⟦Interpretation.built environment result program premise⟧ = ⟦interpretation⟧ :=
  Interpretation.unique _ _


/-! ### Equations of the fold

A rule author proves a law about a named Church function once, and every later
`derive` that meets the function cuts to it. Reaching such a law means turning
the reflected plan back into the semantic combinators it was built from, and
then those into measures. The equations below do the first half: one per clause
of `buildPlan`, each stated as an equality of refinements, so rewriting with
them replays the fold outward from the program's head.

The clauses for `bind`, `sumCases`, and `vmap` read a carrier off an
intermediate type, which the goal does not carry. Their equations take that
carrier as an argument and discharge the lookup with `firstOrder?_eq`, so a
rewrite supplies the carrier the program text left implicit.
-/

@[trust_claim] theorem build?_ret {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} (value : context ⊢ ty) :
    Interpretation.build? environment result (.ret value) =
      (ValueEvidence.build? environment result value).map
        (fun evidence => Interpretation.ret value evidence.measurable) := rfl

@[trust_claim] theorem build?_realFn {context : Ctx} {environment : FirstOrderContext context}
    {result : FirstOrder (ty% ℝ)} (function : RealFunction) (argument : context ⊢ ℝ) :
    Interpretation.build? environment result (.realFn function argument) =
      (ValueEvidence.build? environment .real argument).map
        (fun evidence => Interpretation.realFn function argument evidence.measurable) := rfl

@[trust_claim] theorem build?_uniform {context : Ctx} {environment : FirstOrderContext context}
    {result : FirstOrder (ty% 𝕀)} :
    Interpretation.build? environment result (.prim .uniform .argsNil) =
      Refinement.solved (Interpretation.uniform environment) := rfl

@[trust_claim] theorem build?_lift {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} (source : context ⊢ Prob ty) :
    Interpretation.build? environment result source.lift =
      (Interpretation.build? environment result source).map Interpretation.lift := rfl

@[trust_claim] theorem build?_superpose {context : Ctx} {index ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (countable : Countable index) (body : (context, index) ⊢ Measure ty) :
    Interpretation.build? environment result (.superpose countable body) =
      (Interpretation.build? (FirstOrderContext.cons countable.firstOrder environment) result
        body).map (Interpretation.superpose environment countable) := rfl

@[trust_claim] theorem build?_score {context : Ctx} {environment : FirstOrderContext context}
    {result : FirstOrder (ty% Unit)} (weight : context ⊢ ℝ≥0) :
    Interpretation.build? environment result weight.score =
      (ValueEvidence.build? environment .nnreal weight).map
        (fun evidence => Interpretation.score weight evidence.measurable) := rfl

@[trust_claim] theorem build?_normalize {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} (source : context ⊢ Measure ty) :
    Interpretation.build? environment result source.normalize =
      Refinement.dependent (Interpretation.build? environment result source).Premise
        (fun premise =>
          { Premise := (Interpretation.built environment result source premise).meaning.NormalizeReady
            reconstruct := fun ready =>
              (Interpretation.built environment result source premise).normalize ready }) := rfl

@[trust_claim] theorem build?_bind {context : Ctx} {first ty : Ty} {left right : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (firstType : FirstOrder first) (source : Code context left first)
    (continuation : Code (first :: context) right ty) :
    Interpretation.build? environment result (source.bind continuation) =
      Build.pairWith Interpretation.bind
        (Interpretation.build? environment firstType source)
        (Interpretation.build? (FirstOrderContext.cons firstType environment) result
          continuation) := by
  show (match firstOrder? first with
      | some carrier =>
          Build.pairWith Interpretation.bind (buildPlan source environment carrier.down)
            (buildPlan continuation (FirstOrderContext.cons carrier.down environment) result)
      | none => Refinement.identity _) = _
  rw [firstOrder?_eq firstType]

@[trust_claim] theorem build?_sumCases {context : Ctx} {left right ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (leftType : FirstOrder left) (rightType : FirstOrder right)
    (scrutinee : context ⊢ left ⊕ right) (firstBranch : Code (left :: context) grade ty)
    (secondBranch : Code (right :: context) grade ty) :
    Interpretation.build? environment result (.sumCases scrutinee firstBranch secondBranch) =
      Build.tripleWith
        (fun (scrutineeEvidence :
              ValueEvidence environment (.sum leftType rightType) scrutinee)
            firstInterpretation secondInterpretation =>
          Interpretation.sumCases leftType rightType scrutinee scrutineeEvidence.measurable
            firstInterpretation secondInterpretation)
        (ValueEvidence.build? environment (.sum leftType rightType) scrutinee)
        (Interpretation.build? (FirstOrderContext.cons leftType environment) result firstBranch)
        (Interpretation.build? (FirstOrderContext.cons rightType environment) result
          secondBranch) := by
  show (match firstOrder? left, firstOrder? right with
      | some leftCarrier, some rightCarrier =>
          Build.tripleWith
            (fun (scrutineeEvidence : ValueEvidence environment
                  (.sum leftCarrier.down rightCarrier.down) scrutinee)
                firstInterpretation secondInterpretation =>
              Interpretation.sumCases leftCarrier.down rightCarrier.down scrutinee
                scrutineeEvidence.measurable firstInterpretation secondInterpretation)
            (buildPlan scrutinee environment (.sum leftCarrier.down rightCarrier.down))
            (buildPlan firstBranch (FirstOrderContext.cons leftCarrier.down environment) result)
            (buildPlan secondBranch (FirstOrderContext.cons rightCarrier.down environment) result)
      | _, _ => Refinement.identity _) = _
  rw [firstOrder?_eq leftType, firstOrder?_eq rightType]

/-! ### Reading a built kernel

`built_kernel` already says the built kernel is the kernel of any derivation of
the same program. The corollaries below name the derivation at each node, so a
goal about a built kernel becomes a goal about measures without the author
writing the intermediate interpretation twice.
-/

@[trust_claim] theorem built_ret_kernel {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {value : context ⊢ ty}
    (evidence : ValueEvidence environment result value)
    (premise : (Interpretation.build? environment result (.ret value)).Premise)
    (input : Env base context) :
    ⟦Interpretation.built environment result (.ret value) premise⟧ input =
      Measure.dirac result.space (value.eval base evidence.pure input) := by
  rw [Interpretation.built_kernel premise (Interpretation.ret value evidence.measurable)]
  rfl

@[trust_claim] theorem built_uniform_kernel {context : Ctx} {environment : FirstOrderContext context}
    {result : FirstOrder (ty% 𝕀)}
    (premise : (Interpretation.build? environment result (.prim .uniform .argsNil)).Premise)
    (input : Env base context) :
    ⟦Interpretation.built environment result (.prim .uniform .argsNil) premise⟧ input =
      uniform01 := by
  rw [Interpretation.built_kernel premise (Interpretation.uniform environment)]
  rfl

@[trust_claim] theorem built_bind_kernel {context : Ctx} {first ty : Ty} {left right : Grade}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty} {source : Code context left first}
    {continuation : Code (first :: context) right ty}
    (sourceInterpretation : Interpretation environment firstType source)
    (continuationInterpretation :
      Interpretation (FirstOrderContext.cons firstType environment) result continuation)
    (premise : (Interpretation.build? environment result (source.bind continuation)).Premise)
    (input : Env base context) :
    ⟦Interpretation.built environment result (source.bind continuation) premise⟧ input =
      (⟦sourceInterpretation⟧ input).bind
        (⟦continuationInterpretation⟧.precomp (fun value => (value, input))
          (Space.pair_measurable (MeasurableMap.identity firstType.space)
            (MeasurableMap.constant firstType.space environment.space input))) := by
  rw [Interpretation.built_kernel premise
    (sourceInterpretation.bind continuationInterpretation)]
  exact Meaning.bind_apply sourceInterpretation.meaning continuationInterpretation.meaning input

@[trust_claim] theorem built_normalize_kernel {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {source : context ⊢ Measure ty}
    (sourceInterpretation : Interpretation environment result source)
    (premise : (Interpretation.build? environment result source.normalize).Premise)
    (input : Env base context) (defined : Measure.IsNormalizable (⟦sourceInterpretation⟧ input)) :
    ⟦Interpretation.built environment result source.normalize premise⟧ input =
      Measure.normalize (⟦sourceInterpretation⟧ input) defined := by
  let built := Interpretation.built environment result source premise.1
  have same := Interpretation.unique built sourceInterpretation
  have ready : sourceInterpretation.meaning.NormalizeReady := fun other =>
    (congrArg (fun kernel => Measure.IsNormalizable (kernel other)) same).mp (premise.2 other)
  exact (Meaning.normalize_congr_at built.meaning sourceInterpretation.meaning
      premise.2 ready input input (congrArg (fun kernel => kernel input) same)).trans
    (Meaning.normalize_apply sourceInterpretation.meaning ready input)

/-- A recursive body outside the guarded loop, given its child readings and,
at probability grade, mass one at every input, has an interpretation whose
kernel is the least fixed point of that body's reading. -/
@[trust_claim] theorem recognized_recur_handler_sound
    {context : Ctx} {grade : Grade} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (body : Code (.thunk grade ty :: context) grade ty)
    (notLoop : NotLoopBody grade body)
    (children : (PositiveBody.recognizeRoot environment result Derivation.flat grade body).Premise)
    (ready : grade = .prob →
      ((PositiveBody.recognizeRoot environment result Derivation.flat grade body).reconstruct
        children).AlmostSure) :
    ∃ interpretation : Interpretation environment result (.recur body),
      ⟦interpretation⟧ =
        ((PositiveBody.recognizeRoot environment result Derivation.flat grade body).reconstruct
          children).leastKernel.kernel := by
  let plan := PositiveBody.recognizeRoot environment result Derivation.flat grade body
  let available : Nonempty plan.Premise := ⟨children⟩
  have same := PositiveBody.recognizeRoot_leastKernel_congr environment result
    Derivation.flat Derivation.flat_functional body children (Classical.choice available)
  let recognized : RecognizedRecur (environment := environment) result Derivation.flat body :=
    ⟨available, (by
      intro probability input
      change (plan.reconstruct (Classical.choice available)).leastKernel.kernel
        input Set.univ = ENNReal.one
      rw [← same]
      exact ready probability input), notLoop⟩
  exact ⟨Interpretation.recurRecognized recognized, same.symm⟩

/-! ### Carriers of the continuous base

A library measure is stated on the carrier it was built for, `Bool` or
`UnitInterval`, and a program's measure on the carrier its result type denotes.
The two are the same type by definition, and these equations say so, because a
rewrite identifies types only up to unfolding it is told to do. -/

@[trust_claim] theorem denote_unit : (ty% Unit).denote base = Unit := rfl

@[trust_claim] theorem denote_bool : (ty% 𝔹).denote base = Bool := rfl

@[trust_claim] theorem denote_atom : (ty% String).denote base = String := rfl

@[trust_claim] theorem denote_nat : (ty% ℕ).denote base = Nat := rfl

@[trust_claim] theorem denote_real : (ty% ℝ).denote base = Carrier := rfl

@[trust_claim] theorem denote_nnreal : (ty% ℝ≥0).denote base = NNReal := rfl

@[trust_claim] theorem denote_unitInterval : (ty% 𝕀).denote base = UnitInterval := rfl

@[trust_claim] theorem denote_index (shape : Shape) : (ty% Fin shape).denote base = Shape.Index shape := rfl

/-- A non-negative rational literal weighs exactly its own extended value. -/
@[trust_claim] theorem nnrealLiteral_finite (literal : Problib.Probability.NNRat) :
    ENNReal.finite (base.nnrealLiteral literal) = literal.toENNReal := rfl

/-! ### Carriers

A law about a program states its measure on the space the program's result
type denotes, and a library measure is stated on the space it was built on.
The two agree by definition, but only after `FirstOrder.space` unfolds, which
a rewrite does not do on its own. These equations do the unfolding, one per
leaf carrier, so a library law and a program law meet on the same space. -/

@[trust_claim] theorem FirstOrder.unit_space (evidence : FirstOrder (ty% Unit)) :
    evidence.space = Space.discrete Unit := rfl

@[trust_claim] theorem FirstOrder.bool_space (evidence : FirstOrder (ty% 𝔹)) :
    evidence.space = Space.discrete Bool := rfl

@[trust_claim] theorem FirstOrder.atom_space (evidence : FirstOrder (ty% String)) :
    evidence.space = Space.discrete String := rfl

@[trust_claim] theorem FirstOrder.nat_space (evidence : FirstOrder (ty% ℕ)) :
    evidence.space = Space.discrete Nat := rfl

@[trust_claim] theorem FirstOrder.real_space (evidence : FirstOrder (ty% ℝ)) : evidence.space = borel := rfl

@[trust_claim] theorem FirstOrder.nnreal_space (evidence : FirstOrder (ty% ℝ≥0)) :
    evidence.space = Space.comap ENNReal.finite ennrealBorel := rfl

@[trust_claim] theorem FirstOrder.unitInterval_space (evidence : FirstOrder (ty% 𝕀)) :
    evidence.space = unitBorel := rfl

@[trust_claim] theorem FirstOrder.index_space {shape : Shape} (evidence : FirstOrder (ty% Fin shape)) :
    evidence.space = Space.discrete (Shape.Index shape) := rfl

/-- Uniform denotes the unit-interval law at every environment. -/
@[trust_claim] theorem Meaning.uniform_apply {context : Ctx} (environment : FirstOrderContext context)
    (input : Env base context) :
    (Meaning.uniform environment).kernel input = uniform01 := rfl

/-- The same law through the interpretation, which is the form a program's
derivation presents. -/
@[trust_claim] theorem Interpretation.uniform_apply {context : Ctx} (environment : FirstOrderContext context)
    (input : Env base context) :
    ⟦Interpretation.uniform environment⟧ input = uniform01 := rfl

/-! ### Buildable programs

`build?` leaves a premise at two kinds of site: a constructor it has no arm for,
where the premise is the whole result, and a `normalize`, where it asks
normalizability at every input. `Buildable`
excludes both, so a buildable program's premise is made of units and nothing
else, and `Interpretation.ofBuildable` reconstructs it with no evidence. The
predicate is read from the program text, arm by arm with the builder, so `rfl`
decides it at a concrete program, and at a family whose parameters are only
literals.

What stays outside is higher-order: a `lam` or `app` that is neither a memo
table nor a redex over a first-order argument, a thunk, a list fold, and a
`bind` through a carrier with no measurable space. Bringing them in needs a
quasi-Borel reading of higher-order values.
-/

/-- Whether the builder reconstructs a phrase with nothing left to supply. -/
@[trust_claim] noncomputable def buildable : {context : Ctx} → {judgment : Judgment} →
    Phrase context judgment → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .atom _ | _, _, .nat _
  | _, _, .real _ | _, _, .nnrat _ | _, _, .positive _ | _, _, .interval _ | _, _, .literal _ _
  | _, _, .nullary _ | _, _, .listNil => true
  | _, _, .pair (left := left) (right := right) leftValue rightValue =>
      (firstOrder? left).isSome && (firstOrder? right).isSome &&
        buildable leftValue && buildable rightValue
  | _, _, .projectFirst (right := right) child => (firstOrder? right).isSome && buildable child
  | _, _, .projectSecond (left := left) child => (firstOrder? left).isSome && buildable child
  | _, _, .inl (left := left) (right := right) child =>
      (firstOrder? left).isSome && (firstOrder? right).isSome && buildable child
  | _, _, .inr (left := left) (right := right) child =>
      (firstOrder? left).isSome && (firstOrder? right).isSome && buildable child
  | _, _, .valueSumCases (left := left) (right := right) scrutinee firstBranch secondBranch =>
      (firstOrder? left).isSome && (firstOrder? right).isSome &&
        buildable scrutinee && buildable firstBranch && buildable secondBranch
  | _, _, .ite condition thenValue elseValue =>
      buildable condition && buildable thenValue && buildable elseValue
  | _, _, .unary _ child => buildable child
  | _, _, .binary _ left right | _, _, .atomEq left right | _, _, .indexEq left right | _, _, .indexArith _ left right =>
      buildable left && buildable right
  | _, _, .reduce _ _ tensor => buildable tensor
  | _, _, .tabulate body => buildable body
  | _, _, .tensorIndex tensor index => buildable tensor && buildable index
  | _, _, .lam (argument := argument) body =>
      (Key.infer argument).isSome && buildable body
  | _, _, .app (argument := argument) (.lam body) value =>
      (firstOrder? argument).isSome && buildable body && buildable value
  | _, _, .app (argument := argument) function value =>
      (Key.infer argument).isSome && buildable function && buildable value
  | _, _, .thunk _ => false
  | _, _, .ret value => buildable value
  | _, _, .realFn _ argument => buildable argument
  | _, _, .prim .uniform .argsNil => true
  | _, _, .prim (.categorical _ _ _) (.argsCons weights .argsNil) => buildable weights
  | _, _, .lift source => buildable source
  | _, _, .bind (first := first) source continuation =>
      (firstOrder? first).isSome && buildable source && buildable continuation
  | _, _, .score weight => buildable weight
  | _, _, .normalize _ => false
  | _, _, .sumCases (left := left) (right := right) scrutinee firstBranch secondBranch =>
      (firstOrder? left).isSome && (firstOrder? right).isSome &&
        buildable scrutinee && buildable firstBranch && buildable secondBranch
  | _, _, .vmap (argument := argument) values body =>
      (firstOrder? argument).isSome && buildable values && buildable body
  | _, _, .superpose _ body => buildable body
  | _, _, .mem _ body => buildable body
  | _, _, .force _ => false
  | _, _, .recur _ => false
  | _, _, .listCons head tail => buildable head && buildable tail
  | _, _, .listView (element := element) child =>
      (firstOrder? element).isSome && buildable child
  | _, _, .listFold (element := element) (.lam (.lam body)) initial values =>
      (firstOrder? element).isSome && buildable body && buildable initial && buildable values
  | _, _, .listFold _ _ _ => false
  | _, _, .argsNil => true
  | _, _, .argsCons _ _ => true
termination_by structural _ _ phrase => phrase


/-- A program the builder reconstructs with nothing left to supply. It is an
equation between booleans, so `rfl` discharges it wherever `buildable` reduces. -/
@[trust_claim] abbrev Buildable {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    Prop :=
  buildable phrase = true

/-- What the builder asks of a phrase, at every environment and carrier. -/
@[trust_claim] def BuildPremise {context : Ctx} : {judgment : Judgment} → Phrase context judgment → Type
  | .val _, value => ∀ environment result, (buildPlan value environment result).Premise
  | .code _ _, program => ∀ environment result, (buildPlan program environment result).Premise
  | .args _, _ => PUnit

/-- The memo arm of an application whose function is not a lambda, given its
children's premises. The case split on the function lives here, outside
`buildablePremise`, because `cases` on an index of the phrase's type
reintroduces the pattern variables that a structural recursive call must name. -/
@[trust_claim] noncomputable def appMemoPremise {context : Ctx} {argument result : Ty}
    {function : context ⊢ argument → result} {value : context ⊢ argument}
    (notRedex : ∀ body, function ≠ .lam body)
    (functionChild : Buildable function → BuildPremise function)
    (valueChild : Buildable value → BuildPremise value)
    (buildable : Buildable (Phrase.app function value)) :
    BuildPremise (Phrase.app function value) := by
  cases function
  case lam body => exact absurd rfl (notRedex body)
  all_goals
    cases keyHas : Key.infer argument with
    | none =>
        change (_ && _) = true at buildable
        simp [keyHas] at buildable
    | some key =>
    change (_ && _) = true at buildable
    simp only [Bool.and_eq_true] at buildable
    exact fun environment result => by
      conv in buildPlan _ => whnf
      rw [keyHas]
      exact PProd.mk (functionChild buildable.1.2 environment (.memo key result))
        (valueChild buildable.2 environment key.countable.firstOrder)

/-- A buildable phrase's premise, which is units all the way down. Each arm
reads the buildable facts first, while the goal is still `BuildPremise`, and
only then unfolds the builder. The recursion is structural. A redex takes the
beta arm, which reaches its body through the nested pattern, and every other
function takes the memo arm, which hands its children's premises to
`appMemoPremise`. -/
@[trust_claim] noncomputable def buildablePremise : {context : Ctx} → {judgment : Judgment} →
    (phrase : Phrase context judgment) → Buildable phrase → BuildPremise phrase
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .atom _, _
  | _, _, .nat _, _ | _, _, .real _, _ | _, _, .nnrat _, _ | _, _, .positive _, _ | _, _, .interval _, _
  | _, _, .literal _ _, _ | _, _, .nullary _, _ | _, _, .listNil, _ | _, _, .prim .uniform .argsNil, _ => fun _ _ => ()
  | _, _, .pair (left := left) (right := right) leftValue rightValue, buildable => by
      cases leftHas : firstOrder? left with
      | none =>
          change (_ && _) = true at buildable
          simp [leftHas] at buildable
      | some leftType =>
      cases rightHas : firstOrder? right with
      | none =>
          change (_ && _) = true at buildable
          simp [rightHas] at buildable
      | some rightType =>
      change (_ && _) = true at buildable
      simp only [Bool.and_eq_true] at buildable
      exact fun environment _ => by
        conv in buildPlan _ => whnf
        rw [leftHas, rightHas]
        exact PProd.mk (buildablePremise leftValue buildable.1.2 environment leftType.down)
          (buildablePremise rightValue buildable.2 environment rightType.down)
  | _, _, .projectFirst (right := right) child, buildable => by
      cases rightHas : firstOrder? right with
      | none =>
          change (_ && _) = true at buildable
          simp [rightHas] at buildable
      | some rightType =>
      change (_ && _) = true at buildable
      simp only [Bool.and_eq_true] at buildable
      exact fun environment result => by
        conv in buildPlan _ => whnf
        rw [rightHas]
        exact buildablePremise child buildable.2 environment (.product result rightType.down)
  | _, _, .projectSecond (left := left) child, buildable => by
      cases leftHas : firstOrder? left with
      | none =>
          change (_ && _) = true at buildable
          simp [leftHas] at buildable
      | some leftType =>
      change (_ && _) = true at buildable
      simp only [Bool.and_eq_true] at buildable
      exact fun environment result => by
        conv in buildPlan _ => whnf
        rw [leftHas]
        exact buildablePremise child buildable.2 environment (.product leftType.down result)
  | _, _, .inl (left := left) (right := right) child, buildable => by
      cases leftHas : firstOrder? left with
      | none =>
          change (_ && _) = true at buildable
          simp [leftHas] at buildable
      | some leftType =>
      cases rightHas : firstOrder? right with
      | none =>
          change (_ && _) = true at buildable
          simp [rightHas] at buildable
      | some rightType =>
      change (_ && _) = true at buildable
      simp only [Bool.and_eq_true] at buildable
      exact fun environment _ => by
        conv in buildPlan _ => whnf
        rw [leftHas, rightHas]
        exact buildablePremise child buildable.2 environment leftType.down
  | _, _, .inr (left := left) (right := right) child, buildable => by
      cases leftHas : firstOrder? left with
      | none =>
          change (_ && _) = true at buildable
          simp [leftHas] at buildable
      | some leftType =>
      cases rightHas : firstOrder? right with
      | none =>
          change (_ && _) = true at buildable
          simp [rightHas] at buildable
      | some rightType =>
      change (_ && _) = true at buildable
      simp only [Bool.and_eq_true] at buildable
      exact fun environment _ => by
        conv in buildPlan _ => whnf
        rw [leftHas, rightHas]
        exact buildablePremise child buildable.2 environment rightType.down
  | _, _, .valueSumCases (left := left) (right := right) scrutinee firstBranch secondBranch,
      buildable => by
      cases leftHas : firstOrder? left with
      | none =>
          change (_ && _) = true at buildable
          simp [leftHas] at buildable
      | some leftType =>
      cases rightHas : firstOrder? right with
      | none =>
          change (_ && _) = true at buildable
          simp [rightHas] at buildable
      | some rightType =>
      change (_ && _) = true at buildable
      simp only [Bool.and_eq_true] at buildable
      exact fun environment result => by
        conv in buildPlan _ => whnf
        rw [leftHas, rightHas]
        exact PProd.mk (PProd.mk
            (buildablePremise scrutinee buildable.1.1.2 environment
              (.sum leftType.down rightType.down))
            (buildablePremise firstBranch buildable.1.2
              (FirstOrderContext.cons leftType.down environment) result))
          (buildablePremise secondBranch buildable.2
            (FirstOrderContext.cons rightType.down environment) result)
  | _, _, .ite condition thenValue elseValue, buildable => by
      change (_ && _) = true at buildable
      simp only [Bool.and_eq_true] at buildable
      exact fun environment result =>
        PProd.mk (PProd.mk (buildablePremise condition buildable.1.1 environment .bool)
            (buildablePremise thenValue buildable.1.2 environment result))
          (buildablePremise elseValue buildable.2 environment result)
  | _, _, .unary op child, buildable => fun environment _ =>
      buildablePremise child buildable environment op.operand_firstOrder
  | _, _, .binary op left right, buildable => fun environment _ =>
      let operands := Bool.and_eq_true_iff.mp buildable
      PProd.mk (buildablePremise left operands.1 environment op.left_firstOrder)
        (buildablePremise right operands.2 environment op.right_firstOrder)
  | _, _, .atomEq left right, buildable => by
      change (_ && _) = true at buildable
      simp only [Bool.and_eq_true] at buildable
      exact fun environment _ =>
        PProd.mk (buildablePremise left buildable.1 environment .atom)
          (buildablePremise right buildable.2 environment .atom)
  | _, _, .indexEq left right, buildable => by
      change (_ && _) = true at buildable
      simp only [Bool.and_eq_true] at buildable
      exact fun environment _ =>
        PProd.mk (buildablePremise left buildable.1 environment (.index _))
          (buildablePremise right buildable.2 environment (.index _))
  | _, _, .indexArith _ left right, buildable => by
      change (_ && _) = true at buildable
      simp only [Bool.and_eq_true] at buildable
      exact fun environment _ =>
        PProd.mk (buildablePremise left buildable.1 environment (.index _))
          (buildablePremise right buildable.2 environment (.index _))
  | _, _, .reduce _ _ tensor, buildable => fun environment result =>
      buildablePremise tensor buildable environment (.tensor _ result)
  | _, _, .tabulate body, buildable => fun environment result =>
      buildablePremise body buildable (FirstOrderContext.cons (.index _) environment)
        result.tensor_element
  | _, _, .tensorIndex tensor index, buildable => by
      change (_ && _) = true at buildable
      simp only [Bool.and_eq_true] at buildable
      exact fun environment result =>
        PProd.mk (buildablePremise tensor buildable.1 environment (.tensor _ result))
          (buildablePremise index buildable.2 environment (.index _))
  | _, _, .lam (argument := argument) body, buildable => by
      have child := buildablePremise body
      cases keyHas : Key.infer argument with
      | none =>
          change (_ && _) = true at buildable
          simp [keyHas] at buildable
      | some key =>
      change (_ && _) = true at buildable
      simp only [Bool.and_eq_true] at buildable
      exact fun environment result => by
        conv in buildPlan _ => whnf
        rw [keyHas]
        exact child buildable.2
          (FirstOrderContext.cons key.countable.firstOrder environment) result.memo_result
  | _, _, .app (argument := argument) (.lam body) value, buildable => by
      cases argumentHas : firstOrder? argument with
      | none =>
          change (_ && _) = true at buildable
          simp [argumentHas] at buildable
      | some argumentType =>
      change (_ && _) = true at buildable
      simp only [Bool.and_eq_true] at buildable
      exact fun environment result => by
        conv in buildPlan _ => whnf
        rw [argumentHas]
        exact PProd.mk
          (buildablePremise body buildable.1.2
            (FirstOrderContext.cons argumentType.down environment) result)
          (buildablePremise value buildable.2 environment argumentType.down)
  | _, _, .app (.var _) value, buildable
  | _, _, .app (.projectFirst _) value, buildable
  | _, _, .app (.projectSecond _) value, buildable
  | _, _, .app (.valueSumCases _ _ _) value, buildable
  | _, _, .app (.app _ _) value, buildable
  | _, _, .app (.ite _ _ _) value, buildable
  | _, _, .app (.unary _ _) value, buildable
  | _, _, .app (.binary _ _ _) value, buildable
  | _, _, .app (.reduce _ _ _) value, buildable
  | _, _, .app (.tensorIndex _ _) value, buildable
  | _, _, .app (.listFold _ _ _) value, buildable =>
      appMemoPremise (fun _ equal => nomatch equal) (buildablePremise _) (buildablePremise value)
        buildable
  | _, _, .thunk _, buildable => (Bool.false_ne_true buildable).elim
  | _, _, .ret value, buildable => fun environment result =>
      buildablePremise value buildable environment result
  | _, _, .realFn _ argument, buildable => fun environment _ =>
      buildablePremise argument buildable environment .real
  | _, _, .prim (.categorical count _ _) (.argsCons weights .argsNil), buildable =>
      fun environment _ => buildablePremise weights buildable environment (.tensor [count] .nnreal)
  | _, _, .lift source, buildable => fun environment result =>
      buildablePremise source buildable environment result
  | _, _, .bind (first := first) source continuation, buildable => by
      cases firstHas : firstOrder? first with
      | none =>
          change (_ && _) = true at buildable
          simp [firstHas] at buildable
      | some firstType =>
      change (_ && _) = true at buildable
      simp only [Bool.and_eq_true] at buildable
      exact fun environment result => by
        conv in buildPlan _ => whnf
        rw [firstHas]
        exact PProd.mk (buildablePremise source buildable.1.2 environment firstType.down)
          (buildablePremise continuation buildable.2
            (FirstOrderContext.cons firstType.down environment) result)
  | _, _, .score weight, buildable => fun environment _ =>
      buildablePremise weight buildable environment .nnreal
  | _, _, .normalize _, buildable => by
      change false = true at buildable
      exact absurd buildable Bool.false_ne_true
  | _, _, .sumCases (left := left) (right := right) scrutinee firstBranch secondBranch,
      buildable => by
      cases leftHas : firstOrder? left with
      | none =>
          change (_ && _) = true at buildable
          simp [leftHas] at buildable
      | some leftType =>
      cases rightHas : firstOrder? right with
      | none =>
          change (_ && _) = true at buildable
          simp [rightHas] at buildable
      | some rightType =>
      change (_ && _) = true at buildable
      simp only [Bool.and_eq_true] at buildable
      exact fun environment result => by
        conv in buildPlan _ => whnf
        rw [leftHas, rightHas]
        exact PProd.mk (PProd.mk
            (buildablePremise scrutinee buildable.1.1.2 environment
              (.sum leftType.down rightType.down))
            (buildablePremise firstBranch buildable.1.2
              (FirstOrderContext.cons leftType.down environment) result))
          (buildablePremise secondBranch buildable.2
            (FirstOrderContext.cons rightType.down environment) result)
  | _, _, .vmap (argument := argument) values body, buildable => by
      cases argumentHas : firstOrder? argument with
      | none =>
          change (_ && _) = true at buildable
          simp [argumentHas] at buildable
      | some argumentType =>
      change (_ && _) = true at buildable
      simp only [Bool.and_eq_true] at buildable
      exact fun environment result => by
        conv in buildPlan _ => whnf
        rw [argumentHas]
        exact PProd.mk
          (buildablePremise values buildable.1.2 environment (.tensor _ argumentType.down))
          (buildablePremise body buildable.2
            (FirstOrderContext.cons argumentType.down environment) result.tensor_element)
  | _, _, .superpose countable body, buildable => fun environment result =>
      buildablePremise body buildable (FirstOrderContext.cons countable.firstOrder environment)
        result
  | _, _, .mem key body, buildable => fun environment result =>
      buildablePremise body buildable (FirstOrderContext.cons key.countable.firstOrder environment)
        result.memo_result
  | _, _, .force _, buildable => (Bool.false_ne_true buildable).elim
  | _, _, .recur _, buildable => (Bool.false_ne_true buildable).elim
  | _, _, .listCons head tail, buildable => by
      change (_ && _) = true at buildable
      simp only [Bool.and_eq_true] at buildable
      exact fun environment result =>
        PProd.mk (buildablePremise head buildable.1 environment result.list_element)
          (buildablePremise tail buildable.2 environment result)
  | _, _, .listView (element := element) child, buildable => by
      cases itemHas : firstOrder? element with
      | none =>
          change (_ && _) = true at buildable
          simp [itemHas] at buildable
      | some item =>
      change (_ && _) = true at buildable
      simp only [Bool.and_eq_true] at buildable
      exact fun environment _ => by
        conv in buildPlan _ => whnf
        rw [itemHas]
        exact buildablePremise child buildable.2 environment (.list item.down)
  | _, _, .listFold (element := element) (.lam (.lam body)) initial values, buildable => by
      cases itemHas : firstOrder? element with
      | none =>
          change (_ && _) = true at buildable
          simp [itemHas] at buildable
      | some item =>
      change (_ && _) = true at buildable
      simp only [Bool.and_eq_true] at buildable
      exact fun environment result => by
        conv in buildPlan _ => whnf
        rw [itemHas]
        exact PProd.mk (PProd.mk
            (buildablePremise body buildable.1.1.2
              (FirstOrderContext.cons result (FirstOrderContext.cons item.down environment))
              result)
            (buildablePremise initial buildable.1.2 environment result))
          (buildablePremise values buildable.2 environment (.list item.down))
  | _, _, .listFold (.var _) _ _, buildable
  | _, _, .listFold (.projectFirst _) _ _, buildable
  | _, _, .listFold (.projectSecond _) _ _, buildable
  | _, _, .listFold (.valueSumCases _ _ _) _ _, buildable
  | _, _, .listFold (.app _ _) _ _, buildable
  | _, _, .listFold (.ite _ _ _) _ _, buildable
  | _, _, .listFold (.unary _ _) _ _, buildable
  | _, _, .listFold (.binary _ _ _) _ _, buildable
  | _, _, .listFold (.reduce _ _ _) _ _, buildable
  | _, _, .listFold (.tensorIndex _ _) _ _, buildable
  | _, _, .listFold (.listFold _ _ _) _ _, buildable
  | _, _, .listFold (.lam (.var _)) _ _, buildable
  | _, _, .listFold (.lam (.projectFirst _)) _ _, buildable
  | _, _, .listFold (.lam (.projectSecond _)) _ _, buildable
  | _, _, .listFold (.lam (.valueSumCases _ _ _)) _ _, buildable
  | _, _, .listFold (.lam (.app _ _)) _ _, buildable
  | _, _, .listFold (.lam (.ite _ _ _)) _ _, buildable
  | _, _, .listFold (.lam (.unary _ _)) _ _, buildable
  | _, _, .listFold (.lam (.binary _ _ _)) _ _, buildable
  | _, _, .listFold (.lam (.reduce _ _ _)) _ _, buildable
  | _, _, .listFold (.lam (.tensorIndex _ _)) _ _, buildable
  | _, _, .listFold (.lam (.listFold _ _ _)) _ _, buildable =>
      (Bool.false_ne_true buildable).elim
  | _, _, .argsNil, _ | _, _, .argsCons _ _, _ => ⟨⟩
termination_by structural _ _ phrase => phrase

/-- The interpretation of a buildable program, with no premise. -/
@[trust_claim] noncomputable def Interpretation.ofBuildable {context : Ctx} {grade : Grade} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (program : Code context grade ty) (buildable : Buildable program := by rfl) :
    Interpretation environment result program :=
  Interpretation.built environment result program
    (buildablePremise program buildable environment result)

/-- First-order evidence read off `firstOrder?`. At a concrete type `rfl`
supplies the premise, which is how a request that needs the carrier reads it. -/
@[trust_claim] theorem FirstOrder.of_isSome {ty : Ty} (has : (firstOrder? ty).isSome = true) : FirstOrder ty :=
  ((firstOrder? ty).get has).down

/-- Close `FirstOrder ty` at a concrete type, as a request's auto-param. -/
macro "first_order" : tactic => `(tactic| exact RePPL.Ch.Semantics.FirstOrder.of_isSome rfl)

end RePPL.Ch.Semantics
