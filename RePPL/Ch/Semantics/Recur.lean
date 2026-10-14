import RePPL.Ch.Semantics.Meaning
import Problib.Measure.Kernel.Iteration.FixedPoint
import RePPL.Ch.Finite.Rename
import RePPL.Ch.Semantics.FirstOrderDecision
import RePPL.Ch.TypeNotation
import Trust.Claim

set_option autoImplicit false

/-! Positive readings of an open recursive Church body. The thunk itself has
no first-order carrier. A scope erases that binder, retains its position in the
source syntax, and remembers the measurable projection to the captured input.
Each supported constructor acts on a witnessed continuation kernel and carries
its cumulative path increments through the Problib causal-map laws. -/

namespace RePPL.Ch.Semantics

open Problib.Measure Problib.Real

/-- A first-order environment for the ordinary binders around one recursive
thunk, together with its position in the actual Church source context. -/
structure RecurScope {context : Ctx} (environment : FirstOrderContext context)
    (grade : Grade) (ty : Ty) (current : Ctx) where
  erased : Ctx
  firstOrder : FirstOrderContext erased
  insert : Renaming erased current
  drop : Finite.PartialRenaming current erased
  dropInsert : ∀ {value : Ty} (boundVar : Var erased value),
    drop (insert boundVar) = some boundVar
  insertDrop : ∀ {value : Ty} (boundVar : Var current value)
    (image : Var erased value), drop boundVar = some image → insert image = boundVar
  again : Var current (.thunk grade ty)
  dropAgain : drop again = none
  capture : Env base erased → Env base context
  captureMeasurable : MeasurableMap firstOrder.space environment.space capture

namespace RecurScope

/-- The thunk is the head binder; the erased environment is the original one. -/
@[implicit_reducible] def root {context : Ctx} (environment : FirstOrderContext context)
    (grade : Grade) (ty : Ty) :
    RecurScope environment grade ty (.thunk grade ty :: context) where
  erased := context
  firstOrder := environment
  insert := Renaming.weaken _
  drop := fun {_} boundVar => match boundVar with
    | .head => none
    | .tail outer => some outer
  dropInsert := by intro value boundVar; rfl
  insertDrop := by
    intro value boundVar image found
    cases boundVar with
    | head => cases found
    | tail outer =>
        cases found
        rfl
  again := .head
  dropAgain := rfl
  capture := id
  captureMeasurable := MeasurableMap.identity environment.space

/-- A first-order bind extends both the syntax and the erased environment. -/
@[implicit_reducible] def cons {context current : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (scope : RecurScope environment grade ty current)
    {first : Ty} (firstType : FirstOrder first) :
    RecurScope environment grade ty (first :: current) where
  erased := first :: scope.erased
  firstOrder := FirstOrderContext.cons firstType scope.firstOrder
  insert := Renaming.lift scope.insert
  drop := Finite.PartialRenaming.lift scope.drop
  dropInsert := by
    intro value boundVar
    cases boundVar with
    | head => rfl
    | tail outer =>
        change Var.tail <$> scope.drop (scope.insert outer) = some (.tail outer)
        rw [scope.dropInsert outer]
        rfl
  insertDrop := by
    intro value boundVar image found
    cases boundVar with
    | head =>
        cases found
        rfl
    | tail outer =>
        change Var.tail <$> scope.drop outer = some image at found
        cases foundValue : scope.drop outer with
        | none => simp [foundValue] at found
        | some previous =>
            simp only [foundValue] at found
            cases found
            exact congrArg Var.tail (scope.insertDrop outer previous foundValue)
  again := .tail scope.again
  dropAgain := by
    change Var.tail <$> scope.drop scope.again = none
    rw [scope.dropAgain]
    rfl
  capture := fun input => scope.capture input.2
  captureMeasurable :=
    MeasurableMap.comp scope.captureMeasurable
      (Space.second_measurable firstType.space scope.firstOrder.space)

end RecurScope

/-- Erasing a binder freshly inserted by weakening recovers the phrase. -/
theorem Finite.dropHead?_weaken {context : Ctx} {bound : Ty} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    Finite.dropHead? (phrase.weaken bound) = some phrase := by
  unfold Finite.dropHead? Phrase.weaken
  exact (Finite.renameOption_rename phrase (Renaming.weaken bound)
    (fun {_} boundVar => match boundVar with
      | .head => none
      | .tail outer => some outer)
    (fun {_} boundVar => some boundVar) (by intro value boundVar; rfl)).trans
    (Finite.renameOption_identity phrase)

/-- A successful erasure certifies that the source was a weakening. -/
theorem Finite.dropHead?_reflect_weaken {context : Ctx} {bound : Ty}
    {judgment : Judgment} {phrase : Phrase (bound :: context) judgment}
    {dropped : Phrase context judgment}
    (found : Finite.dropHead? phrase = some dropped) :
    dropped.weaken bound = phrase := by
  unfold Finite.dropHead? at found
  exact Finite.rename_of_renameOption phrase _ (Renaming.weaken bound)
    (fun boundVar image defined => by
      cases boundVar with
      | head => cases defined
      | tail outer => cases defined; rfl)
    found

/-- Removing the inserted thunk from a closed code recovers that code. -/
theorem RecurScope.drop_rename {context current : Ctx}
    {environment : FirstOrderContext context} {grade : Grade} {ty : Ty}
    (scope : RecurScope environment grade ty current)
    {judgment : Judgment} (phrase : Phrase scope.erased judgment) :
    Finite.renameOption (phrase.rename scope.insert) scope.drop = some phrase := by
  rw [Finite.renameOption_rename phrase scope.insert scope.drop
    (fun {_} boundVar => some boundVar) (fun boundVar => scope.dropInsert boundVar)]
  exact Finite.renameOption_identity phrase

/-- Outer value substitution preserves whether the root recursive thunk can
be dropped, and substitutes the erased child when it can. -/
theorem RecurScope.root_drop_subst {context target : Ctx} {ty : Ty} {grade : Grade}
    (environment : FirstOrderContext context)
    (targetEnvironment : FirstOrderContext target)
    (body : Code (.thunk grade ty :: context) grade ty)
    (substitution : Substitution context target) :
    Finite.renameOption (body.subst substitution.lift)
      (RecurScope.root targetEnvironment grade ty).drop =
    (Finite.renameOption body (RecurScope.root environment grade ty).drop).map
      (fun dropped => dropped.subst substitution) := by
  apply Finite.renameOption_subst
  intro value boundVar
  cases boundVar with
  | head => rfl
  | tail outer =>
      exact RecurScope.drop_rename (RecurScope.root targetEnvironment grade ty)
        (substitution outer)

/-- A successfully dropped thunk binder reconstructs the original code by
renaming its erased form back into the source context. -/
theorem RecurScope.rename_drop {context current : Ctx}
    {environment : FirstOrderContext context} {grade : Grade} {ty : Ty}
    (scope : RecurScope environment grade ty current)
    {judgment : Judgment} (phrase : Phrase current judgment)
    {dropped : Phrase scope.erased judgment}
    (found : Finite.renameOption phrase scope.drop = some dropped) :
    dropped.rename scope.insert = phrase :=
  Finite.rename_of_renameOption phrase scope.drop scope.insert
    scope.insertDrop found

/-- The independent-code premise is supplied by the enclosing interpretation
graph. It reads code in the erased first-order environment. -/
structure RecurInner where
  read : {context : Ctx} → {grade : Grade} → {ty : Ty} → Code context grade ty →
    (environment : FirstOrderContext context) → (result : FirstOrder ty) →
    Meaning environment result grade → Prop

/-- A supported positive body. A closed child is read without the thunk,
`again` reads the continuation at the captured input, and bind composes two
positive children while retaining its first-order binder. -/
inductive PositiveBody {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner) :
    {current : Ctx} → (scope : RecurScope environment grade ty current) →
      {childGrade : Grade} → {childTy : Ty} → (childResult : FirstOrder childTy) →
      Code current childGrade childTy → Type 1 where
  | independent {current childGrade childTy}
      {scope : RecurScope environment grade ty current}
      {childResult : FirstOrder childTy} (code : Code scope.erased childGrade childTy)
      (meaning : Meaning scope.firstOrder childResult childGrade)
      (reading : inner.read code scope.firstOrder childResult meaning) :
      PositiveBody result inner scope childResult (code.rename scope.insert)
  | call {current} {scope : RecurScope environment grade ty current} :
      PositiveBody result inner scope result (.force (.var scope.again))
  | bind {current first childTy left right}
      {scope : RecurScope environment grade ty current}
      {firstType : FirstOrder first} {childResult : FirstOrder childTy}
      {source : Code current left first}
      {continuation : Code (first :: current) right childTy}
      (sourceReading : PositiveBody result inner scope firstType source)
      (continuationReading : PositiveBody result inner (scope.cons firstType)
        childResult continuation) :
      PositiveBody result inner scope childResult (.bind source continuation)
  | sumCases {current left right childTy childGrade}
      {scope : RecurScope environment grade ty current}
      (leftType : FirstOrder left) (rightType : FirstOrder right)
      {childResult : FirstOrder childTy}
      (scrutinee : scope.erased ⊢ left ⊕ right)
      {pure : Pure scrutinee}
      (measurable : ValueMeasurable scope.firstOrder (.sum leftType rightType)
        scrutinee pure)
      {first : Code (left :: current) childGrade childTy}
      {second : Code (right :: current) childGrade childTy}
      (firstReading : PositiveBody result inner (scope.cons leftType) childResult first)
      (secondReading : PositiveBody result inner (scope.cons rightType) childResult second) :
      PositiveBody result inner scope childResult
        (.sumCases (scrutinee.rename scope.insert) first second)

/-- Independent closed readings are functional at every grade. -/
def RecurInner.Functional (inner : RecurInner) : Prop :=
  ∀ {context : Ctx} {grade : Grade} {ty : Ty}
    (code : Code context grade ty) {environment : FirstOrderContext context}
    {result : FirstOrder ty} {first second : Meaning environment result grade},
    inner.read code environment result first →
      inner.read code environment result second → first.kernel = second.kernel

/-- Two positive readings have the same recursive skeleton and equal kernels
at every independent child. The source code of each child may differ. -/
inductive PositiveBody.KernelAgree
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner) :
    {current : Ctx} → {scope : RecurScope environment grade ty current} →
      {childGrade : Grade} → {childTy : Ty} → {childResult : FirstOrder childTy} →
      {leftCode rightCode : Code current childGrade childTy} →
      PositiveBody result inner scope childResult leftCode →
      PositiveBody result inner scope childResult rightCode → Prop where
  | independent {current childGrade childTy}
      {scope : RecurScope environment grade ty current}
      {childResult : FirstOrder childTy}
      (leftCode rightCode : Code scope.erased childGrade childTy)
      (leftMeaning rightMeaning : Meaning scope.firstOrder childResult childGrade)
      (leftReading : inner.read leftCode scope.firstOrder childResult leftMeaning)
      (rightReading : inner.read rightCode scope.firstOrder childResult rightMeaning)
      (same : leftMeaning.kernel = rightMeaning.kernel) :
      KernelAgree result inner (.independent leftCode leftMeaning leftReading)
        (.independent rightCode rightMeaning rightReading)
  | call {current} {scope : RecurScope environment grade ty current} :
      KernelAgree result inner (PositiveBody.call (scope := scope)) PositiveBody.call
  | bind {current first childTy left right}
      {scope : RecurScope environment grade ty current}
      {firstType : FirstOrder first} {childResult : FirstOrder childTy}
      {leftSource rightSource : Code current left first}
      {leftContinuation rightContinuation : Code (first :: current) right childTy}
      {leftFirst : PositiveBody result inner scope firstType leftSource}
      {rightFirst : PositiveBody result inner scope firstType rightSource}
      {leftSecond : PositiveBody result inner (scope.cons firstType) childResult leftContinuation}
      {rightSecond : PositiveBody result inner (scope.cons firstType) childResult rightContinuation}
      (firstAgree : KernelAgree result inner leftFirst rightFirst)
      (secondAgree : KernelAgree result inner leftSecond rightSecond) :
      KernelAgree result inner (.bind leftFirst leftSecond) (.bind rightFirst rightSecond)
  | sumCases {current left right childTy childGrade}
      {scope : RecurScope environment grade ty current}
      (leftType : FirstOrder left) (rightType : FirstOrder right)
      {childResult : FirstOrder childTy}
      (scrutinee : scope.erased ⊢ left ⊕ right)
      {pure : Pure scrutinee}
      (measurable : ValueMeasurable scope.firstOrder (.sum leftType rightType)
        scrutinee pure)
      {leftFirst rightFirst : Code (left :: current) childGrade childTy}
      {leftSecond rightSecond : Code (right :: current) childGrade childTy}
      {firstLeft : PositiveBody result inner (scope.cons leftType) childResult leftFirst}
      {firstRight : PositiveBody result inner (scope.cons leftType) childResult rightFirst}
      {secondLeft : PositiveBody result inner (scope.cons rightType) childResult leftSecond}
      {secondRight : PositiveBody result inner (scope.cons rightType) childResult rightSecond}
      (firstAgree : KernelAgree result inner firstLeft firstRight)
      (secondAgree : KernelAgree result inner secondLeft secondRight) :
      KernelAgree result inner
        (.sumCases leftType rightType scrutinee measurable firstLeft secondLeft)
        (.sumCases leftType rightType scrutinee measurable firstRight secondRight)

/-- A source-directed recognition leaves only the semantic evidence needed to
construct the unique selected positive reading. -/
structure PositiveBodyPlan {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    {current : Ctx} (scope : RecurScope environment grade ty current)
    {childGrade : Grade} {childTy : Ty} (childResult : FirstOrder childTy)
    (code : Code current childGrade childTy) where
  Premise : Type
  reconstruct : Premise → PositiveBody result inner scope childResult code
  agree : inner.Functional → ∀ first second : Premise,
    PositiveBody.KernelAgree result inner (reconstruct first) (reconstruct second)

/-- The named premise of an unsupported open recursive body. -/
inductive UnsupportedRecurBody {context : Ctx} {grade : Grade} {ty : Ty}
    (code : Code context grade ty) : Type

def PositiveBodyPlan.unsupported
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} {result : FirstOrder ty} {inner : RecurInner}
    {current : Ctx} (scope : RecurScope environment grade ty current)
    {childGrade : Grade} {childTy : Ty} (childResult : FirstOrder childTy)
    (code : Code current childGrade childTy) :
    PositiveBodyPlan result inner scope childResult code where
  Premise := UnsupportedRecurBody code
  reconstruct := fun impossible => nomatch impossible
  agree := by intro _ impossible; nomatch impossible

/-- The evidence request for a child known to omit the recursive binder. -/
@[implicit_reducible] def PositiveBody.independentPlan
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    {current : Ctx} (scope : RecurScope environment grade ty current)
    {childGrade : Grade} {childTy : Ty} (childResult : FirstOrder childTy)
    (code : Code current childGrade childTy)
    (dropped : Code scope.erased childGrade childTy)
    (found : Finite.renameOption code scope.drop = some dropped) :
    PositiveBodyPlan result inner scope childResult code where
  Premise := Σ' meaning : Meaning scope.firstOrder childResult childGrade,
    inner.read dropped scope.firstOrder childResult meaning
  reconstruct := fun ⟨meaning, reading⟩ => by
    rw [← scope.rename_drop code found]
    exact .independent dropped meaning reading
  agree := by
    intro functional ⟨firstMeaning, firstReading⟩ ⟨secondMeaning, secondReading⟩
    cases scope.rename_drop code found
    change PositiveBody.KernelAgree result inner
      (.independent dropped firstMeaning firstReading)
      (.independent dropped secondMeaning secondReading)
    exact .independent dropped dropped firstMeaning secondMeaning firstReading
      secondReading (functional dropped firstReading secondReading)

/-- A closed child is recognized before any open constructor is inspected. -/
def PositiveBody.closedPlan
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    {current : Ctx} (scope : RecurScope environment grade ty current)
    {childGrade : Grade} {childTy : Ty} (childResult : FirstOrder childTy)
    (code : Code current childGrade childTy) :
    Option (PositiveBodyPlan result inner scope childResult code) :=
  if present : (Finite.renameOption code scope.drop).isSome then
    let dropped := (Finite.renameOption code scope.drop).get present
    have found : Finite.renameOption code scope.drop = some dropped :=
      (Option.some_get present).symm
    some (independentPlan result inner scope childResult code dropped found)
  else none

theorem PositiveBody.closedPlan_of_some
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    {current : Ctx} (scope : RecurScope environment grade ty current)
    {childGrade : Grade} {childTy : Ty} (childResult : FirstOrder childTy)
    (code : Code current childGrade childTy)
    (dropped : Code scope.erased childGrade childTy)
    (found : Finite.renameOption code scope.drop = some dropped) :
    closedPlan result inner scope childResult code =
      some (independentPlan result inner scope childResult code dropped found) := by
  unfold closedPlan
  simp only [found, Option.isSome_some, ↓reduceDIte, Option.get_some]

theorem PositiveBody.closedPlan_of_none
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    {current : Ctx} (scope : RecurScope environment grade ty current)
    {childGrade : Grade} {childTy : Ty} (childResult : FirstOrder childTy)
    (code : Code current childGrade childTy)
    (found : Finite.renameOption code scope.drop = none) :
    closedPlan result inner scope childResult code = none := by
  unfold closedPlan
  simp [found]

/-- A force is recursive only when it selects this scope's bound thunk. -/
def PositiveBody.callPlan
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    {current : Ctx} (scope : RecurScope environment grade ty current)
    {callGrade : Grade} {callTy : Ty} (childResult : FirstOrder callTy)
    (value : Val current (.thunk callGrade callTy)) :
    PositiveBodyPlan result inner scope childResult (.force value) :=
  match value with
  | .var boundVar =>
      if sameGrade : callGrade = grade then
        if sameTy : callTy = ty then
          by
            cases sameGrade
            cases sameTy
            if sameVar : boundVar = scope.again then
              cases sameVar
              let reconstruct : PUnit → PositiveBody result inner scope childResult
                  (.force (.var scope.again)) := fun _ => .call
              refine { Premise := PUnit, reconstruct := reconstruct, agree := ?_ }
              intro _ _ _
              exact .call
            else exact PositiveBodyPlan.unsupported scope childResult _
        else PositiveBodyPlan.unsupported scope childResult _
      else PositiveBodyPlan.unsupported scope childResult _
  | other => PositiveBodyPlan.unsupported scope childResult (.force other)

/-- At this scope's own thunk, the call plan asks for no evidence and
reconstructs the recursive call. -/
theorem PositiveBody.callPlan_again
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    {current : Ctx} (scope : RecurScope environment grade ty current) :
    callPlan result inner scope result (.var scope.again) =
      { Premise := PUnit
        reconstruct := fun _ => .call
        agree := fun _ _ _ => .call } := by
  unfold callPlan
  rw [PositiveBody.callPlan.match_1.eq_1, dite_eq_left rfl, dite_eq_left rfl]
  dsimp only
  rw [dite_eq_left rfl]

/-- A call plan with evidence forces this scope's own thunk, at its grade
and result type. -/
theorem PositiveBody.callPlan_premise
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    {current : Ctx} (scope : RecurScope environment grade ty current)
    {callGrade : Grade} {callTy : Ty} (childResult : FirstOrder callTy)
    (value : Val current (.thunk callGrade callTy))
    (premise : (callPlan result inner scope childResult value).Premise) :
    ∃ (_ : callGrade = grade) (_ : callTy = ty),
      HEq value (Val.var scope.again) ∧ HEq childResult result := by
  revert premise
  unfold callPlan
  split
  · rename_i boundVar
    split
    · rename_i sameGrade
      subst sameGrade
      split
      · rename_i sameTy
        subst sameTy
        dsimp only
        split
        · rename_i sameVar
          subst sameVar
          intro _
          exact ⟨rfl, rfl, HEq.rfl, HEq.rfl⟩
        · intro impossible
          nomatch impossible
      · intro impossible
        nomatch impossible
    · intro impossible
      nomatch impossible
  · intro impossible
    nomatch impossible

/-- A child uses its independent reading when the recursive thunk can be
dropped, and the supplied open plan otherwise. The recognizer reads every child
through this one function, so a child plan and a whole-body plan unfold alike. -/
def PositiveBody.childPlan
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    {current : Ctx} (scope : RecurScope environment grade ty current)
    {childGrade : Grade} {childTy : Ty} (childResult : FirstOrder childTy)
    (code : Code current childGrade childTy)
    (openPlan : PositiveBodyPlan result inner scope childResult code) :
    PositiveBodyPlan result inner scope childResult code :=
  match closedPlan result inner scope childResult code with
  | some plan => plan
  | none => openPlan

/-- A bind asks for the evidence of both children and composes their readings. -/
def PositiveBody.bindPlan
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    {current : Ctx} (scope : RecurScope environment grade ty current)
    {first childTy : Ty} {left right : Grade} (firstType : FirstOrder first)
    (childResult : FirstOrder childTy) {source : Code current left first}
    {continuation : Code (first :: current) right childTy}
    (sourcePlan : PositiveBodyPlan result inner scope firstType source)
    (continuationPlan : PositiveBodyPlan result inner (scope.cons firstType) childResult
      continuation) :
    PositiveBodyPlan result inner scope childResult (.bind source continuation) where
  Premise := sourcePlan.Premise × continuationPlan.Premise
  reconstruct := fun premises => .bind
    (sourcePlan.reconstruct premises.1)
    (continuationPlan.reconstruct premises.2)
  agree := by
    intro functional first second
    exact .bind (sourcePlan.agree functional first.1 second.1)
      (continuationPlan.agree functional first.2 second.2)

/-- A case split whose scrutinee omits the recursive thunk asks for the
scrutinee's measurability and the evidence of both branches. -/
def PositiveBody.sumCasesPlan
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    {current : Ctx} (scope : RecurScope environment grade ty current)
    {left right childTy : Ty} {childGrade : Grade}
    (leftType : FirstOrder left) (rightType : FirstOrder right)
    (childResult : FirstOrder childTy) {scrutinee : current ⊢ left ⊕ right}
    {first : Code (left :: current) childGrade childTy}
    {second : Code (right :: current) childGrade childTy}
    (dropped : scope.erased ⊢ left ⊕ right)
    (found : Finite.renameOption scrutinee scope.drop = some dropped)
    (firstPlan : PositiveBodyPlan result inner (scope.cons leftType) childResult first)
    (secondPlan : PositiveBodyPlan result inner (scope.cons rightType) childResult second) :
    PositiveBodyPlan result inner scope childResult (.sumCases scrutinee first second) where
  Premise := (Σ' pure : Pure dropped,
      ValueMeasurable scope.firstOrder (.sum leftType rightType) dropped pure) ×
    firstPlan.Premise × secondPlan.Premise
  reconstruct := by
    intro premise
    rcases premise with ⟨⟨pure, measurable⟩, leftPremise, rightPremise⟩
    rw [← scope.rename_drop scrutinee found]
    exact .sumCases leftType rightType dropped measurable
      (firstPlan.reconstruct leftPremise) (secondPlan.reconstruct rightPremise)
  agree := by
    intro functional first second
    rcases first with ⟨⟨firstPure, firstMeasurable⟩, firstLeft, firstRight⟩
    rcases second with ⟨⟨secondPure, secondMeasurable⟩, secondLeft, secondRight⟩
    cases scope.rename_drop scrutinee found
    change PositiveBody.KernelAgree result inner
      (.sumCases leftType rightType dropped firstMeasurable
        (firstPlan.reconstruct firstLeft) (secondPlan.reconstruct firstRight))
      (.sumCases leftType rightType dropped secondMeasurable
        (firstPlan.reconstruct secondLeft) (secondPlan.reconstruct secondRight))
    exact .sumCases leftType rightType dropped firstMeasurable
      (firstPlan.agree functional firstLeft secondLeft)
      (secondPlan.agree functional firstRight secondRight)

/-- The syntax-indexed motive of the open-body recognizer. -/
def PositiveBody.RecognizeMotive
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    (current : Ctx) : (judgment : Judgment) → Phrase current judgment → Type 1
  | .code _ childTy, code =>
      (scope : RecurScope environment grade ty current) →
      (childResult : FirstOrder childTy) →
      PositiveBodyPlan result inner scope childResult code
  | .val _, _ => PUnit
  | .args _, _ => PUnit

/-- Read an open body structurally. Each child goes through `childPlan`, so
the closed test precedes use of the structural induction hypothesis. -/
noncomputable def PositiveBody.recognizeOpen
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    {current : Ctx} {judgment : Judgment} (phrase : Phrase current judgment) :
    RecognizeMotive (environment := environment) (grade := grade) result inner
      current judgment phrase := by
  induction phrase
  case force value _ =>
    intro scope childResult
    exact callPlan result inner scope childResult value
  case bind source continuation sourceInduction continuationInduction =>
    intro scope childResult
    exact match firstOrder? _ with
      | none => PositiveBodyPlan.unsupported scope childResult _
      | some firstType =>
          bindPlan result inner scope firstType.down childResult
            (childPlan result inner scope firstType.down source
              (sourceInduction scope firstType.down))
            (childPlan result inner (scope.cons firstType.down) childResult continuation
              (continuationInduction (scope.cons firstType.down) childResult))
  case sumCases scrutinee first second _ firstInduction secondInduction =>
    intro scope childResult
    exact match firstOrder? _, firstOrder? _ with
      | some leftType, some rightType =>
          match scrutineeFound : Finite.renameOption scrutinee scope.drop with
          | some dropped =>
              sumCasesPlan result inner scope leftType.down rightType.down childResult
                dropped scrutineeFound
                (childPlan result inner (scope.cons leftType.down) childResult first
                  (firstInduction (scope.cons leftType.down) childResult))
                (childPlan result inner (scope.cons rightType.down) childResult second
                  (secondInduction (scope.cons rightType.down) childResult))
          | none => PositiveBodyPlan.unsupported scope childResult _
      | _, _ => PositiveBodyPlan.unsupported scope childResult _
  all_goals first
    | exact ⟨⟩
    | exact fun scope childResult => PositiveBodyPlan.unsupported scope childResult _

/-- The deterministic source-directed plan. It tries dropping the thunk
first, then force of that thunk, bind, or sum cases. Every other open body
leaves the named `UnsupportedRecurBody` premise. -/
noncomputable def PositiveBody.recognize
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    {current : Ctx} (scope : RecurScope environment grade ty current)
    {childGrade : Grade} {childTy : Ty} (childResult : FirstOrder childTy)
    (code : Code current childGrade childTy) :
    PositiveBodyPlan result inner scope childResult code :=
  childPlan result inner scope childResult code (recognizeOpen result inner code scope childResult)

/-- A child whose recursive thunk can be dropped reads through its
independent plan. -/
theorem PositiveBody.recognize_of_some
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    {current : Ctx} (scope : RecurScope environment grade ty current)
    {childGrade : Grade} {childTy : Ty} (childResult : FirstOrder childTy)
    (code : Code current childGrade childTy)
    (dropped : Code scope.erased childGrade childTy)
    (found : Finite.renameOption code scope.drop = some dropped) :
    recognize result inner scope childResult code =
      independentPlan result inner scope childResult code dropped found := by
  unfold recognize childPlan
  rw [closedPlan_of_some result inner scope childResult code dropped found]

/-- Any other child reads through the open recognizer. -/
theorem PositiveBody.recognize_of_none
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    {current : Ctx} (scope : RecurScope environment grade ty current)
    {childGrade : Grade} {childTy : Ty} (childResult : FirstOrder childTy)
    (code : Code current childGrade childTy)
    (found : Finite.renameOption code scope.drop = none) :
    recognize result inner scope childResult code =
      recognizeOpen result inner code scope childResult := by
  unfold recognize childPlan
  rw [closedPlan_of_none result inner scope childResult code found]

/-- An open bind with a first-order binder reads both children through the
recognizer. -/
theorem PositiveBody.recognizeOpen_bind
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    {current : Ctx} {first childTy : Ty} {left right : Grade}
    (source : Code current left first) (continuation : Code (first :: current) right childTy)
    (scope : RecurScope environment grade ty current) (childResult : FirstOrder childTy)
    (firstType : PLift (FirstOrder first)) (found : firstOrder? first = some firstType) :
    recognizeOpen result inner (.bind source continuation) scope childResult =
      bindPlan result inner scope firstType.down childResult
        (recognize result inner scope firstType.down source)
        (recognize result inner (scope.cons firstType.down) childResult continuation) := by
  unfold recognizeOpen
  dsimp only
  rw [found]
  rfl

/-- An open case split with first-order branches and an independent scrutinee
reads both branches through the recognizer. -/
theorem PositiveBody.recognizeOpen_sumCases
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    {current : Ctx} {left right childTy : Ty} {childGrade : Grade}
    (scrutinee : current ⊢ left ⊕ right)
    (first : Code (left :: current) childGrade childTy)
    (second : Code (right :: current) childGrade childTy)
    (scope : RecurScope environment grade ty current) (childResult : FirstOrder childTy)
    (leftType : PLift (FirstOrder left)) (rightType : PLift (FirstOrder right))
    (leftFound : firstOrder? left = some leftType)
    (rightFound : firstOrder? right = some rightType)
    (dropped : scope.erased ⊢ left ⊕ right)
    (found : Finite.renameOption scrutinee scope.drop = some dropped) :
    recognizeOpen result inner (.sumCases scrutinee first second) scope childResult =
      sumCasesPlan result inner scope leftType.down rightType.down childResult dropped found
        (recognize result inner (scope.cons leftType.down) childResult first)
        (recognize result inner (scope.cons rightType.down) childResult second) := by
  unfold recognizeOpen
  dsimp only
  rw [leftFound, rightFound]
  dsimp only
  split
  · rename_i selected selectedFound
    cases found.symm.trans selectedFound
    rfl
  · rename_i missing
    rw [found] at missing
    cases missing

/-- A bind plan with evidence has a first-order binder. -/
theorem PositiveBody.recognizeOpen_bind_premise
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    {current : Ctx} {first childTy : Ty} {left right : Grade}
    (source : Code current left first) (continuation : Code (first :: current) right childTy)
    (scope : RecurScope environment grade ty current) (childResult : FirstOrder childTy)
    (premise : (recognizeOpen result inner (.bind source continuation) scope
      childResult).Premise) :
    ∃ firstType, firstOrder? first = some firstType := by
  revert premise
  unfold recognizeOpen
  dsimp only
  split
  · intro impossible
    nomatch impossible
  · rename_i firstType found
    intro _
    exact ⟨firstType, found⟩

/-- A case-split plan with evidence has first-order branches and a
scrutinee that omits the recursive thunk. -/
theorem PositiveBody.recognizeOpen_sumCases_premise
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    {current : Ctx} {left right childTy : Ty} {childGrade : Grade}
    (scrutinee : current ⊢ left ⊕ right)
    (first : Code (left :: current) childGrade childTy)
    (second : Code (right :: current) childGrade childTy)
    (scope : RecurScope environment grade ty current) (childResult : FirstOrder childTy)
    (premise : (recognizeOpen result inner (.sumCases scrutinee first second) scope
      childResult).Premise) :
    ∃ leftType rightType dropped, firstOrder? left = some leftType ∧
      firstOrder? right = some rightType ∧
      Finite.renameOption scrutinee scope.drop = some dropped := by
  revert premise
  unfold recognizeOpen
  dsimp only
  split
  · rename_i leftType rightType leftFound rightFound
    split
    · rename_i dropped found
      intro _
      exact ⟨leftType, rightType, dropped, leftFound, rightFound, found⟩
    · intro impossible
      nomatch impossible
  · intro impossible
    nomatch impossible

/-- Closed code takes the independent arm. A composite arm is used only when
dropping the recursive thunk fails, so the source syntax selects the shape of
its positive reading. -/
def PositiveBody.Canonical
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} {result : FirstOrder ty} {inner : RecurInner} :
    {current : Ctx} → {scope : RecurScope environment grade ty current} →
      {childGrade : Grade} → {childTy : Ty} → {childResult : FirstOrder childTy} →
      {code : Code current childGrade childTy} →
      PositiveBody result inner scope childResult code → Prop
  | _, _, _, _, _, _, .independent _ _ _ => True
  | _, _, _, _, _, _, .call => True
  | _, scope, _, _, _, _, .bind (source := source) (continuation := continuation)
      sourceReading continuationReading =>
      Finite.renameOption (.bind source continuation) scope.drop = none ∧
        sourceReading.Canonical ∧ continuationReading.Canonical
  | _, scope, _, _, _, _, .sumCases (first := first) (second := second)
      _ _ scrutinee _ firstReading secondReading =>
      Finite.renameOption
        (.sumCases (scrutinee.rename scope.insert) first second) scope.drop = none ∧
        firstReading.Canonical ∧ secondReading.Canonical

/-- The causal kernel expression derived from a supported body. -/
noncomputable def PositiveBody.kernelMap
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} {result : FirstOrder ty} {inner : RecurInner} :
    {current : Ctx} → {scope : RecurScope environment grade ty current} →
      {childGrade : Grade} → {childTy : Ty} → {childResult : FirstOrder childTy} →
      {code : Code current childGrade childTy} →
      (body : PositiveBody result inner scope childResult code) →
      Kernel.CausalPrefixMap environment.space result.space scope.firstOrder.space
        childResult.space
  | _, _, _, _, _, _, .independent _ meaning _ =>
      Kernel.CausalPrefixMap.constant environment.space result.space
        ⟨meaning.kernel, meaning.sfinite⟩
  | _, scope, _, _, _, _, .call =>
      (Kernel.CausalPrefixMap.identity environment.space result.space).precomp
        scope.capture scope.captureMeasurable
  | _, scope, _, _, _, _, .bind sourceReading continuationReading =>
      let first := sourceReading.kernelMap
      let second := continuationReading.kernelMap
      ((first.attach).map
        (fun pair => (pair.2, pair.1))
        (Space.swap_measurable scope.firstOrder.space _)).compose second
  | _, _, _, _, _, _, .sumCases leftType rightType scrutinee measurable
      firstReading secondReading =>
      (firstReading.kernelMap.copair secondReading.kernelMap).precomp _
        (Meaning.sum_environment_measurable leftType rightType scrutinee measurable)

/-- An independent reading contributes its child's kernel as a constant
expression. -/
theorem PositiveBody.independentPlan_kernelMap
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    {current : Ctx} (scope : RecurScope environment grade ty current)
    {childGrade : Grade} {childTy : Ty} (childResult : FirstOrder childTy)
    (code : Code current childGrade childTy)
    (dropped : Code scope.erased childGrade childTy)
    (found : Finite.renameOption code scope.drop = some dropped)
    (premise : (independentPlan result inner scope childResult code dropped found).Premise) :
    ((independentPlan result inner scope childResult code dropped found).reconstruct
      premise).kernelMap =
      Kernel.CausalPrefixMap.constant environment.space result.space
        ⟨premise.1.kernel, premise.1.sfinite⟩ := by
  obtain ⟨meaning, reading⟩ := premise
  have shape := scope.rename_drop code found
  subst shape
  rfl

/-- A reconstructed case split has the kernel expression of its explicit
positive constructor on the erased scrutinee. -/
theorem PositiveBody.sumCasesPlan_kernelMap
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    {current : Ctx} (scope : RecurScope environment grade ty current)
    {left right childTy : Ty} {childGrade : Grade}
    (leftType : FirstOrder left) (rightType : FirstOrder right)
    (childResult : FirstOrder childTy) {scrutinee : current ⊢ left ⊕ right}
    {first : Code (left :: current) childGrade childTy}
    {second : Code (right :: current) childGrade childTy}
    (dropped : scope.erased ⊢ left ⊕ right)
    (found : Finite.renameOption scrutinee scope.drop = some dropped)
    (firstPlan : PositiveBodyPlan result inner (scope.cons leftType) childResult first)
    (secondPlan : PositiveBodyPlan result inner (scope.cons rightType) childResult second)
    (premise : (sumCasesPlan result inner scope leftType rightType childResult dropped found
      firstPlan secondPlan).Premise) :
    ((sumCasesPlan result inner scope leftType rightType childResult dropped found
      firstPlan secondPlan).reconstruct premise).kernelMap =
      (PositiveBody.sumCases leftType rightType dropped premise.1.2
        (firstPlan.reconstruct premise.2.1) (secondPlan.reconstruct premise.2.2)).kernelMap := by
  obtain ⟨⟨pure, measurable⟩, leftPremise, rightPremise⟩ := premise
  have shape := scope.rename_drop scrutinee found
  subst shape
  rfl

/-- Skeleton agreement gives the same operator kernel at every witnessed
continuation. The s-finite witnesses themselves need not be equal. -/
theorem PositiveBody.KernelAgree.operator_congr
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} {result : FirstOrder ty} {inner : RecurInner}
    {current : Ctx} {scope : RecurScope environment grade ty current}
    {childGrade : Grade} {childTy : Ty} {childResult : FirstOrder childTy}
    {leftCode rightCode : Code current childGrade childTy}
    {left : PositiveBody result inner scope childResult leftCode}
    {right : PositiveBody result inner scope childResult rightCode}
    (agree : PositiveBody.KernelAgree result inner left right)
    (continuation : Kernel.SFiniteKernel environment.space result.space) :
    (left.kernelMap.operator continuation).kernel =
      (right.kernelMap.operator continuation).kernel := by
  induction agree with
  | independent _ _ _ _ _ _ same => exact same
  | call => rfl
  | bind _ _ firstIH secondIH =>
      dsimp only [PositiveBody.kernelMap, Kernel.CausalPrefixMap.compose,
        Kernel.CausalPrefixMap.map, Kernel.CausalPrefixMap.attach]
      rw [Kernel.attach_congr_kernel _ _ firstIH, secondIH]
  | sumCases _ _ _ _ _ _ firstIH secondIH =>
      dsimp only [PositiveBody.kernelMap, Kernel.CausalPrefixMap.copair,
        Kernel.CausalPrefixMap.precomp]
      rw [firstIH, secondIH]

/-- A supported body yields an s-finite least kernel from the cumulative
increments of its positive syntax derivation. -/
@[trust_claim] noncomputable def PositiveBody.leastKernel
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} {result : FirstOrder ty} {inner : RecurInner}
    {body : Code (.thunk grade ty :: context) grade ty}
    (reading : PositiveBody result inner (RecurScope.root environment grade ty)
      result body) : Kernel.SFiniteKernel environment.space result.space :=
  let expression := reading.kernelMap
  let continuous := expression.toContinuous
  let action := expression.toOperator
  Kernel.sfiniteLeastFixedPoint expression.operator continuous
    (fun count => (action.fixedIncrements count).kernel)
    (fun count => (action.fixedIncrements count).sfinite)
    (action.approximant_eq_prefixSum expression.operator continuous)

/-- Equal independent kernels and the same recursive skeleton give equal
least kernels, even when their s-finite witnesses or source bodies differ. -/
theorem PositiveBody.leastKernel_congr
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} {result : FirstOrder ty} {inner : RecurInner}
    {leftBody rightBody : Code (.thunk grade ty :: context) grade ty}
    (left : PositiveBody result inner (RecurScope.root environment grade ty)
      result leftBody)
    (right : PositiveBody result inner (RecurScope.root environment grade ty)
      result rightBody)
    (agree : PositiveBody.KernelAgree result inner left right) :
    left.leastKernel.kernel = right.leastKernel.kernel := by
  have compatible : ∀ (first second : Kernel.SFiniteKernel environment.space result.space),
      first.kernel = second.kernel →
      (left.kernelMap.operator first).kernel = (right.kernelMap.operator second).kernel := by
    intro first second equal
    exact (Kernel.PrefixContinuous.congr_kernel left.kernelMap.operator
      left.kernelMap.toContinuous first second equal).trans (agree.operator_congr second)
  have stage : ∀ count,
      (Kernel.sfiniteFixedPointApproximant left.kernelMap.operator count).kernel =
        (Kernel.sfiniteFixedPointApproximant right.kernelMap.operator count).kernel := by
    intro count
    induction count with
    | zero => rfl
    | succ count induction => exact compatible _ _ induction
  change Kernel.iSupIncreasing _ _ = Kernel.iSupIncreasing _ _
  congr 1
  funext count
  exact stage count

/-- The fuel-bounded interpretation of a supported recursive body. -/
noncomputable def PositiveBody.unroll
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} {result : FirstOrder ty} {inner : RecurInner}
    {body : Code (.thunk grade ty :: context) grade ty}
    (reading : PositiveBody result inner (RecurScope.root environment grade ty)
      result body) (count : Nat) : Kernel environment.space result.space :=
  (Kernel.sfiniteFixedPointApproximant reading.kernelMap.operator count).kernel

/-- A substitution-compatible pair of selected body readings has the same
least kernel after precomposing the source environment. The body syntax proof
supplies `compatible`; the fixed-point transport is shared with Problib. -/
@[trust_claim] theorem PositiveBody.leastKernel_precomp
    {source target : Ctx} {grade : Grade} {ty : Ty}
    {sourceEnvironment : FirstOrderContext source}
    {targetEnvironment : FirstOrderContext target}
    {result : FirstOrder ty} {inner : RecurInner}
    {sourceBody : Code (.thunk grade ty :: source) grade ty}
    {targetBody : Code (.thunk grade ty :: target) grade ty}
    (sourceReading : PositiveBody result inner
      (RecurScope.root sourceEnvironment grade ty) result sourceBody)
    (targetReading : PositiveBody result inner
      (RecurScope.root targetEnvironment grade ty) result targetBody)
    (function : Env base target → Env base source)
    (measurable : MeasurableMap targetEnvironment.space sourceEnvironment.space function)
    (compatible : ∀ (first : Kernel.SFiniteKernel sourceEnvironment.space result.space)
      (second : Kernel.SFiniteKernel targetEnvironment.space result.space),
      second.kernel = first.kernel.precomp function measurable →
      (targetReading.kernelMap.operator second).kernel =
        (sourceReading.kernelMap.operator first).kernel.precomp function measurable) :
    targetReading.leastKernel.kernel =
      sourceReading.leastKernel.kernel.precomp function measurable := by
  exact Kernel.sfiniteLeastFixedPoint_precomp
    sourceReading.kernelMap.operator sourceReading.kernelMap.toContinuous
    (fun count => (sourceReading.kernelMap.toOperator.fixedIncrements count).kernel)
    (fun count => (sourceReading.kernelMap.toOperator.fixedIncrements count).sfinite)
    (sourceReading.kernelMap.toOperator.approximant_eq_prefixSum
      sourceReading.kernelMap.operator sourceReading.kernelMap.toContinuous)
    targetReading.kernelMap.operator targetReading.kernelMap.toContinuous
    (fun count => (targetReading.kernelMap.toOperator.fixedIncrements count).kernel)
    (fun count => (targetReading.kernelMap.toOperator.fixedIncrements count).sfinite)
    (targetReading.kernelMap.toOperator.approximant_eq_prefixSum
      targetReading.kernelMap.operator targetReading.kernelMap.toContinuous)
    function measurable compatible

/-- The least reading is the supremum of its zero-based fuel unrollings. -/
theorem PositiveBody.leastKernel_apply_measurable
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} {result : FirstOrder ty} {inner : RecurInner}
    {body : Code (.thunk grade ty :: context) grade ty}
    (reading : PositiveBody result inner (RecurScope.root environment grade ty)
      result body) (input : Env base context)
    {region : Set (ty.denote base)} (measurable : result.space.Measurable region) :
    reading.leastKernel.kernel input region =
      ENNReal.iSup (fun count => reading.unroll count input region) := by
  change Kernel.iSupIncreasing
      (fun count => (Kernel.sfiniteFixedPointApproximant reading.kernelMap.operator count).kernel)
      (Kernel.sfiniteFixedPointApproximant_monotone _ reading.kernelMap.toContinuous)
      input region = _
  exact Kernel.iSupIncreasing_apply_measurable _ _ input measurable

/-- A probability-grade recursive program must finish with mass one at every
captured input. This is the scientific termination premise of the rule. -/
@[trust_claim] def PositiveBody.AlmostSure
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} {result : FirstOrder ty} {inner : RecurInner}
    {body : Code (.thunk grade ty :: context) grade ty}
    (reading : PositiveBody result inner (RecurScope.root environment grade ty)
      result body) : Prop :=
  ∀ input, reading.leastKernel.kernel input Set.univ = ENNReal.one

/-- Mass-one termination transports through a measurable environment
substitution once the positive body operators commute with it. -/
@[trust_claim] theorem PositiveBody.almost_sure_precomp
    {source target : Ctx} {grade : Grade} {ty : Ty}
    {sourceEnvironment : FirstOrderContext source}
    {targetEnvironment : FirstOrderContext target}
    {result : FirstOrder ty} {inner : RecurInner}
    {sourceBody : Code (.thunk grade ty :: source) grade ty}
    {targetBody : Code (.thunk grade ty :: target) grade ty}
    (sourceReading : PositiveBody result inner
      (RecurScope.root sourceEnvironment grade ty) result sourceBody)
    (targetReading : PositiveBody result inner
      (RecurScope.root targetEnvironment grade ty) result targetBody)
    (function : Env base target → Env base source)
    (measurable : MeasurableMap targetEnvironment.space sourceEnvironment.space function)
    (compatible : ∀ (first : Kernel.SFiniteKernel sourceEnvironment.space result.space)
      (second : Kernel.SFiniteKernel targetEnvironment.space result.space),
      second.kernel = first.kernel.precomp function measurable →
      (targetReading.kernelMap.operator second).kernel =
        (sourceReading.kernelMap.operator first).kernel.precomp function measurable)
    (ready : sourceReading.AlmostSure) : targetReading.AlmostSure := by
  intro input
  rw [leastKernel_precomp sourceReading targetReading function measurable compatible]
  exact ready (function input)

/-- Construct a graded Church meaning from the positive body and its mass
premise. At s-finite grade the premise is vacuous. -/
noncomputable def PositiveBody.meaning
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} {result : FirstOrder ty} {inner : RecurInner}
    {body : Code (.thunk grade ty :: context) grade ty}
    (reading : PositiveBody result inner (RecurScope.root environment grade ty)
      result body) (ready : grade = .prob → reading.AlmostSure) :
    Meaning environment result grade where
  kernel := reading.leastKernel.kernel
  sfinite := reading.leastKernel.sfinite
  probability := by
    intro probability input
    exact ⟨ready probability input⟩

/-- The guarded loop body is a positive derivation: one independent attempt,
a recursive call on rejection, and a deterministic return on acceptance. -/
noncomputable def PositiveBody.loopBody
    {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    (result : FirstOrder ty) (inner : RecurInner)
    (attempt : context ⊢ Prob (Option ty))
    (attemptMeaning : Meaning environment (.sum .unit result) .prob)
    (attemptReading : inner.read attempt environment (.sum .unit result) attemptMeaning)
    (retReading : ∀ {erased : Ctx} (localEnvironment : FirstOrderContext erased)
      (boundVar : Var erased ty),
      inner.read (.ret (.var boundVar)) localEnvironment result
        (Meaning.ret (.var boundVar) (ValueMeasurable.var localEnvironment boundVar))) :
    PositiveBody result inner (RecurScope.root environment .prob ty)
      result (Code.loopBody attempt) := by
  let root := RecurScope.root environment .prob ty
  let afterAttempt := root.cons (.sum .unit result)
  let accepted := afterAttempt.cons result
  have acceptedReading : PositiveBody result inner accepted result
      (.ret (.var .head)) := by
    change PositiveBody result inner accepted result
      ((Code.ret (Val.var (Var.head : Var accepted.erased ty))).rename accepted.insert)
    exact PositiveBody.independent (scope := accepted) (childResult := result)
      (.ret (.var .head))
      (Meaning.ret (.var .head) (ValueMeasurable.var accepted.firstOrder .head))
      (retReading accepted.firstOrder .head)
  have retryReading : PositiveBody result inner (afterAttempt.cons .unit) result
      (.force (.var (.tail (.tail .head)))) := .call
  have branchReading : PositiveBody result inner afterAttempt result
      (.sumCases (.var .head) (.force (.var (.tail (.tail .head))))
        (.ret (.var .head))) := by
    change PositiveBody result inner afterAttempt result
      (.sumCases
        ((Val.var (Var.head : Var afterAttempt.erased (.sum .unit ty))).rename
          afterAttempt.insert)
        (.force (.var (.tail (.tail .head)))) (.ret (.var .head)))
    exact .sumCases .unit result (.var .head)
      (ValueMeasurable.var afterAttempt.firstOrder .head)
      retryReading acceptedReading
  change PositiveBody result inner root result
    (.bind (attempt.rename root.insert)
      (.sumCases (.var .head) (.force (.var (.tail (.tail .head))))
        (.ret (.var .head))))
  exact .bind
    (PositiveBody.independent (scope := root) (childResult := .sum .unit result)
      attempt attemptMeaning attemptReading)
    branchReading

/-- The loop body contains the bound call, so dropping the thunk fails at
both positive composite nodes. -/
theorem option_apply_none {first second : Type}
    (functions : Option (first → second)) :
    (functions <*> (none : Option first)) = none := by
  cases functions <;> rfl

theorem option_none_apply {first second : Type} (value : Option first) :
    ((none : Option (first → second)) <*> value) = none := rfl

theorem PositiveBody.loopBody_canonical
    {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    (result : FirstOrder ty) (inner : RecurInner)
    (attempt : context ⊢ Prob (Option ty))
    (attemptMeaning : Meaning environment (.sum .unit result) .prob)
    (attemptReading : inner.read attempt environment (.sum .unit result) attemptMeaning)
    (retReading : ∀ {erased : Ctx} (localEnvironment : FirstOrderContext erased)
      (boundVar : Var erased ty),
      inner.read (.ret (.var boundVar)) localEnvironment result
        (Meaning.ret (.var boundVar) (ValueMeasurable.var localEnvironment boundVar))) :
    (PositiveBody.loopBody result inner attempt attemptMeaning attemptReading
      retReading).Canonical := by
  show _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨?_, trivial, ?_, trivial, trivial⟩ <;>
    simp [Finite.renameOption, RecurScope.root, RecurScope.cons, Finite.PartialRenaming.lift,
      option_apply_none, option_none_apply]

/-- The recursive call in a loop body makes dropping its thunk impossible. -/
theorem PositiveBody.loopBody_root_open {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context}
    (attempt : context ⊢ Prob (Option ty)) :
    Finite.renameOption (Code.loopBody attempt)
      (RecurScope.root environment .prob ty).drop = none := by
  simp [Code.loopBody, Finite.renameOption, RecurScope.root,
    Finite.PartialRenaming.lift, option_apply_none, option_none_apply]

/-- The exact loop plan has the same positive skeleton for either choice of
its attempt and return evidence. -/
theorem PositiveBody.loopBody_kernel_agree
    {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    (result : FirstOrder ty) (inner : RecurInner) (functional : inner.Functional)
    (attempt : context ⊢ Prob (Option ty))
    (first second : Meaning environment (.sum .unit result) .prob)
    (firstRead : inner.read attempt environment (.sum .unit result) first)
    (secondRead : inner.read attempt environment (.sum .unit result) second)
    (firstRet secondRet : ∀ {erased : Ctx} (localEnvironment : FirstOrderContext erased)
      (boundVar : Var erased ty),
      inner.read (.ret (.var boundVar)) localEnvironment result
        (Meaning.ret (.var boundVar) (ValueMeasurable.var localEnvironment boundVar))) :
    PositiveBody.KernelAgree result inner
      (loopBody result inner attempt first firstRead firstRet)
      (loopBody result inner attempt second secondRead secondRet) := by
  unfold PositiveBody.loopBody
  refine .bind ?_ ?_
  · apply PositiveBody.KernelAgree.independent
    exact functional attempt firstRead secondRead
  · apply PositiveBody.KernelAgree.sumCases
    · exact ValueMeasurable.var _ .head
    · exact .call
    · apply PositiveBody.KernelAgree.independent
      rfl

/-- The loop-shaped bind/cases syntax has one selected positive reading. Its
premise is the attempt reading and the independent return reading. -/
noncomputable def PositiveBody.loopPlan {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    (inner : RecurInner) (body : (context, Thunk (Prob ty)) ⊢ Prob ty)
    (attempt : context ⊢ Prob (Option ty))
    (shape : body = Code.loopBody attempt) :
    PositiveBodyPlan result inner (RecurScope.root environment .prob ty) result body where
  Premise := Σ' attemptMeaning : Meaning environment (.sum .unit result) .prob,
    inner.read attempt environment (.sum .unit result) attemptMeaning ∧
      (∀ {erased : Ctx} (localEnvironment : FirstOrderContext erased)
        (boundVar : Var erased ty),
        inner.read (.ret (.var boundVar)) localEnvironment result
          (Meaning.ret (.var boundVar)
            (ValueMeasurable.var localEnvironment boundVar)))
  reconstruct := fun ⟨attemptMeaning, attemptReading, retReading⟩ => by
    cases shape
    exact PositiveBody.loopBody result inner attempt attemptMeaning
      attemptReading retReading
  agree := by
    intro functional first second
    rcases first with ⟨firstMeaning, firstRead, firstRet⟩
    rcases second with ⟨secondMeaning, secondRead, secondRet⟩
    cases shape
    exact PositiveBody.loopBody_kernel_agree result inner functional attempt
      firstMeaning secondMeaning firstRead secondRead firstRet secondRet

/-- Extract a possible loop attempt from the outer bind and its source. A
different outer result type returns `none` by computation, including ordinary
probability bodies that call the recursive thunk in both bind children. -/
def PositiveBody.loopCandidate {context : Ctx} {ty : Ty}
    (body : (context, Thunk (Prob ty)) ⊢ Prob ty) :
    Option (context ⊢ Prob (Option ty)) := by
  generalize hgrade : Grade.prob = grade at body
  cases body
  case bind source continuation =>
    rename_i first left right
    cases left <;> cases right <;> simp at hgrade
    case prob.prob =>
      simp only [Grade.join_prob_prob] at *
      if hty : first = .sum .unit ty then
        cases hty
        exact Finite.renameOption source
          (fun {_} boundVar => match boundVar with
            | .head => none
            | .tail outer => some outer)
      else exact none
  all_goals exact none

theorem PositiveBody.loopCandidate_loopBody {context : Ctx} {ty : Ty}
    (attempt : context ⊢ Prob (Option ty)) :
    loopCandidate (Code.loopBody attempt) = some attempt := by
  let drop : Finite.PartialRenaming (.thunk (Grade.join .prob .prob) ty :: context) context :=
    fun {_} boundVar => match boundVar with
      | .head => none
      | .tail outer => some outer
  have erased : Finite.renameOption
      (attempt.weaken (.thunk (Grade.join .prob .prob) ty)) drop = some attempt := by
    rw [Phrase.weaken, Finite.renameOption_rename attempt (Renaming.weaken _) drop
      (fun {_} boundVar => some boundVar) (by intro value boundVar; rfl)]
    exact Finite.renameOption_identity attempt
  simpa [loopCandidate, Code.loopBody, drop] using erased

/-- Drop a loop body's thunk binder from code that does not mention it. -/
def _root_.RePPL.Ch.Code.dropThunk {context : Ctx} {ty : Ty} :
    Finite.PartialRenaming (Code.loopThunk ty :: context) context :=
  fun {_} boundVar => match boundVar with
    | .head => none
    | .tail outer => some outer

/-- The attempt beneath a loop body's thunk binder, with the weakening that
gives the source back. -/
def _root_.RePPL.Ch.Code.recoverAttempt {context : Ctx} {ty : Ty}
    (source : (context, Code.loopThunk ty) ⊢ Prob (Option ty)) :
    Option {attempt : context ⊢ Prob (Option ty) //
      attempt.weaken (Code.loopThunk ty) = source} :=
  match found : Finite.renameOption source Code.dropThunk with
  | some attempt => some ⟨attempt, Finite.rename_of_renameOption source Code.dropThunk
      (Renaming.weaken _) (by
        intro _ boundVar image dropped
        cases boundVar with
        | head => cases dropped
        | tail outer =>
            cases dropped
            rfl) found⟩
  | none => none

/-- Whether a value is exactly one variable. -/
def _root_.RePPL.Ch.Val.varIs? {context : Ctx} {ty : Ty} (value : context ⊢ ty)
    (target : Var context ty) : Option (PLift (value = .var target)) :=
  match value with
  | .var boundVar => if same : boundVar = target then some ⟨same ▸ rfl⟩ else none
  | _ => none

/-- The continuation a guarded loop binds after its attempt: a left unit
forces the bound thunk, and a right payload is returned. -/
abbrev _root_.RePPL.Ch.Code.loopTail {context : Ctx} {ty : Ty} :
    (context, Code.loopThunk ty, Option ty) ⊢ Prob ty :=
  .sumCases (.var .head) (.force (.var (.tail (.tail .head)))) (.ret (.var .head))

/-- Whether code forces exactly one variable. -/
def _root_.RePPL.Ch.Code.forceIs? {context : Ctx} {grade : Grade} {ty : Ty}
    (code : Code context grade ty) (target : Var context (.thunk grade ty)) :
    Option (PLift (code = .force (.var target))) :=
  match code with
  | .force value => (value.varIs? target).map fun ⟨same⟩ => ⟨same ▸ rfl⟩
  | _ => none

/-- Whether code returns exactly one variable. -/
def _root_.RePPL.Ch.Code.retIs? {context : Ctx} {ty : Ty}
    (code : context ⊢ Prob ty) (target : Var context ty) :
    Option (PLift (code = .ret (.var target))) :=
  match code with
  | .ret value => (value.varIs? target).map fun ⟨same⟩ => ⟨same ▸ rfl⟩
  | _ => none

/-- Whether code is exactly the guarded loop's continuation. -/
def _root_.RePPL.Ch.Code.loopTail? {context : Ctx} {ty : Ty}
    (code : (context, Code.loopThunk ty, Option ty) ⊢ Prob ty) :
    Option (PLift (code = Code.loopTail)) :=
  match code with
  | .sumCases (left := left) (right := right) scrutinee first second =>
      if sameLeft : left = .unit then if sameRight : right = ty then by
        subst sameLeft sameRight
        exact match scrutinee.varIs? .head, first.forceIs? (.tail (.tail .head)),
            second.retIs? .head with
          | some ⟨scrutineeSame⟩, some ⟨firstSame⟩, some ⟨secondSame⟩ =>
              some ⟨by rw [scrutineeSame, firstSame, secondSame]⟩
          | _, _, _ => none
      else none else none
  | _ => none

/-- The attempt of a phrase that is exactly a guarded loop body, at a judgment
stated separately so that `bind`'s joined grade can be matched. -/
def _root_.RePPL.Ch.Code.loopShapeAt {context : Ctx} {ty : Ty} :
    {judgment : Judgment} → (phrase : Phrase (Code.loopThunk ty :: context) judgment) →
    judgment = .code .prob ty →
    Option {attempt : context ⊢ Prob (Option ty) // HEq phrase (Code.loopBody attempt)}
  | _, .bind (first := first) (left := left) (right := right) source continuation, same =>
      if sameLeft : left = .prob then if sameRight : right = .prob then
      if sameFirst : first = .sum .unit ty then by
        subst sameLeft sameRight sameFirst
        cases (Judgment.code.inj same).2
        exact match Code.loopTail? continuation, Code.recoverAttempt source with
          | some ⟨tail⟩, some ⟨attempt, weakened⟩ =>
              some ⟨attempt, by rw [tail, ← weakened]; exact HEq.rfl⟩
          | _, _ => none
      else none else none else none
  | _, _, _ => none

/-- The attempt of code that is exactly a guarded loop body. Every test
compares grades, types or variables, so it reduces on concrete syntax. -/
def _root_.RePPL.Ch.Code.loopShape? {context : Ctx} {ty : Ty}
    (body : (context, Code.loopThunk ty) ⊢ Prob ty) :
    Option {attempt : context ⊢ Prob (Option ty) // body = Code.loopBody attempt} :=
  (Code.loopShapeAt body rfl).map fun found => ⟨found.1, eq_of_heq found.2⟩

/-- The thunk binder of a weakened attempt drops back to the attempt. -/
theorem _root_.RePPL.Ch.Code.recoverAttempt_weaken {context : Ctx} {ty : Ty}
    (attempt : context ⊢ Prob (Option ty)) :
    (Code.recoverAttempt (attempt.weaken (Code.loopThunk ty))).isSome = true := by
  unfold Code.recoverAttempt
  split
  · rfl
  · rename_i missing
    rw [Phrase.weaken, Finite.renameOption_rename attempt (Renaming.weaken _) Code.dropThunk
      (fun {_} boundVar => some boundVar) (by intro value boundVar; rfl),
      Finite.renameOption_identity attempt] at missing
    cases missing


/-- The guarded loop's own continuation passes its test. -/
theorem _root_.RePPL.Ch.Code.loopTail?_loopTail {context : Ctx} {ty : Ty} :
    (Code.loopTail? (Code.loopTail (context := context) (ty := ty))).isSome = true := by
  dsimp only [Code.loopTail]
  rw [Code.loopTail?, dite_eq_left rfl, dite_eq_left rfl]
  rfl

/-- Every guarded loop body passes the exact shape test. -/
@[trust_claim] theorem _root_.RePPL.Ch.Code.loopShape?_loopBody {context : Ctx} {ty : Ty}
    (attempt : context ⊢ Prob (Option ty)) :
    (Code.loopShape? (Code.loopBody attempt)).isSome = true := by
  have tail := Code.loopTail?_loopTail (context := context) (ty := ty)
  have recovered := Code.recoverAttempt_weaken attempt
  have unfolded := Code.loopShapeAt.eq_1 (context := context) (ty := ty) _ _ .prob .prob
    (attempt.weaken (Code.loopThunk ty)) Code.loopTail rfl
  rw [Code.loopShape?, Option.isSome_map,
    show Code.loopShapeAt (Code.loopBody attempt) rfl = _ from unfolded,
    dite_eq_left rfl, dite_eq_left rfl, dite_eq_left rfl]
  dsimp only
  revert tail recovered
  cases Code.loopTail? (Code.loopTail (context := context) (ty := ty)) <;>
    cases Code.recoverAttempt (attempt.weaken (Code.loopThunk ty)) <;>
    intro missingTail missingAttempt
  case some.some tailFound attemptFound =>
    obtain ⟨_⟩ := tailFound
    obtain ⟨_, _⟩ := attemptFound
    rfl
  all_goals first
    | (simp at missingTail; done)
    | (simp at missingAttempt; done)

/-- The root recognizer selects an exact loop body before generic bind/cases.
That specialization is necessary because the generic structural recursor
cannot compute on an arbitrary `attempt.weaken`: its successful thunk drop is
a proved `renameOption` law, not a definitional reduction. -/
noncomputable def PositiveBody.recognizeRoot {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (inner : RecurInner) :
    (grade : Grade) → (body : Code (.thunk grade ty :: context) grade ty) →
      PositiveBodyPlan result inner (RecurScope.root environment grade ty) result body
  | .prob, body => by
      classical
      let scope := RecurScope.root environment .prob ty
      exact match closedPlan result inner scope result body with
      | some plan => plan
      | none =>
          match candidate : loopCandidate body with
          | none => recognizeOpen result inner body scope result
          | some attempt =>
              if shape : body = Code.loopBody attempt then
                loopPlan result inner body attempt shape
              else recognizeOpen result inner body scope result
  | .sfin, body =>
      recognize result inner (RecurScope.root environment .sfin ty) result body

/-- The selected root plan is independent of its proof-bearing premise. This
compares the least kernels, rather than identifying the premises themselves. -/
@[trust_claim] theorem PositiveBody.recognizeRoot_leastKernel_congr
    {context : Ctx} {grade : Grade} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (inner : RecurInner) (functional : inner.Functional)
    (body : Code (.thunk grade ty :: context) grade ty)
    (first second : (PositiveBody.recognizeRoot environment result inner grade body).Premise) :
    ((PositiveBody.recognizeRoot environment result inner grade body).reconstruct
      first).leastKernel.kernel =
      ((PositiveBody.recognizeRoot environment result inner grade body).reconstruct
        second).leastKernel.kernel := by
  let plan := PositiveBody.recognizeRoot environment result inner grade body
  exact PositiveBody.leastKernel_congr (plan.reconstruct first)
    (plan.reconstruct second) (plan.agree functional first second)

/-- A generic body excludes the exact guarded-loop source shape. -/
def NotLoopBody {context : Ctx} {ty : Ty} :
    (grade : Grade) → Code (.thunk grade ty :: context) grade ty → Prop
  | .prob, body => ¬∃ attempt : context ⊢ Prob (Option ty),
      body = Code.loopBody attempt
  | .sfin, _ => True

theorem PositiveBody.not_loop_of_candidate_none
    {context : Ctx} {ty : Ty}
    (body : (context, Thunk (Prob ty)) ⊢ Prob ty)
    (missing : loopCandidate body = none) : NotLoopBody .prob body := by
  rintro ⟨attempt, shape⟩
  subst body
  rw [loopCandidate_loopBody] at missing
  cases missing

theorem PositiveBody.not_loop_of_candidate_ne
    {context : Ctx} {ty : Ty}
    (body : (context, Thunk (Prob ty)) ⊢ Prob ty)
    (attempt : context ⊢ Prob (Option ty))
    (candidate : loopCandidate body = some attempt)
    (different : body ≠ Code.loopBody attempt) : NotLoopBody .prob body := by
  rintro ⟨other, shape⟩
  subst body
  rw [loopCandidate_loopBody] at candidate
  cases Option.some.inj candidate
  exact different rfl

/-- A body the shape test rejects is not a guarded loop body. -/
@[trust_claim] theorem _root_.RePPL.Ch.Code.notLoop_of_loopShape?_none {context : Ctx} {ty : Ty}
    {body : (context, Code.loopThunk ty) ⊢ Prob ty}
    (missing : Code.loopShape? body = none) : NotLoopBody .prob body := by
  rintro ⟨attempt, rfl⟩
  have found := Code.loopShape?_loopBody attempt
  rw [missing] at found
  cases found

/-- Outside the exact guarded loop, the root recognizer is the generic one. -/
theorem PositiveBody.recognizeRoot_of_notLoop {context : Ctx} {grade : Grade} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty) (inner : RecurInner)
    (body : Code (.thunk grade ty :: context) grade ty) (notLoop : NotLoopBody grade body) :
    recognizeRoot environment result inner grade body =
      recognize result inner (RecurScope.root environment grade ty) result body := by
  cases grade with
  | sfin => rfl
  | prob =>
      unfold recognizeRoot recognize childPlan
      dsimp only
      split
      · rename_i plan found
        rw [found]
      · rename_i found
        rw [found]
        dsimp only
        split
        · rfl
        · rename_i attempt _
          rw [dite_eq_right (fun shape => notLoop ⟨attempt, shape⟩)]

/-! ### Every recognized reading is canonical

The recognizer tries to drop the recursive thunk before it inspects an open
constructor, so a composite reading is built only where that drop fails. That
failure is the side condition of `PositiveBody.Canonical`. -/

/-- Every reading a plan reconstructs is canonical. -/
def PositiveBodyPlan.Canonical
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} {result : FirstOrder ty} {inner : RecurInner}
    {current : Ctx} {scope : RecurScope environment grade ty current}
    {childGrade : Grade} {childTy : Ty} {childResult : FirstOrder childTy}
    {code : Code current childGrade childTy}
    (plan : PositiveBodyPlan result inner scope childResult code) : Prop :=
  ∀ premise, (plan.reconstruct premise).Canonical

@[trust_claim] theorem PositiveBodyPlan.unsupported_canonical
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} {result : FirstOrder ty} {inner : RecurInner}
    {current : Ctx} (scope : RecurScope environment grade ty current)
    {childGrade : Grade} {childTy : Ty} (childResult : FirstOrder childTy)
    (code : Code current childGrade childTy) :
    (PositiveBodyPlan.unsupported (result := result) (inner := inner) scope childResult
      code).Canonical :=
  fun impossible => nomatch impossible

@[trust_claim] theorem PositiveBody.independentPlan_canonical
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    {current : Ctx} (scope : RecurScope environment grade ty current)
    {childGrade : Grade} {childTy : Ty} (childResult : FirstOrder childTy)
    (code : Code current childGrade childTy)
    (dropped : Code scope.erased childGrade childTy)
    (found : Finite.renameOption code scope.drop = some dropped) :
    (independentPlan result inner scope childResult code dropped found).Canonical := by
  intro premise
  rcases premise with ⟨meaning, reading⟩
  cases scope.rename_drop code found
  exact trivial

@[trust_claim] theorem PositiveBody.callPlan_canonical
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    {current : Ctx} (scope : RecurScope environment grade ty current)
    {callGrade : Grade} {callTy : Ty} (childResult : FirstOrder callTy)
    (value : Val current (.thunk callGrade callTy)) :
    (callPlan result inner scope childResult value).Canonical := by
  intro premise
  obtain ⟨sameGrade, sameTy, sameValue, sameResult⟩ :=
    callPlan_premise result inner scope childResult value premise
  subst sameGrade
  subst sameTy
  cases sameValue
  cases sameResult
  revert premise
  rw [callPlan_again]
  intro _
  exact trivial

/-- A child's plan is canonical when its open plan is canonical wherever the
thunk cannot be dropped. -/
@[trust_claim] theorem PositiveBody.childPlan_canonical
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    {current : Ctx} (scope : RecurScope environment grade ty current)
    {childGrade : Grade} {childTy : Ty} (childResult : FirstOrder childTy)
    (code : Code current childGrade childTy)
    (openPlan : PositiveBodyPlan result inner scope childResult code)
    (openCanonical : Finite.renameOption code scope.drop = none → openPlan.Canonical) :
    (childPlan result inner scope childResult code openPlan).Canonical := by
  unfold childPlan
  cases found : Finite.renameOption code scope.drop with
  | some dropped =>
      rw [closedPlan_of_some result inner scope childResult code dropped found]
      exact independentPlan_canonical result inner scope childResult code dropped found
  | none =>
      rw [closedPlan_of_none result inner scope childResult code found]
      exact openCanonical found

@[trust_claim] theorem PositiveBody.bindPlan_canonical
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    {current : Ctx} (scope : RecurScope environment grade ty current)
    {first childTy : Ty} {left right : Grade} (firstType : FirstOrder first)
    (childResult : FirstOrder childTy) {source : Code current left first}
    {continuation : Code (first :: current) right childTy}
    (sourcePlan : PositiveBodyPlan result inner scope firstType source)
    (continuationPlan : PositiveBodyPlan result inner (scope.cons firstType) childResult
      continuation)
    (mentions : Finite.renameOption (Code.bind source continuation) scope.drop = none)
    (sourceCanonical : sourcePlan.Canonical)
    (continuationCanonical : continuationPlan.Canonical) :
    (bindPlan result inner scope firstType childResult sourcePlan
      continuationPlan).Canonical :=
  fun premises => ⟨mentions, sourceCanonical premises.1, continuationCanonical premises.2⟩

@[trust_claim] theorem PositiveBody.sumCasesPlan_canonical
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    {current : Ctx} (scope : RecurScope environment grade ty current)
    {left right childTy : Ty} {childGrade : Grade}
    (leftType : FirstOrder left) (rightType : FirstOrder right)
    (childResult : FirstOrder childTy) {scrutinee : current ⊢ left ⊕ right}
    {first : Code (left :: current) childGrade childTy}
    {second : Code (right :: current) childGrade childTy}
    (dropped : scope.erased ⊢ left ⊕ right)
    (found : Finite.renameOption scrutinee scope.drop = some dropped)
    (firstPlan : PositiveBodyPlan result inner (scope.cons leftType) childResult first)
    (secondPlan : PositiveBodyPlan result inner (scope.cons rightType) childResult second)
    (mentions : Finite.renameOption (Code.sumCases scrutinee first second) scope.drop = none)
    (firstCanonical : firstPlan.Canonical) (secondCanonical : secondPlan.Canonical) :
    (sumCasesPlan result inner scope leftType rightType childResult dropped found
      firstPlan secondPlan).Canonical := by
  intro premise
  rcases premise with ⟨⟨pure, measurable⟩, leftPremise, rightPremise⟩
  cases scope.rename_drop scrutinee found
  exact ⟨mentions, firstCanonical leftPremise, secondCanonical rightPremise⟩

/-- The canonicity motive of the open-body recognizer: where the thunk
cannot be dropped, every open plan is canonical. -/
def PositiveBody.RecognizeCanonical
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    (current : Ctx) : (judgment : Judgment) → Phrase current judgment → Prop
  | .code _ childTy, code =>
      ∀ (scope : RecurScope environment grade ty current) (childResult : FirstOrder childTy),
        Finite.renameOption code scope.drop = none →
          (recognizeOpen result inner code scope childResult).Canonical
  | .val _, _ => True
  | .args _, _ => True

@[trust_claim] theorem PositiveBody.recognizeOpen_canonical
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    {current : Ctx} {judgment : Judgment} (phrase : Phrase current judgment) :
    RecognizeCanonical (environment := environment) (grade := grade) result inner
      current judgment phrase := by
  induction phrase
  case force value _ =>
    intro scope childResult _
    exact callPlan_canonical result inner scope childResult value
  case bind source continuation sourceInduction continuationInduction =>
    intro scope childResult mentions premise
    obtain ⟨firstType, firstFound⟩ :=
      recognizeOpen_bind_premise result inner source continuation scope childResult premise
    revert premise
    rw [recognizeOpen_bind result inner source continuation scope childResult firstType
      firstFound]
    exact bindPlan_canonical result inner scope firstType.down childResult _ _ mentions
      (childPlan_canonical result inner scope firstType.down source _
        (sourceInduction scope firstType.down))
      (childPlan_canonical result inner (scope.cons firstType.down) childResult
        continuation _ (continuationInduction (scope.cons firstType.down) childResult))
  case sumCases scrutinee first second _ firstInduction secondInduction =>
    intro scope childResult mentions premise
    obtain ⟨leftType, rightType, dropped, leftFound, rightFound, found⟩ :=
      recognizeOpen_sumCases_premise result inner scrutinee first second scope childResult
        premise
    revert premise
    rw [recognizeOpen_sumCases result inner scrutinee first second scope childResult
      leftType rightType leftFound rightFound dropped found]
    exact sumCasesPlan_canonical result inner scope leftType.down rightType.down childResult
      dropped found _ _ mentions
      (childPlan_canonical result inner (scope.cons leftType.down) childResult first _
        (firstInduction (scope.cons leftType.down) childResult))
      (childPlan_canonical result inner (scope.cons rightType.down) childResult second _
        (secondInduction (scope.cons rightType.down) childResult))
  all_goals first
    | exact trivial
    | (intro _ _ _ impossible
       unfold recognizeOpen at impossible
       nomatch impossible)

/-- Every reading the recognizer reconstructs for a child is canonical. -/
@[trust_claim] theorem PositiveBody.recognize_canonical
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    {current : Ctx} (scope : RecurScope environment grade ty current)
    {childGrade : Grade} {childTy : Ty} (childResult : FirstOrder childTy)
    (code : Code current childGrade childTy) :
    (recognize result inner scope childResult code).Canonical :=
  childPlan_canonical result inner scope childResult code _
    (recognizeOpen_canonical (environment := environment) (grade := grade) result inner code
      scope childResult)

@[trust_claim] theorem PositiveBody.loopPlan_canonical {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    (inner : RecurInner) (body : (context, Thunk (Prob ty)) ⊢ Prob ty)
    (attempt : context ⊢ Prob (Option ty))
    (shape : body = Code.loopBody attempt) :
    (loopPlan (environment := environment) result inner body attempt shape).Canonical := by
  intro premise
  rcases premise with ⟨attemptMeaning, attemptReading, retReading⟩
  cases shape
  exact loopBody_canonical result inner attempt attemptMeaning attemptReading retReading

/-- Every reading the root recognizer reconstructs is canonical, the guarded
loop's included. -/
@[trust_claim] theorem PositiveBody.recognizeRoot_canonical {context : Ctx} {grade : Grade} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty) (inner : RecurInner)
    (body : Code (.thunk grade ty :: context) grade ty) :
    (recognizeRoot environment result inner grade body).Canonical := by
  cases grade with
  | sfin =>
      exact recognize_canonical result inner (RecurScope.root environment .sfin ty) result body
  | prob =>
      classical
      let root := RecurScope.root environment .prob ty
      cases found : Finite.renameOption body root.drop with
      | some dropped =>
          have selected : recognizeRoot environment result inner .prob body =
              independentPlan result inner root result body dropped found := by
            unfold recognizeRoot
            dsimp only
            rw [closedPlan_of_some result inner root result body dropped found]
          rw [selected]
          exact independentPlan_canonical result inner root result body dropped found
      | none =>
          have generic := recognizeOpen_canonical (environment := environment)
            (grade := .prob) result inner body root result found
          unfold recognizeRoot
          dsimp only
          rw [closedPlan_of_none result inner root result body found]
          dsimp only
          split
          · exact generic
          · rename_i attempt _
            split
            · rename_i shape
              exact loopPlan_canonical result inner body attempt shape
            · exact generic

/-- The syntax-selected positive reading outside the guarded loop fragment.
It carries its body premise and the grade-dependent termination proof; its
`meaning` is the least fixed point of that body. -/
@[trust_claim] structure RecognizedRecur {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (result : FirstOrder ty) (inner : RecurInner)
    (body : Code (.thunk grade ty :: context) grade ty) where
  available : Nonempty
    (PositiveBody.recognizeRoot environment result inner grade body).Premise
  almostSure : grade = .prob →
    ((PositiveBody.recognizeRoot environment result inner grade body).reconstruct
      (Classical.choice available)).AlmostSure
  notLoop : NotLoopBody grade body

/-- The separate generic reading has a constructive s-finite kernel and, at
probability grade, mass one from its explicit almost-sure premise. -/
@[trust_claim] noncomputable def RecognizedRecur.meaning
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} {result : FirstOrder ty} {inner : RecurInner}
    {body : Code (.thunk grade ty :: context) grade ty}
    (evidence : RecognizedRecur (environment := environment) result inner body) :
    Meaning environment result grade :=
  let plan := PositiveBody.recognizeRoot environment result inner grade body
  (plan.reconstruct (Classical.choice evidence.available)).meaning evidence.almostSure

/-- Two premises for the same selected recursive body determine one kernel. -/
@[trust_claim] theorem RecognizedRecur.meaning_congr
    {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} {result : FirstOrder ty} {inner : RecurInner}
    {body : Code (.thunk grade ty :: context) grade ty}
    (functional : inner.Functional)
    (first second : RecognizedRecur (environment := environment) result inner body) :
    first.meaning.kernel = second.meaning.kernel := by
  exact PositiveBody.recognizeRoot_leastKernel_congr environment result inner
    functional body (Classical.choice first.available) (Classical.choice second.available)

/-- The loop arm's premise is supplied by the attempt's inner reading and the
independent return reading. The chosen attempt is unique by `loopBody_injective`. -/
noncomputable def PositiveBody.recognizeRootLoopBodyPremise
    {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    (result : FirstOrder ty) (inner : RecurInner)
    (attempt : context ⊢ Prob (Option ty))
    (attemptMeaning : Meaning environment (.sum .unit result) .prob)
    (attemptReading : inner.read attempt environment (.sum .unit result) attemptMeaning)
    (retReading : ∀ {erased : Ctx} (localEnvironment : FirstOrderContext erased)
      (boundVar : Var erased ty),
      inner.read (.ret (.var boundVar)) localEnvironment result
        (Meaning.ret (.var boundVar) (ValueMeasurable.var localEnvironment boundVar))) :
    (recognizeRoot environment result inner .prob (Code.loopBody attempt)).Premise := by
  classical
  let root := RecurScope.root environment .prob ty
  dsimp only [recognizeRoot]
  rw [closedPlan_of_none result inner root result (Code.loopBody attempt)
    (loopBody_root_open attempt)]
  rw [loopCandidate_loopBody attempt]
  simp
  change (Σ' m : Meaning environment (.sum .unit result) .prob,
    inner.read attempt environment (.sum .unit result) m ∧
      (∀ {erased : Ctx} (localEnvironment : FirstOrderContext erased)
        (boundVar : Var erased ty),
        inner.read (.ret (.var boundVar)) localEnvironment result
          (Meaning.ret (.var boundVar) (ValueMeasurable.var localEnvironment boundVar))))
  exact ⟨attemptMeaning, attemptReading, retReading⟩

/-- For the exact loop syntax, the root recognizer selects its dedicated
positive bind/cases plan. -/
theorem PositiveBody.recognizeRoot_loopBody_eq_loopPlan
    {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    (result : FirstOrder ty) (inner : RecurInner)
    (attempt : context ⊢ Prob (Option ty)) :
    recognizeRoot environment result inner .prob (Code.loopBody attempt) =
      loopPlan (environment := environment) result inner (Code.loopBody attempt)
        attempt rfl := by
  classical
  let root := RecurScope.root environment .prob ty
  dsimp only [recognizeRoot]
  rw [closedPlan_of_none result inner root result (Code.loopBody attempt)
    (loopBody_root_open attempt)]
  rw [loopCandidate_loopBody attempt]
  simp

/-- Extract the semantic data stored in any selected loop premise. -/
noncomputable def PositiveBody.recognizeRootLoopBodyData
    {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    (result : FirstOrder ty) (inner : RecurInner)
    (attempt : context ⊢ Prob (Option ty))
    (premise : (recognizeRoot environment result inner .prob
      (Code.loopBody attempt)).Premise) :
    Σ' attemptMeaning : Meaning environment (.sum .unit result) .prob,
      inner.read attempt environment (.sum .unit result) attemptMeaning ∧
      (∀ {erased : Ctx} (localEnvironment : FirstOrderContext erased)
        (boundVar : Var erased ty),
        inner.read (.ret (.var boundVar)) localEnvironment result
          (Meaning.ret (.var boundVar)
            (ValueMeasurable.var localEnvironment boundVar))) := by
  classical
  rw [recognizeRoot_loopBody_eq_loopPlan result inner attempt] at premise
  exact premise

/-- An arbitrary s-finite continuation supplies the algebraic body kernel of
the guarded retry program, even though its finite approximants are not
probability meanings. -/
private noncomputable def loopBodyMeaning
    {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    (result : FirstOrder ty)
    (attempt : Meaning environment (.sum .unit result) .prob)
    (continuation : Kernel.SFiniteKernel environment.space result.space) :
    Meaning environment result .sfin :=
  let extended := FirstOrderContext.cons (.sum .unit result) environment
  let left := FirstOrderContext.cons .unit extended
  let right := FirstOrderContext.cons result extended
  let call : Meaning left result .sfin :=
    ⟨continuation.kernel.precomp
        (fun input : Env base (.unit :: .sum .unit ty :: context) => input.2.2)
        (MeasurableMap.comp (Space.second_measurable _ _)
          (Space.second_measurable _ _)),
      continuation.sfinite.precomp
        (fun input : Env base (.unit :: .sum .unit ty :: context) => input.2.2)
        (MeasurableMap.comp (Space.second_measurable _ _)
          (Space.second_measurable _ _)),
      fun impossible => nomatch impossible⟩
  let ret : Meaning right result .sfin :=
    (Meaning.ret (.var .head) (ValueMeasurable.var right .head)).lift
  attempt.bind (Meaning.sumCases .unit result (.var .head)
    (ValueMeasurable.var extended .head) call ret)

/-- The structural positive reading of the loop body computes the same
kernel as its direct first-order bind and case interpretation. -/
private theorem loopBody_kernel_eq_meaning
    {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    (result : FirstOrder ty) (inner : RecurInner)
    (attempt : context ⊢ Prob (Option ty))
    (attemptMeaning : Meaning environment (.sum .unit result) .prob)
    (attemptReading : inner.read attempt environment (.sum .unit result) attemptMeaning)
    (retReading : ∀ {erased : Ctx} (localEnvironment : FirstOrderContext erased)
      (boundVar : Var erased ty),
      inner.read (.ret (.var boundVar)) localEnvironment result
        (Meaning.ret (.var boundVar) (ValueMeasurable.var localEnvironment boundVar)))
    (continuation : Kernel.SFiniteKernel environment.space result.space) :
    ((PositiveBody.loopBody result inner attempt attemptMeaning attemptReading
      retReading).kernelMap.operator continuation).kernel =
      (loopBodyMeaning result attemptMeaning continuation).kernel := by
  rfl

/-- The body first draws the proposal, then returns on the right or reads the
continuation at the original captured input on the left. -/
private theorem loopBodyMeaning_bind_apply
    {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    (result : FirstOrder ty)
    (attempt : Meaning environment (.sum .unit result) .prob)
    (continuation : Kernel.SFiniteKernel environment.space result.space)
    (input : Env base context) :
    (loopBodyMeaning result attempt continuation).kernel input =
      (attempt.kernel input).bind
        (Kernel.copair
          (Kernel.const (Space.discrete Unit) (continuation.kernel input))
          (Kernel.deterministic (fun value => value)
            (MeasurableMap.identity result.space))) := by
  change (Meaning.bind _ _).kernel input = _
  rw [Meaning.bind_apply]
  apply congrArg (Measure.bind (attempt.kernel input))
  apply Kernel.ext
  intro outcome
  cases outcome with
  | inl value =>
      cases value
      rfl
  | inr value => rfl

/-- One body step separates its recursive rejection mass from its accepted
output, for any s-finite continuation kernel. -/
theorem PositiveBody.loopBody_apply
    {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    (result : FirstOrder ty) (inner : RecurInner)
    (attempt : context ⊢ Prob (Option ty))
    (attemptMeaning : Meaning environment (.sum .unit result) .prob)
    (attemptReading : inner.read attempt environment (.sum .unit result) attemptMeaning)
    (retReading : ∀ {erased : Ctx} (localEnvironment : FirstOrderContext erased)
      (boundVar : Var erased ty),
      inner.read (.ret (.var boundVar)) localEnvironment result
        (Meaning.ret (.var boundVar) (ValueMeasurable.var localEnvironment boundVar)))
    (continuation : Kernel.SFiniteKernel environment.space result.space)
    (input : Env base context) :
    ((PositiveBody.loopBody result inner attempt attemptMeaning attemptReading
      retReading).kernelMap.operator continuation).kernel input =
      Measure.add
        (Measure.smul (Meaning.attemptWeight result attemptMeaning input)
          (continuation.kernel input))
        (Meaning.attemptAccepted result attemptMeaning input) := by
  rw [loopBody_kernel_eq_meaning, loopBodyMeaning_bind_apply]
  let proposal : Measure (Space.sum (Space.discrete Unit) result.space) :=
    attemptMeaning.kernel input
  let continuationMeasure : Measure result.space := continuation.kernel input
  change proposal.bind (Kernel.copair (Kernel.const (Space.discrete Unit) continuationMeasure)
      (Kernel.deterministic (fun value => value) (MeasurableMap.identity result.space))) = _
  have decomposition := congrArg
    (fun measure : Measure (Space.sum (Space.discrete Unit) result.space) =>
      measure.bind (Kernel.copair (Kernel.const (Space.discrete Unit) continuationMeasure)
        (Kernel.deterministic (fun value => value) (MeasurableMap.identity result.space))))
    (Measure.coproduct_decomposition proposal)
  rw [← decomposition, Measure.add_bind, Measure.bind_map, Measure.bind_map,
    Kernel.copair_precomp_inl, Kernel.copair_precomp_inr,
    Measure.bind_const, Measure.bind_deterministic, Measure.map_id]
  simp only [Meaning.attemptWeight, Meaning.attemptAccepted, Kernel.comap_apply]
  rfl

/-- The kernel operator extracted from the source loop body is the linear
retry operator, independently of the continuation's s-finite witness. -/
theorem PositiveBody.loopBody_operator_eq_linear
    {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    (result : FirstOrder ty) (inner : RecurInner)
    (attempt : context ⊢ Prob (Option ty))
    (attemptMeaning : Meaning environment (.sum .unit result) .prob)
    (attemptReading : inner.read attempt environment (.sum .unit result) attemptMeaning)
    (retReading : ∀ {erased : Ctx} (localEnvironment : FirstOrderContext erased)
      (boundVar : Var erased ty),
      inner.read (.ret (.var boundVar)) localEnvironment result
        (Meaning.ret (.var boundVar) (ValueMeasurable.var localEnvironment boundVar)))
    (continuation : Kernel.SFiniteKernel environment.space result.space) :
    ((PositiveBody.loopBody result inner attempt attemptMeaning attemptReading
      retReading).kernelMap.operator continuation).kernel =
      Kernel.add (Meaning.attemptAccepted result attemptMeaning)
        ((Kernel.retry (Meaning.attemptWeight result attemptMeaning)
          (Meaning.attemptWeight_measurable result attemptMeaning)).comp
          continuation.kernel) := by
  apply Kernel.ext
  intro input
  rw [PositiveBody.loopBody_apply, Kernel.add_apply, Kernel.retry_comp_apply]
  exact Measure.add_comm _ _

/-- The source-derived least kernel of the guarded loop agrees with the
existing countable retry kernel. -/
@[trust_claim] theorem PositiveBody.loopBody_least_eq_loop
    {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    (result : FirstOrder ty) (inner : RecurInner)
    (attempt : context ⊢ Prob (Option ty))
    (attemptMeaning : Meaning environment (.sum .unit result) .prob)
    (attemptReading : inner.read attempt environment (.sum .unit result) attemptMeaning)
    (retReading : ∀ {erased : Ctx} (localEnvironment : FirstOrderContext erased)
      (boundVar : Var erased ty),
      inner.read (.ret (.var boundVar)) localEnvironment result
        (Meaning.ret (.var boundVar) (ValueMeasurable.var localEnvironment boundVar))) :
    (PositiveBody.loopBody result inner attempt attemptMeaning attemptReading
      retReading).leastKernel.kernel = Meaning.loopKernel result attemptMeaning := by
  let reading := PositiveBody.loopBody result inner attempt attemptMeaning attemptReading
    retReading
  let step := Kernel.retry (Meaning.attemptWeight result attemptMeaning)
    (Meaning.attemptWeight_measurable result attemptMeaning)
  let exit := Meaning.attemptAccepted result attemptMeaning
  have agrees : ∀ (kernel : Kernel environment.space result.space)
      (finite : Kernel.IsSFinite kernel),
      (reading.kernelMap.operator ⟨kernel, finite⟩).kernel =
        Kernel.add exit (step.comp kernel) := by
    intro kernel finite
    exact PositiveBody.loopBody_operator_eq_linear result inner attempt
      attemptMeaning attemptReading retReading ⟨kernel, finite⟩
  change (Kernel.sfiniteLeastFixedPoint reading.kernelMap.operator
      reading.kernelMap.toContinuous
      (fun count =>
        (reading.kernelMap.toOperator.fixedIncrements count).kernel)
      (fun count =>
        (reading.kernelMap.toOperator.fixedIncrements count).sfinite)
      (reading.kernelMap.toOperator.approximant_eq_prefixSum
        reading.kernelMap.operator reading.kernelMap.toContinuous)).kernel =
    Kernel.loop step exit
  rw [Kernel.sfiniteLeastFixedPoint_eq_leastFixedPoint
    reading.kernelMap.operator reading.kernelMap.toContinuous
    (fun kernel => Kernel.add exit (step.comp kernel))
    (Kernel.OmegaContinuous.linear step exit) agrees]
  exact Kernel.leastFixedPoint_linear_eq_loop step exit

/-- Every premise selected for a loop body yields the same least retry kernel. -/
theorem PositiveBody.recognizeRoot_loopBody_kernel {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context}
    (result : FirstOrder ty) (inner : RecurInner)
    (functional : inner.Functional)
    (attempt : context ⊢ Prob (Option ty))
    (attemptMeaning : Meaning environment (.sum .unit result) .prob)
    (attemptReading : inner.read attempt environment (.sum .unit result) attemptMeaning)
    (premise : (PositiveBody.recognizeRoot environment result inner .prob
      (Code.loopBody attempt)).Premise) :
    ((PositiveBody.recognizeRoot environment result inner .prob
      (Code.loopBody attempt)).reconstruct premise).leastKernel.kernel =
      Meaning.loopKernel result attemptMeaning := by
  classical
  revert premise
  rw [PositiveBody.recognizeRoot_loopBody_eq_loopPlan result inner attempt]
  intro premise
  rcases premise with ⟨selectedMeaning, selectedReading, retReading⟩
  change (PositiveBody.loopBody result inner attempt selectedMeaning selectedReading
    retReading).leastKernel.kernel = Meaning.loopKernel result attemptMeaning
  rw [PositiveBody.loopBody_least_eq_loop]
  exact Meaning.loopKernel_congr result selectedMeaning attemptMeaning
    (functional attempt selectedReading attemptReading)


/-- Two generic bind/cases readings of the loop body act alike on every
s-finite continuation when their independent attempt readings are functional.
Their witness presentations may differ, so the law compares operator kernels. -/
theorem PositiveBody.loopBody_operator_congr
    {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    (result : FirstOrder ty) (inner : RecurInner) (functional : inner.Functional)
    (attempt : context ⊢ Prob (Option ty))
    (first second : Meaning environment (.sum .unit result) .prob)
    (firstRead : inner.read attempt environment (.sum .unit result) first)
    (secondRead : inner.read attempt environment (.sum .unit result) second)
    (firstRet secondRet : ∀ {erased : Ctx} (localEnvironment : FirstOrderContext erased)
      (boundVar : Var erased ty),
      inner.read (.ret (.var boundVar)) localEnvironment result
        (Meaning.ret (.var boundVar) (ValueMeasurable.var localEnvironment boundVar)))
    (continuation : Kernel.SFiniteKernel environment.space result.space) :
    ((PositiveBody.loopBody result inner attempt first firstRead firstRet).kernelMap.operator
      continuation).kernel =
    ((PositiveBody.loopBody result inner attempt second secondRead secondRet).kernelMap.operator
      continuation).kernel := by
  rw [PositiveBody.loopBody_operator_eq_linear, PositiveBody.loopBody_operator_eq_linear]
  have same := functional attempt firstRead secondRead
  apply Kernel.ext
  intro input
  simp only [Kernel.add_apply, Kernel.retry_comp_apply]
  simp only [Meaning.attemptAccepted, Meaning.attemptWeight, Kernel.comap_apply, same]

/-- The selected loop reading has exactly the positive bind/cases constructor
shape, with the semantic evidence chosen by the recognizer's premise. -/
theorem PositiveBody.loopBody_recognize_shape
    {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    (result : FirstOrder ty) (inner : RecurInner)
    (attempt : context ⊢ Prob (Option ty))
    (premise : (recognizeRoot environment result inner .prob
      (Code.loopBody attempt)).Premise) :
    ∃ (selectedMeaning : Meaning environment (.sum .unit result) .prob)
      (selectedReading : inner.read attempt environment (.sum .unit result) selectedMeaning)
      (selectedRet : ∀ {erased : Ctx} (localEnvironment : FirstOrderContext erased)
        (boundVar : Var erased ty),
        inner.read (.ret (.var boundVar)) localEnvironment result
          (Meaning.ret (.var boundVar)
            (ValueMeasurable.var localEnvironment boundVar))),
      (recognizeRoot environment result inner .prob
        (Code.loopBody attempt)).reconstruct premise =
        loopBody result inner attempt selectedMeaning selectedReading selectedRet := by
  revert premise
  rw [recognizeRoot_loopBody_eq_loopPlan result inner attempt]
  intro premise
  rcases premise with ⟨selectedMeaning, selectedReading, selectedRet⟩
  exact ⟨selectedMeaning, selectedReading, selectedRet, rfl⟩

/-- The syntax-selected loop reading acts like every explicit generic
bind/cases reading on each s-finite continuation. -/
theorem PositiveBody.loopBody_recognize_operator_agrees
    {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    (result : FirstOrder ty) (inner : RecurInner) (functional : inner.Functional)
    (attempt : context ⊢ Prob (Option ty))
    (premise : (recognizeRoot environment result inner .prob
      (Code.loopBody attempt)).Premise)
    (genericMeaning : Meaning environment (.sum .unit result) .prob)
    (genericReading : inner.read attempt environment (.sum .unit result) genericMeaning)
    (genericRet : ∀ {erased : Ctx} (localEnvironment : FirstOrderContext erased)
      (boundVar : Var erased ty),
      inner.read (.ret (.var boundVar)) localEnvironment result
        (Meaning.ret (.var boundVar) (ValueMeasurable.var localEnvironment boundVar)))
    (continuation : Kernel.SFiniteKernel environment.space result.space) :
    (((recognizeRoot environment result inner .prob (Code.loopBody attempt)).reconstruct
      premise).kernelMap.operator continuation).kernel =
    ((loopBody result inner attempt genericMeaning genericReading genericRet).kernelMap.operator
      continuation).kernel := by
  classical
  revert premise
  rw [recognizeRoot_loopBody_eq_loopPlan result inner attempt]
  intro premise
  rcases premise with ⟨selectedMeaning, selectedReading, selectedRet⟩
  change ((loopBody result inner attempt selectedMeaning selectedReading
    selectedRet).kernelMap.operator continuation).kernel = _
  exact loopBody_operator_congr result inner functional attempt selectedMeaning
    genericMeaning selectedReading genericReading selectedRet genericRet continuation

/-- The same agreement holds for the supremum of all fuel unrollings. -/
theorem PositiveBody.loopBody_recognize_least_agrees
    {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    (result : FirstOrder ty) (inner : RecurInner) (functional : inner.Functional)
    (attempt : context ⊢ Prob (Option ty))
    (premise : (recognizeRoot environment result inner .prob
      (Code.loopBody attempt)).Premise)
    (genericMeaning : Meaning environment (.sum .unit result) .prob)
    (genericReading : inner.read attempt environment (.sum .unit result) genericMeaning)
    (genericRet : ∀ {erased : Ctx} (localEnvironment : FirstOrderContext erased)
      (boundVar : Var erased ty),
      inner.read (.ret (.var boundVar)) localEnvironment result
        (Meaning.ret (.var boundVar) (ValueMeasurable.var localEnvironment boundVar))) :
    ((recognizeRoot environment result inner .prob (Code.loopBody attempt)).reconstruct
      premise).leastKernel.kernel =
    (loopBody result inner attempt genericMeaning genericReading genericRet).leastKernel.kernel := by
  let data := recognizeRootLoopBodyData result inner attempt premise
  rw [recognizeRoot_loopBody_kernel result inner functional attempt data.1 data.2.1
    premise, loopBody_least_eq_loop]
  exact Meaning.loopKernel_congr result data.1 genericMeaning
    (functional attempt data.2.1 genericReading)

/-- The recognizer selects the explicit bind/cases `loopBody` constructor
shape, and that reading agrees with any generic reading on its operator and
least kernels. Agreement is stated at the kernel level because `Meaning`
contains a Type-valued s-finite witness that can differ between readings. -/
theorem PositiveBody.loopBody_recognize_agrees
    {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    (result : FirstOrder ty) (inner : RecurInner) (functional : inner.Functional)
    (attempt : context ⊢ Prob (Option ty))
    (premise : (recognizeRoot environment result inner .prob
      (Code.loopBody attempt)).Premise)
    (genericMeaning : Meaning environment (.sum .unit result) .prob)
    (genericReading : inner.read attempt environment (.sum .unit result) genericMeaning)
    (genericRet : ∀ {erased : Ctx} (localEnvironment : FirstOrderContext erased)
      (boundVar : Var erased ty),
      inner.read (.ret (.var boundVar)) localEnvironment result
        (Meaning.ret (.var boundVar) (ValueMeasurable.var localEnvironment boundVar))) :
    (∃ (selectedMeaning : Meaning environment (.sum .unit result) .prob)
      (selectedReading : inner.read attempt environment (.sum .unit result) selectedMeaning)
      (selectedRet : ∀ {erased : Ctx} (localEnvironment : FirstOrderContext erased)
        (boundVar : Var erased ty),
        inner.read (.ret (.var boundVar)) localEnvironment result
          (Meaning.ret (.var boundVar)
            (ValueMeasurable.var localEnvironment boundVar))),
      (recognizeRoot environment result inner .prob
        (Code.loopBody attempt)).reconstruct premise =
        loopBody result inner attempt selectedMeaning selectedReading selectedRet) ∧
    (∀ continuation : Kernel.SFiniteKernel environment.space result.space,
      (((recognizeRoot environment result inner .prob (Code.loopBody attempt)).reconstruct
        premise).kernelMap.operator continuation).kernel =
      ((loopBody result inner attempt genericMeaning genericReading genericRet).kernelMap.operator
        continuation).kernel) ∧
    ((recognizeRoot environment result inner .prob (Code.loopBody attempt)).reconstruct
      premise).leastKernel.kernel =
      (loopBody result inner attempt genericMeaning genericReading genericRet).leastKernel.kernel := by
  exact ⟨loopBody_recognize_shape result inner attempt premise,
    (fun continuation => loopBody_recognize_operator_agrees result inner functional attempt
      premise genericMeaning genericReading genericRet continuation),
    loopBody_recognize_least_agrees result inner functional attempt premise
      genericMeaning genericReading genericRet⟩

end RePPL.Ch.Semantics
