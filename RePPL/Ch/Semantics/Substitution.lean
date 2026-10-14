import RePPL.Ch.Semantics.Interpretation
import RePPL.Ch.HigherOrder.Support
import RePPL.Ch.TypeNotation
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.Semantics

open Problib.Measure Problib.Real

/-- Typed variable renaming pulls back the complete measurable environment. -/
@[trust_claim] theorem renaming_measurable {source target : Ctx}
    (sourceEnvironment : FirstOrderContext source) (targetEnvironment : FirstOrderContext target)
    (contextMap : Renaming source target) :
    MeasurableMap targetEnvironment.space sourceEnvironment.space (contextMap.eval base) := by
  induction source with
  | nil => exact MeasurableMap.constant _ _ ()
  | cons head tail induction =>
    exact Space.pair_measurable (ValueMeasurable.var targetEnvironment (contextMap .head))
      (induction sourceEnvironment.2 (fun boundVar => contextMap (.tail boundVar)))

/-- Renaming preserves the measurable interpretation of a pure value. -/
@[trust_claim] theorem ValueMeasurable.rename {source target : Ctx} {ty : Ty}
    {sourceEnvironment : FirstOrderContext source} {result : FirstOrder ty}
    {value : source ⊢ ty} {pure : Pure value}
    (measurable : ValueMeasurable sourceEnvironment result value pure)
    (targetEnvironment : FirstOrderContext target) (contextMap : Renaming source target) :
    ValueMeasurable targetEnvironment result (value.rename contextMap)
      ((value.admitted_rename contextMap).trans pure) := by
  rw [ValueMeasurable, Phrase.eval_rename]
  exact MeasurableMap.comp measurable
    (renaming_measurable sourceEnvironment targetEnvironment contextMap)

/-- Pure substituted values determine a measurable map into the exact source
context. -/
@[trust_claim] theorem substitution_measurable {source target : Ctx}
    (sourceEnvironment : FirstOrderContext source)
    (targetEnvironment : FirstOrderContext target)
    (substitution : RePPL.Ch.Substitution source target)
    (pure : ∀ {ty : Ty} (boundVar : Var source ty), Pure (substitution boundVar))
    (values : ∀ {ty : Ty} (boundVar : Var source ty),
      ValueMeasurable targetEnvironment (sourceEnvironment.lookup boundVar)
        (substitution boundVar) (pure boundVar)) :
    MeasurableMap targetEnvironment.space sourceEnvironment.space
      (substitution.eval base pure) := by
  induction source with
  | nil => exact MeasurableMap.constant _ _ ()
  | cons head tail induction =>
      exact Space.pair_measurable (values .head)
        (induction sourceEnvironment.2 (fun boundVar => substitution (.tail boundVar))
          (fun boundVar => pure (.tail boundVar)) (fun boundVar => values (.tail boundVar)))

/-- The purity of a substituted value, derived from the purity of its parts. -/
theorem subst_pure {source target : Ctx} {ty : Ty} {value : source ⊢ ty}
    (valuePure : Pure value) (substitution : RePPL.Ch.Substitution source target)
    (pure : ∀ {replacement : Ty} (boundVar : Var source replacement),
      Pure (substitution boundVar)) :
    Pure (value.subst substitution) :=
  HigherOrder.Supported.subst valuePure substitution
    (HigherOrder.SubstitutionSupported.of_pure pure)

/-- Hygienic substitution preserves continuous measurability through pure
evaluation. The substituted value is pure because its parts are. -/
@[trust_claim] theorem ValueMeasurable.subst {source target : Ctx} {ty : Ty}
    {sourceEnvironment : FirstOrderContext source}
    {targetEnvironment : FirstOrderContext target} {result : FirstOrder ty}
    {value : source ⊢ ty} {valuePure : Pure value}
    (measurable : ValueMeasurable sourceEnvironment result value valuePure)
    (substitution : RePPL.Ch.Substitution source target)
    (pure : ∀ {replacement : Ty} (boundVar : Var source replacement),
      Pure (substitution boundVar))
    (values : ∀ {replacement : Ty} (boundVar : Var source replacement),
      ValueMeasurable targetEnvironment (sourceEnvironment.lookup boundVar)
        (substitution boundVar) (pure boundVar)) :
    ValueMeasurable targetEnvironment result (value.subst substitution)
      (subst_pure valuePure substitution pure) := by
  have equal : (value.subst substitution).eval base (subst_pure valuePure substitution pure) =
      fun input => value.eval base valuePure (substitution.eval base pure input) := by
    funext input
    exact Phrase.eval_subst base value substitution _ input
      (RePPL.Ch.Substitution.agrees_eval base substitution pure input)
      valuePure (subst_pure valuePure substitution pure)
  rw [ValueMeasurable, equal]
  exact measurable.comp
    (substitution_measurable sourceEnvironment targetEnvironment substitution pure values)

/-! ### Substitution of code

A substitution whose images are pure and measurable pulls the target
environment back to the source one through `Substitution.eval`, so a meaning
reads a substituted program by precomposing that map. `Derivation.subst` shows
the semantic graph agrees: every accepted derivation of a program is carried to
a derivation of the substituted program with exactly the precomposed kernel.
Renaming is the special case whose images are variables.
-/

/-- A substitution whose every image is a pure value, measurable at the carrier
of the variable it replaces. -/
@[trust_claim] structure MeasurableSubstitution {source target : Ctx}
    (sourceEnvironment : FirstOrderContext source)
    (targetEnvironment : FirstOrderContext target)
    (substitution : RePPL.Ch.Substitution source target) : Prop where
  pure : ∀ {ty : Ty} (boundVar : Var source ty), Pure (substitution boundVar)
  measurable : ∀ {ty : Ty} (boundVar : Var source ty),
    ValueMeasurable targetEnvironment (sourceEnvironment.lookup boundVar)
      (substitution boundVar) (pure boundVar)

namespace MeasurableSubstitution

/-- A measurable substitution extends beneath a binder with a first-order
carrier. The new variable maps to itself, and every other image is weakened. -/
@[trust_claim] theorem lift {source target : Ctx} {bound : Ty}
    {sourceEnvironment : FirstOrderContext source}
    {targetEnvironment : FirstOrderContext target}
    {substitution : RePPL.Ch.Substitution source target}
    (measurable : MeasurableSubstitution sourceEnvironment targetEnvironment substitution)
    (carrier : FirstOrder bound) :
    MeasurableSubstitution (FirstOrderContext.cons carrier sourceEnvironment)
      (FirstOrderContext.cons carrier targetEnvironment)
      (RePPL.Ch.Substitution.lift (bound := bound) substitution) where
  pure := fun boundVar => by
    cases boundVar with
    | head => exact carrier.total
    | tail boundVar =>
        exact HigherOrder.Supported.rename (measurable.pure boundVar) (Renaming.weaken bound)
  measurable := fun boundVar => by
    cases boundVar with
    | head => exact ValueMeasurable.var (FirstOrderContext.cons carrier targetEnvironment) .head
    | tail boundVar =>
        exact ValueMeasurable.rename (measurable.measurable boundVar)
          (FirstOrderContext.cons carrier targetEnvironment) (Renaming.weaken bound)

/-- The environment map a measurable substitution induces is measurable. -/
@[trust_claim] theorem eval_measurable {source target : Ctx}
    {sourceEnvironment : FirstOrderContext source}
    {targetEnvironment : FirstOrderContext target}
    {substitution : RePPL.Ch.Substitution source target}
    (measurable : MeasurableSubstitution sourceEnvironment targetEnvironment substitution) :
    MeasurableMap targetEnvironment.space sourceEnvironment.space
      (substitution.eval base measurable.pure) :=
  substitution_measurable sourceEnvironment targetEnvironment substitution measurable.pure
    measurable.measurable

end MeasurableSubstitution

/-- A pure value evaluated after substitution is the value evaluated at the
substituted environment. -/
@[trust_claim] theorem eval_subst_pure {source target : Ctx} {ty : Ty} {value : source ⊢ ty}
    (valuePure : Pure value) (substitution : RePPL.Ch.Substitution source target)
    (pure : ∀ {replacement : Ty} (boundVar : Var source replacement),
      Pure (substitution boundVar))
    (substitutedPure : Pure (value.subst substitution)) (input : Env base target) :
    (value.subst substitution).eval base substitutedPure input =
      value.eval base valuePure (substitution.eval base pure input) :=
  Phrase.eval_subst base value substitution _ input
    (RePPL.Ch.Substitution.agrees_eval base substitution pure input) valuePure substitutedPure

/-- Read a meaning through the environment map a measurable substitution
induces. -/
@[trust_claim] noncomputable def Meaning.subst {source target : Ctx} {ty : Ty} {grade : Grade}
    {sourceEnvironment : FirstOrderContext source} {result : FirstOrder ty}
    (meaning : Meaning sourceEnvironment result grade)
    (targetEnvironment : FirstOrderContext target)
    (substitution : RePPL.Ch.Substitution source target)
    (measurable : MeasurableSubstitution sourceEnvironment targetEnvironment substitution) :
    Meaning targetEnvironment result grade where
  kernel := meaning.kernel.precomp (substitution.eval base measurable.pure)
    measurable.eval_measurable
  sfinite := meaning.sfinite.precomp (substitution.eval base measurable.pure)
    measurable.eval_measurable
  probability := fun normalized input =>
    meaning.probability normalized (substitution.eval base measurable.pure input)

/-- Removing a fresh binder commutes with substitution lifted beneath it. -/
theorem Finite.dropHead?_subst {source target : Ctx} {bound : Ty}
    {judgment : Judgment} (phrase : Phrase (bound :: source) judgment)
    (substitution : RePPL.Ch.Substitution source target) :
    Finite.dropHead? (phrase.subst substitution.lift) =
      (Finite.dropHead? phrase).map (fun dropped => dropped.subst substitution) := by
  unfold Finite.dropHead?
  apply Finite.renameOption_subst
  intro value boundVar
  cases boundVar with
  | head => rfl
  | tail outer =>
      exact Finite.dropHead?_weaken (substitution outer)

/-- A substitution of the outer environment agrees with erasing the
recursive thunk at one positive-body scope. -/
structure RecurScope.Subst {source target : Ctx}
    {sourceEnvironment : FirstOrderContext source}
    {targetEnvironment : FirstOrderContext target}
    {grade : Grade} {ty : Ty}
    (outerSubstitution : RePPL.Ch.Substitution source target)
    (outerMeasurable : MeasurableSubstitution sourceEnvironment targetEnvironment
      outerSubstitution)
    {sourceCurrent targetCurrent : Ctx}
    (sourceScope : RecurScope sourceEnvironment grade ty sourceCurrent)
    (targetScope : RecurScope targetEnvironment grade ty targetCurrent)
    (currentSubstitution : RePPL.Ch.Substitution sourceCurrent targetCurrent)
    (erasedSubstitution : RePPL.Ch.Substitution sourceScope.erased targetScope.erased) : Prop where
  dropAgree : ∀ {value : Ty} (boundVar : Var sourceCurrent value),
    Finite.renameOption (currentSubstitution boundVar) targetScope.drop =
      (sourceScope.drop boundVar).map (fun image => erasedSubstitution image)
  erasedMeasurable : MeasurableSubstitution sourceScope.firstOrder
    targetScope.firstOrder erasedSubstitution
  againAgree : currentSubstitution sourceScope.again = .var targetScope.again
  captureAgree : ∀ input : Env base targetScope.erased,
    sourceScope.capture
        (erasedSubstitution.eval base erasedMeasurable.pure input) =
      outerSubstitution.eval base outerMeasurable.pure (targetScope.capture input)

/-- The fresh recursive thunk is erased on both sides of a lifted outer
substitution. -/
theorem RecurScope.Subst.root {source target : Ctx}
    {sourceEnvironment : FirstOrderContext source}
    {targetEnvironment : FirstOrderContext target}
    {grade : Grade} {ty : Ty}
    (substitution : RePPL.Ch.Substitution source target)
    (measurable : MeasurableSubstitution sourceEnvironment targetEnvironment
      substitution) :
    RecurScope.Subst substitution measurable (RecurScope.root sourceEnvironment grade ty)
      (RecurScope.root targetEnvironment grade ty) substitution.lift substitution where
  dropAgree := by
    intro value boundVar
    cases boundVar with
    | head => rfl
    | tail outer =>
        exact RecurScope.drop_rename (RecurScope.root targetEnvironment grade ty)
          (substitution outer)
  erasedMeasurable := measurable
  againAgree := rfl
  captureAgree := by intro _; rfl

/-- Erasure agreement persists under one first-order binder. -/
theorem RecurScope.Subst.cons
    {source target : Ctx}
    {sourceEnvironment : FirstOrderContext source}
    {targetEnvironment : FirstOrderContext target}
    {grade : Grade} {ty : Ty}
    {outerSubstitution : RePPL.Ch.Substitution source target}
    {outerMeasurable : MeasurableSubstitution sourceEnvironment targetEnvironment
      outerSubstitution}
    {sourceCurrent targetCurrent : Ctx}
    {sourceScope : RecurScope sourceEnvironment grade ty sourceCurrent}
    {targetScope : RecurScope targetEnvironment grade ty targetCurrent}
    {currentSubstitution : RePPL.Ch.Substitution sourceCurrent targetCurrent}
    {erasedSubstitution : RePPL.Ch.Substitution sourceScope.erased targetScope.erased}
    (transport : RecurScope.Subst outerSubstitution outerMeasurable sourceScope targetScope
      currentSubstitution erasedSubstitution)
    {first : Ty} (firstType : FirstOrder first) :
    RecurScope.Subst outerSubstitution outerMeasurable
      (sourceScope.cons firstType) (targetScope.cons firstType)
      currentSubstitution.lift erasedSubstitution.lift where
  dropAgree := Finite.lift_substitution_agree sourceScope.drop targetScope.drop
    currentSubstitution erasedSubstitution transport.dropAgree
  erasedMeasurable := transport.erasedMeasurable.lift firstType
  againAgree := by
    simp only [RecurScope.cons, RePPL.Ch.Substitution.lift, Phrase.weaken,
      transport.againAgree, Phrase.rename]
    rfl
  captureAgree := by
    intro input
    rcases input with ⟨value, rest⟩
    change sourceScope.capture
        (RePPL.Ch.Substitution.eval base erasedSubstitution.lift
          (transport.erasedMeasurable.lift firstType).pure (value, rest)).2 =
      outerSubstitution.eval base outerMeasurable.pure
        (targetScope.capture rest)
    rw [RePPL.Ch.Substitution.eval_lift base erasedSubstitution
      transport.erasedMeasurable.pure
      (transport.erasedMeasurable.lift firstType).pure value rest]
    exact transport.captureAgree rest

/-- Dropping the thunk after substitution yields substitution of the erased
body, at the root or beneath any first-order binder. -/
theorem RecurScope.Subst.drop_subst
    {source target : Ctx}
    {sourceEnvironment : FirstOrderContext source}
    {targetEnvironment : FirstOrderContext target}
    {grade : Grade} {ty : Ty}
    {outerSubstitution : RePPL.Ch.Substitution source target}
    {outerMeasurable : MeasurableSubstitution sourceEnvironment targetEnvironment
      outerSubstitution}
    {sourceCurrent targetCurrent : Ctx}
    {sourceScope : RecurScope sourceEnvironment grade ty sourceCurrent}
    {targetScope : RecurScope targetEnvironment grade ty targetCurrent}
    {currentSubstitution : RePPL.Ch.Substitution sourceCurrent targetCurrent}
    {erasedSubstitution : RePPL.Ch.Substitution sourceScope.erased targetScope.erased}
    (transport : RecurScope.Subst outerSubstitution outerMeasurable sourceScope targetScope
      currentSubstitution erasedSubstitution)
    {judgment : Judgment} (phrase : Phrase sourceCurrent judgment) :
    Finite.renameOption (phrase.subst currentSubstitution) targetScope.drop =
      (Finite.renameOption phrase sourceScope.drop).map
        (fun dropped => dropped.subst erasedSubstitution) := by
  exact Finite.renameOption_subst phrase sourceScope.drop targetScope.drop
    currentSubstitution erasedSubstitution transport.dropAgree

/-- The erased-body substitution equation under one more first-order binder. -/
@[trust_claim] theorem RecurScope.cons_drop_subst
    {source target : Ctx}
    {sourceEnvironment : FirstOrderContext source}
    {targetEnvironment : FirstOrderContext target}
    {grade : Grade} {ty : Ty}
    {outerSubstitution : RePPL.Ch.Substitution source target}
    {outerMeasurable : MeasurableSubstitution sourceEnvironment targetEnvironment
      outerSubstitution}
    {sourceCurrent targetCurrent : Ctx}
    {sourceScope : RecurScope sourceEnvironment grade ty sourceCurrent}
    {targetScope : RecurScope targetEnvironment grade ty targetCurrent}
    {currentSubstitution : RePPL.Ch.Substitution sourceCurrent targetCurrent}
    {erasedSubstitution : RePPL.Ch.Substitution sourceScope.erased targetScope.erased}
    (transport : RecurScope.Subst outerSubstitution outerMeasurable sourceScope targetScope
      currentSubstitution erasedSubstitution)
    {first : Ty} (firstType : FirstOrder first)
    {judgment : Judgment} (phrase : Phrase (first :: sourceCurrent) judgment) :
    Finite.renameOption (phrase.subst currentSubstitution.lift)
        (targetScope.cons firstType).drop =
      (Finite.renameOption phrase (sourceScope.cons firstType).drop).map
        (fun dropped => dropped.subst erasedSubstitution.lift) :=
  (transport.cons firstType).drop_subst phrase

/-- An erased case scrutinee remains pure and measurable in the substituted
erased environment. -/
theorem RecurScope.Subst.scrutinee_measurable
    {source target : Ctx}
    {sourceEnvironment : FirstOrderContext source}
    {targetEnvironment : FirstOrderContext target}
    {grade : Grade} {ty : Ty}
    {outerSubstitution : RePPL.Ch.Substitution source target}
    {outerMeasurable : MeasurableSubstitution sourceEnvironment targetEnvironment
      outerSubstitution}
    {sourceCurrent targetCurrent : Ctx}
    {sourceScope : RecurScope sourceEnvironment grade ty sourceCurrent}
    {targetScope : RecurScope targetEnvironment grade ty targetCurrent}
    {currentSubstitution : RePPL.Ch.Substitution sourceCurrent targetCurrent}
    {erasedSubstitution : RePPL.Ch.Substitution sourceScope.erased targetScope.erased}
    (transport : RecurScope.Subst outerSubstitution outerMeasurable sourceScope targetScope
      currentSubstitution erasedSubstitution)
    {left right : Ty} (leftType : FirstOrder left) (rightType : FirstOrder right)
    (scrutinee : sourceScope.erased ⊢ left ⊕ right) {pure : Pure scrutinee}
    (measurable : ValueMeasurable sourceScope.firstOrder (.sum leftType rightType)
      scrutinee pure) :
    ValueMeasurable targetScope.firstOrder (.sum leftType rightType)
      (scrutinee.subst erasedSubstitution)
      (subst_pure pure erasedSubstitution transport.erasedMeasurable.pure) :=
  measurable.subst erasedSubstitution transport.erasedMeasurable.pure
    transport.erasedMeasurable.measurable

/-- Substituting beneath a loop's thunk binder substitutes the attempt. The
thunk binder is fresh, so the attempt's shift commutes with the lifted
substitution. -/
@[trust_claim] theorem _root_.RePPL.Ch.Code.loopBody_subst {context target : Ctx} {ty : Ty}
    (attempt : context ⊢ Prob (Option ty))
    (substitution : RePPL.Ch.Substitution context target) :
    (Code.loopBody attempt).subst substitution.lift =
      Code.loopBody (attempt.subst substitution) := by
  have shifted : (attempt.weaken (Code.loopThunk ty)).subst substitution.lift =
      (attempt.subst substitution).weaken (Code.loopThunk ty) := by
    rw [Phrase.weaken, Phrase.subst_rename, Phrase.weaken, Phrase.rename_subst]
    rfl
  simp only [Code.loopBody, Phrase.subst, shifted]
  rfl

/-- A lifted substitution cannot introduce its freshly bound head variable. -/
theorem Val.subst_lift_head_reflect {source target : Ctx} {bound : Ty}
    (value : (source, bound) ⊢ bound)
    (substitution : RePPL.Ch.Substitution source target)
    (eq : value.subst substitution.lift = .var .head) :
    value = .var .head := by
  cases value <;> simp [Phrase.subst, RePPL.Ch.Substitution.lift] at eq ⊢
  case var a =>
    cases a with
    | head => rfl
    | tail outer =>
        have dropped := congrArg Finite.dropHead? eq
        change Finite.dropHead? ((substitution outer).weaken bound) = none at dropped
        rw [Finite.dropHead?_weaken] at dropped
        cases dropped

/-- A lifted substitution can produce a tail variable only from a tail
variable, exposing the substitution equation below the fresh binder. -/
theorem Val.subst_lift_tail_reflect {source target : Ctx} {bound ty : Ty}
    (value : (source, bound) ⊢ ty)
    (substitution : RePPL.Ch.Substitution source target)
    (targetVar : Var target ty)
    (eq : value.subst substitution.lift = .var (.tail targetVar)) :
    ∃ sourceVar : Var source ty,
      value = .var (.tail sourceVar) ∧ substitution sourceVar = .var targetVar := by
  cases value <;> simp [Phrase.subst, RePPL.Ch.Substitution.lift] at eq ⊢
  case var a =>
    cases a with
    | head => cases eq
    | tail outer =>
        refine ⟨outer, rfl, ?_⟩
        have dropped := congrArg Finite.dropHead? eq
        change Finite.dropHead? ((substitution outer).weaken bound) =
          some (Val.var targetVar) at dropped
        rw [Finite.dropHead?_weaken] at dropped
        exact Option.some.inj dropped

/-- Substitution preserves the disjointness of a generic body from the
exact guarded-loop source shape. The lifted substitution cannot manufacture
the recursive thunk reference in the loop frame. -/
private structure SumCasesShape {context : Ctx} {grade : Grade} {ty : Ty}
    (code : Code context grade ty) where
  left : Ty
  right : Ty
  scrutinee : context ⊢ left ⊕ right
  first : Code (left :: context) grade ty
  second : Code (right :: context) grade ty
  shape : code = .sumCases scrutinee first second
private def sumCasesView {context : Ctx} {grade : Grade} {ty : Ty}
    (code : Code context grade ty) : Option (SumCasesShape code) :=
  match code with
  | .sumCases scrut first second => some ⟨_, _, scrut, first, second, rfl⟩
  | _ => none
private theorem sumCasesView_subst_isSome {source target : Ctx} {grade : Grade} {ty : Ty}
    (code : Code source grade ty) (substitution : RePPL.Ch.Substitution source target) :
    (sumCasesView (code.subst substitution)).isSome = (sumCasesView code).isSome := by
  cases code <;> rfl
private structure ForceShape {context : Ctx} {grade : Grade} {ty : Ty}
    (code : Code context grade ty) where
  value : Val context (.thunk grade ty)
  shape : code = .force value
private def forceView {context : Ctx} {grade : Grade} {ty : Ty}
    (code : Code context grade ty) : Option (ForceShape code) :=
  match code with
  | .force value => some ⟨value, rfl⟩
  | _ => none
private theorem forceView_subst_isSome {source target : Ctx} {grade : Grade} {ty : Ty}
    (code : Code source grade ty) (substitution : RePPL.Ch.Substitution source target) :
    (forceView (code.subst substitution)).isSome = (forceView code).isSome := by
  cases code <;> rfl
private structure RetShape {context : Ctx} {grade : Grade} {ty : Ty}
    (code : Code context grade ty) where
  value : context ⊢ ty
  shape : HEq code (Code.ret value)
private def retView {context : Ctx} {grade : Grade} {ty : Ty}
    (code : Code context grade ty) : Option (RetShape code) :=
  match code with
  | .ret value => some ⟨value, HEq.rfl⟩
  | _ => none
private theorem retView_subst_isSome {source target : Ctx} {grade : Grade} {ty : Ty}
    (code : Code source grade ty) (substitution : RePPL.Ch.Substitution source target) :
    (retView (code.subst substitution)).isSome = (retView code).isSome := by
  cases code <;> rfl
private theorem loopFrame_subst_reflect {source target : Ctx} {ty : Ty}
    (continuation : (source, Thunk (Prob ty), Option ty) ⊢ Prob ty)
    (substitution : RePPL.Ch.Substitution source target)
    (eq : continuation.subst (RePPL.Ch.Substitution.lift (bound := .sum .unit ty)
      (RePPL.Ch.Substitution.lift (bound := .thunk .prob ty) substitution)) =
      Code.sumCases (.var .head) (.force (.var (.tail (.tail .head)))) (.ret (.var .head))) :
    continuation = Code.sumCases (.var .head) (.force (.var (.tail (.tail .head))))
      (.ret (.var .head)) := by
  have targetSome : (sumCasesView (continuation.subst
      (RePPL.Ch.Substitution.lift (bound := .sum .unit ty)
        (RePPL.Ch.Substitution.lift (bound := .thunk .prob ty) substitution)))).isSome := by
    rw [eq]
    rfl
  have sourceSome : (sumCasesView continuation).isSome := by
    rw [← sumCasesView_subst_isSome continuation]
    exact targetSome
  cases view : sumCasesView continuation with
  | none => simp [view] at sourceSome
  | some selected =>
      rcases selected with ⟨left, right, scrutinee, first, second, shape⟩
      cases shape
      simp only [Phrase.subst] at eq
      injection eq with contextEq firstEq secondEq resultEq gradeEq scrutHEq firstHEq secondHEq
      cases firstEq
      cases secondEq
      have scrutEq := eq_of_heq scrutHEq
      have firstCodeEq := eq_of_heq firstHEq
      have secondCodeEq := eq_of_heq secondHEq
      have scrutShape := Val.subst_lift_head_reflect scrutinee
        (RePPL.Ch.Substitution.lift (bound := .thunk .prob ty) substitution) scrutEq
      have firstSome : (forceView first).isSome := by
        rw [← forceView_subst_isSome first]
        rw [firstCodeEq]
        rfl
      cases forceViewEq : forceView first with
      | none => simp [forceViewEq] at firstSome
      | some selectedFirst =>
          rcases selectedFirst with ⟨forceValue, forceShape⟩
          cases forceShape
          simp only [Phrase.subst] at firstCodeEq
          injection firstCodeEq with firstContextEq firstGradeEq firstResultEq forceValueEq
          let sigma1 : RePPL.Ch.Substitution (.thunk .prob ty :: source)
              (.thunk .prob ty :: target) := RePPL.Ch.Substitution.lift substitution
          let sigma2 : RePPL.Ch.Substitution (.sum .unit ty :: .thunk .prob ty :: source)
              (.sum .unit ty :: .thunk .prob ty :: target) :=
            RePPL.Ch.Substitution.lift sigma1
          obtain ⟨outerVar, forceShape, outerEq⟩ :=
            Val.subst_lift_tail_reflect forceValue sigma2 (.tail .head) forceValueEq
          change (Val.var outerVar).subst sigma2 = .var (.tail .head) at outerEq
          obtain ⟨innerVar, outerShape, innerEq⟩ :=
            Val.subst_lift_tail_reflect (Val.var outerVar) sigma1 (.head) outerEq
          have innerShape := Val.subst_lift_head_reflect (Val.var innerVar)
            substitution innerEq
          have forceShape' : forceValue = Val.var (.tail (.tail .head)) := by
            rw [forceShape]
            cases outerShape
            cases innerShape
            rfl
          have secondSome : (retView second).isSome := by
            rw [← retView_subst_isSome second]
            rw [secondCodeEq]
            rfl
          cases retViewEq : retView second with
          | none => simp [retViewEq] at secondSome
          | some selectedSecond =>
              rcases selectedSecond with ⟨retValue, retShape⟩
              have secondShape : second = Code.ret retValue := eq_of_heq retShape
              cases secondShape
              simp only [Phrase.subst] at secondCodeEq
              injection secondCodeEq with retContextEq retResultEq retValueEq
              have retValueShape := Val.subst_lift_head_reflect retValue sigma2 retValueEq
              rw [scrutShape, forceShape', retValueShape]
@[trust_claim] theorem NotLoopBody.subst
    {source target : Ctx} {grade : Grade} {ty : Ty}
    (body : Code (.thunk grade ty :: source) grade ty)
    (notLoop : NotLoopBody grade body)
    (substitution : RePPL.Ch.Substitution source target) :
    NotLoopBody grade (body.subst substitution.lift) := by
  cases grade with
  | sfin => trivial
  | prob =>
      revert notLoop
      generalize hgrade : Grade.prob = g at body
      cases body <;> try cases hgrade <;> simp [NotLoopBody, Phrase.subst, Code.loopBody] at *
      case prim primitive _ =>
        cases primitive <;> cases hgrade <;> simp [NotLoopBody, Phrase.subst, Code.loopBody]
      case bind sourceCode continuation =>
        rename_i first left right
        cases left <;> cases right <;> simp [Grade.join, NotLoopBody, Phrase.subst, Code.loopBody] at *
        intro notLoop attempt shape
        injection shape with contextEq firstEq secondEq resultEq gradeEq sourceHEq continuationHEq
        cases firstEq
        cases secondEq
        have sourceEq := eq_of_heq sourceHEq
        have continuationEq := eq_of_heq continuationHEq
        have frameShape := loopFrame_subst_reflect continuation substitution continuationEq
        have targetDrop : Finite.dropHead? (sourceCode.subst substitution.lift) =
            some attempt := by
          exact (congrArg Finite.dropHead? sourceEq).trans
            (Finite.dropHead?_weaken attempt)
        rw [Finite.dropHead?_subst] at targetDrop
        cases found : Finite.dropHead? sourceCode with
        | none => rw [found] at targetDrop; cases targetDrop
        | some sourceAttempt =>
            have sourceShape := Finite.dropHead?_reflect_weaken found
            exact notLoop sourceAttempt (by rw [← sourceShape, frameShape]; rfl)

/-- A reading of a loop's attempt transports through measurable substitution. -/
@[trust_claim] def Derivation.InnerSubstitutable (inner : Derivation.Inner) : Prop :=
  ∀ {context : Ctx} {ty : Ty} {grade : Grade} (code : Code context grade ty)
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {meaning : Meaning environment result grade},
    inner.read code environment result meaning →
    ∀ {target : Ctx} (targetEnvironment : FirstOrderContext target)
      (substitution : RePPL.Ch.Substitution context target)
      (measurable : MeasurableSubstitution environment targetEnvironment substitution),
      inner.read (code.subst substitution) targetEnvironment result
        (meaning.subst targetEnvironment substitution measurable)

/-- A child read without the recursive thunk transports in the erased
environment of any nested recursive-body scope. -/
theorem RecurScope.Subst.independent_read
    {source target : Ctx}
    {sourceEnvironment : FirstOrderContext source}
    {targetEnvironment : FirstOrderContext target}
    {grade : Grade} {ty : Ty}
    {outerSubstitution : RePPL.Ch.Substitution source target}
    {outerMeasurable : MeasurableSubstitution sourceEnvironment targetEnvironment
      outerSubstitution}
    {sourceCurrent targetCurrent : Ctx}
    {sourceScope : RecurScope sourceEnvironment grade ty sourceCurrent}
    {targetScope : RecurScope targetEnvironment grade ty targetCurrent}
    {currentSubstitution : RePPL.Ch.Substitution sourceCurrent targetCurrent}
    {erasedSubstitution : RePPL.Ch.Substitution sourceScope.erased targetScope.erased}
    (transport : RecurScope.Subst outerSubstitution outerMeasurable sourceScope targetScope
      currentSubstitution erasedSubstitution)
    {childGrade : Grade} {childTy : Ty} {childResult : FirstOrder childTy}
    (inner : Derivation.Inner) (innerSubstitutable : Derivation.InnerSubstitutable inner)
    (code : Code sourceScope.erased childGrade childTy)
    (meaning : Meaning sourceScope.firstOrder childResult childGrade)
    (reading : inner.read code sourceScope.firstOrder childResult meaning) :
    inner.read (code.subst erasedSubstitution) targetScope.firstOrder childResult
      (meaning.subst targetScope.firstOrder erasedSubstitution
        transport.erasedMeasurable) :=
  innerSubstitutable code reading targetScope.firstOrder erasedSubstitution
    transport.erasedMeasurable

/-- A target reading is the source reading seen through a scope transport:
for continuations related by the outer substitution, the target operator is the
source operator precomposed with the erased substitution. -/
def RecurScope.Subst.OperatorPrecomp
    {source target : Ctx}
    {sourceEnvironment : FirstOrderContext source}
    {targetEnvironment : FirstOrderContext target}
    {grade : Grade} {ty : Ty} {result : FirstOrder ty} {inner : RecurInner}
    {outerSubstitution : RePPL.Ch.Substitution source target}
    {outerMeasurable : MeasurableSubstitution sourceEnvironment targetEnvironment
      outerSubstitution}
    {sourceCurrent targetCurrent : Ctx}
    {sourceScope : RecurScope sourceEnvironment grade ty sourceCurrent}
    {targetScope : RecurScope targetEnvironment grade ty targetCurrent}
    {currentSubstitution : RePPL.Ch.Substitution sourceCurrent targetCurrent}
    {erasedSubstitution : RePPL.Ch.Substitution sourceScope.erased targetScope.erased}
    (transport : RecurScope.Subst outerSubstitution outerMeasurable sourceScope targetScope
      currentSubstitution erasedSubstitution)
    {childGrade : Grade} {childTy : Ty} {childResult : FirstOrder childTy}
    {sourceCode : Code sourceCurrent childGrade childTy}
    {targetCode : Code targetCurrent childGrade childTy}
    (sourceReading : PositiveBody result inner sourceScope childResult sourceCode)
    (targetReading : PositiveBody result inner targetScope childResult targetCode) : Prop :=
  ∀ (first : Kernel.SFiniteKernel sourceEnvironment.space result.space)
    (second : Kernel.SFiniteKernel targetEnvironment.space result.space),
    second.kernel = first.kernel.precomp
        (outerSubstitution.eval base outerMeasurable.pure) outerMeasurable.eval_measurable →
      (targetReading.kernelMap.operator second).kernel =
        (sourceReading.kernelMap.operator first).kernel.precomp
          (erasedSubstitution.eval base transport.erasedMeasurable.pure)
          transport.erasedMeasurable.eval_measurable

/-- A recursive call reads the continuation at the captured input, and the
captured inputs agree across the transport. -/
theorem RecurScope.Subst.OperatorPrecomp.call
    {source target : Ctx}
    {sourceEnvironment : FirstOrderContext source}
    {targetEnvironment : FirstOrderContext target}
    {grade : Grade} {ty : Ty} {result : FirstOrder ty} {inner : RecurInner}
    {outerSubstitution : RePPL.Ch.Substitution source target}
    {outerMeasurable : MeasurableSubstitution sourceEnvironment targetEnvironment
      outerSubstitution}
    {sourceCurrent targetCurrent : Ctx}
    {sourceScope : RecurScope sourceEnvironment grade ty sourceCurrent}
    {targetScope : RecurScope targetEnvironment grade ty targetCurrent}
    {currentSubstitution : RePPL.Ch.Substitution sourceCurrent targetCurrent}
    {erasedSubstitution : RePPL.Ch.Substitution sourceScope.erased targetScope.erased}
    (transport : RecurScope.Subst outerSubstitution outerMeasurable sourceScope targetScope
      currentSubstitution erasedSubstitution) :
    transport.OperatorPrecomp (PositiveBody.call (result := result) (inner := inner))
      PositiveBody.call := by
  intro first second equal
  apply Kernel.ext
  intro input
  change second.kernel (targetScope.capture input) =
    first.kernel (sourceScope.capture
      (erasedSubstitution.eval base transport.erasedMeasurable.pure input))
  rw [equal]
  exact congrArg first.kernel (transport.captureAgree input).symm

/-- Bind preserves the transported operator relation of its two children. -/
theorem RecurScope.Subst.OperatorPrecomp.bind
    {source target : Ctx}
    {sourceEnvironment : FirstOrderContext source}
    {targetEnvironment : FirstOrderContext target}
    {grade : Grade} {ty : Ty} {result : FirstOrder ty} {inner : RecurInner}
    {outerSubstitution : RePPL.Ch.Substitution source target}
    {outerMeasurable : MeasurableSubstitution sourceEnvironment targetEnvironment
      outerSubstitution}
    {sourceCurrent targetCurrent : Ctx}
    {sourceScope : RecurScope sourceEnvironment grade ty sourceCurrent}
    {targetScope : RecurScope targetEnvironment grade ty targetCurrent}
    {currentSubstitution : RePPL.Ch.Substitution sourceCurrent targetCurrent}
    {erasedSubstitution : RePPL.Ch.Substitution sourceScope.erased targetScope.erased}
    {transport : RecurScope.Subst outerSubstitution outerMeasurable sourceScope targetScope
      currentSubstitution erasedSubstitution}
    {first childTy : Ty} {left right : Grade} {firstType : FirstOrder first}
    {childResult : FirstOrder childTy}
    {sourceSource : Code sourceCurrent left first}
    {targetSource : Code targetCurrent left first}
    {sourceContinuation : Code (first :: sourceCurrent) right childTy}
    {targetContinuation : Code (first :: targetCurrent) right childTy}
    {sourceFirst : PositiveBody result inner sourceScope firstType sourceSource}
    {targetFirst : PositiveBody result inner targetScope firstType targetSource}
    {sourceSecond : PositiveBody result inner (sourceScope.cons firstType) childResult
      sourceContinuation}
    {targetSecond : PositiveBody result inner (targetScope.cons firstType) childResult
      targetContinuation}
    (firstPrecomp : transport.OperatorPrecomp sourceFirst targetFirst)
    (secondPrecomp : (transport.cons firstType).OperatorPrecomp sourceSecond targetSecond) :
    transport.OperatorPrecomp (.bind sourceFirst sourceSecond)
      (.bind targetFirst targetSecond) := by
  intro continuation targetContinuationKernel related
  let asMeaning : {current : Ctx} → {environment : FirstOrderContext current} →
      {value : Ty} → {valueType : FirstOrder value} →
      Kernel.SFiniteKernel environment.space valueType.space →
      Meaning environment valueType .sfin :=
    fun kernel => ⟨kernel.kernel, kernel.sfinite, fun impossible => nomatch impossible⟩
  have firstEqual := firstPrecomp continuation targetContinuationKernel related
  have secondEqual := secondPrecomp continuation targetContinuationKernel related
  change (Meaning.bind
      (asMeaning (targetFirst.kernelMap.operator targetContinuationKernel))
      (asMeaning (targetSecond.kernelMap.operator targetContinuationKernel))).kernel =
    (Meaning.bind
      (asMeaning (sourceFirst.kernelMap.operator continuation))
      (asMeaning (sourceSecond.kernelMap.operator continuation))).kernel.precomp _ _
  apply Kernel.ext
  intro input
  rw [Meaning.bind_apply]
  change _ = (Meaning.bind _ _).kernel
    (erasedSubstitution.eval base transport.erasedMeasurable.pure input)
  rw [Meaning.bind_apply]
  change ((targetFirst.kernelMap.operator targetContinuationKernel).kernel input).bind _ = _
  rw [firstEqual]
  apply congrArg (Measure.bind ((sourceFirst.kernelMap.operator continuation).kernel
    (erasedSubstitution.eval base transport.erasedMeasurable.pure input)))
  apply Kernel.ext
  intro value
  change (targetSecond.kernelMap.operator targetContinuationKernel).kernel (value, input) =
    (sourceSecond.kernelMap.operator continuation).kernel
      (value, erasedSubstitution.eval base transport.erasedMeasurable.pure input)
  rw [secondEqual]
  change (sourceSecond.kernelMap.operator continuation).kernel
      (RePPL.Ch.Substitution.eval base erasedSubstitution.lift
        (transport.erasedMeasurable.lift firstType).pure (value, input)) = _
  exact congrArg (sourceSecond.kernelMap.operator continuation).kernel
    (RePPL.Ch.Substitution.eval_lift base erasedSubstitution
      transport.erasedMeasurable.pure _ value input)

/-- The relation reads only the kernel expressions of the two readings. -/
theorem RecurScope.Subst.OperatorPrecomp.congr
    {source target : Ctx}
    {sourceEnvironment : FirstOrderContext source}
    {targetEnvironment : FirstOrderContext target}
    {grade : Grade} {ty : Ty} {result : FirstOrder ty} {inner : RecurInner}
    {outerSubstitution : RePPL.Ch.Substitution source target}
    {outerMeasurable : MeasurableSubstitution sourceEnvironment targetEnvironment
      outerSubstitution}
    {sourceCurrent targetCurrent : Ctx}
    {sourceScope : RecurScope sourceEnvironment grade ty sourceCurrent}
    {targetScope : RecurScope targetEnvironment grade ty targetCurrent}
    {currentSubstitution : RePPL.Ch.Substitution sourceCurrent targetCurrent}
    {erasedSubstitution : RePPL.Ch.Substitution sourceScope.erased targetScope.erased}
    {transport : RecurScope.Subst outerSubstitution outerMeasurable sourceScope targetScope
      currentSubstitution erasedSubstitution}
    {childGrade : Grade} {childTy : Ty} {childResult : FirstOrder childTy}
    {sourceCode sourceCode' : Code sourceCurrent childGrade childTy}
    {targetCode targetCode' : Code targetCurrent childGrade childTy}
    {sourceReading : PositiveBody result inner sourceScope childResult sourceCode}
    {sourceReading' : PositiveBody result inner sourceScope childResult sourceCode'}
    {targetReading : PositiveBody result inner targetScope childResult targetCode}
    {targetReading' : PositiveBody result inner targetScope childResult targetCode'}
    (precomp : transport.OperatorPrecomp sourceReading targetReading)
    (sourceSame : sourceReading.kernelMap = sourceReading'.kernelMap)
    (targetSame : targetReading.kernelMap = targetReading'.kernelMap) :
    transport.OperatorPrecomp sourceReading' targetReading' := by
  intro continuation targetContinuation related
  rw [← sourceSame, ← targetSame]
  exact precomp continuation targetContinuation related

/-- A case split whose erased scrutinee is substituted preserves the
transported operator relation of its two branches. -/
theorem RecurScope.Subst.OperatorPrecomp.sumCases
    {source target : Ctx}
    {sourceEnvironment : FirstOrderContext source}
    {targetEnvironment : FirstOrderContext target}
    {grade : Grade} {ty : Ty} {result : FirstOrder ty} {inner : RecurInner}
    {outerSubstitution : RePPL.Ch.Substitution source target}
    {outerMeasurable : MeasurableSubstitution sourceEnvironment targetEnvironment
      outerSubstitution}
    {sourceCurrent targetCurrent : Ctx}
    {sourceScope : RecurScope sourceEnvironment grade ty sourceCurrent}
    {targetScope : RecurScope targetEnvironment grade ty targetCurrent}
    {currentSubstitution : RePPL.Ch.Substitution sourceCurrent targetCurrent}
    {erasedSubstitution : RePPL.Ch.Substitution sourceScope.erased targetScope.erased}
    {transport : RecurScope.Subst outerSubstitution outerMeasurable sourceScope targetScope
      currentSubstitution erasedSubstitution}
    {left right childTy : Ty} {childGrade : Grade}
    (leftType : FirstOrder left) (rightType : FirstOrder right)
    {childResult : FirstOrder childTy}
    (scrutinee : sourceScope.erased ⊢ left ⊕ right) {pure : Pure scrutinee}
    (measurable : ValueMeasurable sourceScope.firstOrder (.sum leftType rightType)
      scrutinee pure)
    {sourceFirst : Code (left :: sourceCurrent) childGrade childTy}
    {targetFirst : Code (left :: targetCurrent) childGrade childTy}
    {sourceSecond : Code (right :: sourceCurrent) childGrade childTy}
    {targetSecond : Code (right :: targetCurrent) childGrade childTy}
    {sourceLeft : PositiveBody result inner (sourceScope.cons leftType) childResult
      sourceFirst}
    {targetLeft : PositiveBody result inner (targetScope.cons leftType) childResult
      targetFirst}
    {sourceRight : PositiveBody result inner (sourceScope.cons rightType) childResult
      sourceSecond}
    {targetRight : PositiveBody result inner (targetScope.cons rightType) childResult
      targetSecond}
    (leftPrecomp : (transport.cons leftType).OperatorPrecomp sourceLeft targetLeft)
    (rightPrecomp : (transport.cons rightType).OperatorPrecomp sourceRight targetRight) :
    transport.OperatorPrecomp
      (.sumCases leftType rightType scrutinee measurable sourceLeft sourceRight)
      (.sumCases leftType rightType (scrutinee.subst erasedSubstitution)
        (transport.scrutinee_measurable leftType rightType scrutinee measurable)
        targetLeft targetRight) := by
  intro continuation targetContinuation related
  let asMeaning : {current : Ctx} → {environment : FirstOrderContext current} →
      Kernel.SFiniteKernel environment.space childResult.space →
      Meaning environment childResult .sfin :=
    fun kernel => ⟨kernel.kernel, kernel.sfinite, fun impossible => nomatch impossible⟩
  have leftEqual := leftPrecomp continuation targetContinuation related
  have rightEqual := rightPrecomp continuation targetContinuation related
  change (Meaning.sumCases leftType rightType (scrutinee.subst erasedSubstitution)
      (transport.scrutinee_measurable leftType rightType scrutinee measurable)
      (asMeaning (targetLeft.kernelMap.operator targetContinuation))
      (asMeaning (targetRight.kernelMap.operator targetContinuation))).kernel =
    (Meaning.sumCases leftType rightType scrutinee measurable
      (asMeaning (sourceLeft.kernelMap.operator continuation))
      (asMeaning (sourceRight.kernelMap.operator continuation))).kernel.precomp _ _
  apply Kernel.ext
  intro input
  rw [Meaning.sumCases_apply]
  change _ = (Meaning.sumCases leftType rightType scrutinee measurable
      (asMeaning (sourceLeft.kernelMap.operator continuation))
      (asMeaning (sourceRight.kernelMap.operator continuation))).kernel
    (erasedSubstitution.eval base transport.erasedMeasurable.pure input)
  rw [Meaning.sumCases_apply, eval_subst_pure pure erasedSubstitution transport.erasedMeasurable.pure]
  cases scrutinee.eval base pure (erasedSubstitution.eval base transport.erasedMeasurable.pure input) with
  | inl value =>
      change (targetLeft.kernelMap.operator targetContinuation).kernel (value, input) =
        (sourceLeft.kernelMap.operator continuation).kernel
          (value, erasedSubstitution.eval base transport.erasedMeasurable.pure input)
      rw [leftEqual]
      exact congrArg (sourceLeft.kernelMap.operator continuation).kernel
        (RePPL.Ch.Substitution.eval_lift base erasedSubstitution transport.erasedMeasurable.pure
          (transport.erasedMeasurable.lift leftType).pure value input)
  | inr value =>
      change (targetRight.kernelMap.operator targetContinuation).kernel (value, input) =
        (sourceRight.kernelMap.operator continuation).kernel
          (value, erasedSubstitution.eval base transport.erasedMeasurable.pure input)
      rw [rightEqual]
      exact congrArg (sourceRight.kernelMap.operator continuation).kernel
        (RePPL.Ch.Substitution.eval_lift base erasedSubstitution transport.erasedMeasurable.pure
          (transport.erasedMeasurable.lift rightType).pure value input)

/-- A closed child keeps its independent reading after substitution, read
through the substituted erased environment. -/
private theorem RecurScope.Subst.recognize_closed
    {source target : Ctx}
    {sourceEnvironment : FirstOrderContext source}
    {targetEnvironment : FirstOrderContext target}
    {grade : Grade} {ty : Ty} {result : FirstOrder ty} {inner : RecurInner}
    {outerSubstitution : RePPL.Ch.Substitution source target}
    {outerMeasurable : MeasurableSubstitution sourceEnvironment targetEnvironment
      outerSubstitution}
    {sourceCurrent targetCurrent : Ctx}
    {sourceScope : RecurScope sourceEnvironment grade ty sourceCurrent}
    {targetScope : RecurScope targetEnvironment grade ty targetCurrent}
    {currentSubstitution : RePPL.Ch.Substitution sourceCurrent targetCurrent}
    {erasedSubstitution : RePPL.Ch.Substitution sourceScope.erased targetScope.erased}
    (transport : RecurScope.Subst outerSubstitution outerMeasurable sourceScope targetScope
      currentSubstitution erasedSubstitution)
    (innerSubstitutable : Derivation.InnerSubstitutable inner)
    {childGrade : Grade} {childTy : Ty} (childResult : FirstOrder childTy)
    (code : Code sourceCurrent childGrade childTy)
    (dropped : Code sourceScope.erased childGrade childTy)
    (found : Finite.renameOption code sourceScope.drop = some dropped)
    (premise : (PositiveBody.recognize result inner sourceScope childResult code).Premise) :
    ∃ targetPremise : (PositiveBody.recognize result inner targetScope childResult
        (code.subst currentSubstitution)).Premise,
      transport.OperatorPrecomp
        ((PositiveBody.recognize result inner sourceScope childResult code).reconstruct premise)
        ((PositiveBody.recognize result inner targetScope childResult
          (code.subst currentSubstitution)).reconstruct targetPremise) := by
  have targetFound : Finite.renameOption (code.subst currentSubstitution) targetScope.drop =
      some (dropped.subst erasedSubstitution) := by
    rw [transport.drop_subst, found]
    rfl
  revert premise
  rw [PositiveBody.recognize_of_some result inner sourceScope childResult code dropped found,
    PositiveBody.recognize_of_some result inner targetScope childResult _ _ targetFound]
  intro premise
  refine ⟨⟨premise.1.subst targetScope.firstOrder erasedSubstitution transport.erasedMeasurable,
    transport.independent_read inner innerSubstitutable dropped premise.1 premise.2⟩, ?_⟩
  intro continuation targetContinuation _
  rw [PositiveBody.independentPlan_kernelMap, PositiveBody.independentPlan_kernelMap]
  rfl

/-- Reduce the transport of a recognized child to its open plan. -/
private theorem RecurScope.Subst.recognize_of_open
    {source target : Ctx}
    {sourceEnvironment : FirstOrderContext source}
    {targetEnvironment : FirstOrderContext target}
    {grade : Grade} {ty : Ty} {result : FirstOrder ty} {inner : RecurInner}
    {outerSubstitution : RePPL.Ch.Substitution source target}
    {outerMeasurable : MeasurableSubstitution sourceEnvironment targetEnvironment
      outerSubstitution}
    {sourceCurrent targetCurrent : Ctx}
    {sourceScope : RecurScope sourceEnvironment grade ty sourceCurrent}
    {targetScope : RecurScope targetEnvironment grade ty targetCurrent}
    {currentSubstitution : RePPL.Ch.Substitution sourceCurrent targetCurrent}
    {erasedSubstitution : RePPL.Ch.Substitution sourceScope.erased targetScope.erased}
    (transport : RecurScope.Subst outerSubstitution outerMeasurable sourceScope targetScope
      currentSubstitution erasedSubstitution)
    (innerSubstitutable : Derivation.InnerSubstitutable inner)
    {childGrade : Grade} {childTy : Ty} (childResult : FirstOrder childTy)
    (code : Code sourceCurrent childGrade childTy)
    (openCase : Finite.renameOption code sourceScope.drop = none →
      ∀ premise : (PositiveBody.recognizeOpen result inner code sourceScope
        childResult).Premise,
      ∃ targetPremise : (PositiveBody.recognizeOpen result inner
          (code.subst currentSubstitution) targetScope childResult).Premise,
        transport.OperatorPrecomp
          ((PositiveBody.recognizeOpen result inner code sourceScope childResult).reconstruct
            premise)
          ((PositiveBody.recognizeOpen result inner (code.subst currentSubstitution)
            targetScope childResult).reconstruct targetPremise))
    (premise : (PositiveBody.recognize result inner sourceScope childResult code).Premise) :
    ∃ targetPremise : (PositiveBody.recognize result inner targetScope childResult
        (code.subst currentSubstitution)).Premise,
      transport.OperatorPrecomp
        ((PositiveBody.recognize result inner sourceScope childResult code).reconstruct premise)
        ((PositiveBody.recognize result inner targetScope childResult
          (code.subst currentSubstitution)).reconstruct targetPremise) := by
  cases found : Finite.renameOption code sourceScope.drop with
  | some dropped =>
      exact transport.recognize_closed innerSubstitutable childResult code dropped found premise
  | none =>
      have targetFound : Finite.renameOption (code.subst currentSubstitution)
          targetScope.drop = none := by
        rw [transport.drop_subst, found]
        rfl
      revert premise
      rw [PositiveBody.recognize_of_none result inner sourceScope childResult code found,
        PositiveBody.recognize_of_none result inner targetScope childResult _ targetFound]
      exact openCase found

/-- The premise-transport obligation at code judgments. Values and argument
tuples carry none. -/
private def PositiveBody.SubstMotive {source : Ctx}
    (sourceEnvironment : FirstOrderContext source) (grade : Grade) {ty : Ty}
    (result : FirstOrder ty) (inner : RecurInner) (sourceCurrent : Ctx) :
    {judgment : Judgment} → Phrase sourceCurrent judgment → Prop
  | .code _ childTy, code =>
      ∀ {target : Ctx} {targetEnvironment : FirstOrderContext target}
        {outerSubstitution : RePPL.Ch.Substitution source target}
        {outerMeasurable : MeasurableSubstitution sourceEnvironment targetEnvironment
          outerSubstitution}
        {targetCurrent : Ctx}
        {sourceScope : RecurScope sourceEnvironment grade ty sourceCurrent}
        {targetScope : RecurScope targetEnvironment grade ty targetCurrent}
        {currentSubstitution : RePPL.Ch.Substitution sourceCurrent targetCurrent}
        {erasedSubstitution : RePPL.Ch.Substitution sourceScope.erased targetScope.erased}
        (transport : RecurScope.Subst outerSubstitution outerMeasurable sourceScope
          targetScope currentSubstitution erasedSubstitution)
        (childResult : FirstOrder childTy)
        (premise : (PositiveBody.recognize result inner sourceScope childResult code).Premise),
        ∃ targetPremise : (PositiveBody.recognize result inner targetScope childResult
            (code.subst currentSubstitution)).Premise,
          transport.OperatorPrecomp
            ((PositiveBody.recognize result inner sourceScope childResult code).reconstruct
              premise)
            ((PositiveBody.recognize result inner targetScope childResult
              (code.subst currentSubstitution)).reconstruct targetPremise)
  | .val _, _ => True
  | .args _, _ => True

private theorem PositiveBody.recognize_subst_at {source : Ctx}
    (sourceEnvironment : FirstOrderContext source) (grade : Grade) {ty : Ty}
    (result : FirstOrder ty) (inner : RecurInner)
    (innerSubstitutable : Derivation.InnerSubstitutable inner)
    {sourceCurrent : Ctx} {judgment : Judgment} (phrase : Phrase sourceCurrent judgment) :
    PositiveBody.SubstMotive sourceEnvironment grade result inner sourceCurrent phrase := by
  induction phrase with
  | force value _ =>
      intro target targetEnvironment outerSubstitution outerMeasurable targetCurrent
        sourceScope targetScope currentSubstitution erasedSubstitution transport
        childResult premise
      refine transport.recognize_of_open innerSubstitutable childResult _ ?_ premise
      intro _ openPremise
      obtain ⟨sameGrade, sameTy, sameValue, sameResult⟩ :=
        PositiveBody.callPlan_premise result inner sourceScope childResult value openPremise
      have gradeEq := sameGrade.symm
      subst gradeEq
      have tyEq := sameTy.symm
      subst tyEq
      cases eq_of_heq sameValue
      have resultEq := (eq_of_heq sameResult).symm
      subst resultEq
      revert openPremise
      change ∀ openPremise : (PositiveBody.callPlan result inner sourceScope result
          (.var sourceScope.again)).Premise,
        ∃ targetPremise : (PositiveBody.callPlan result inner targetScope result
            (currentSubstitution sourceScope.again)).Premise,
          transport.OperatorPrecomp
            ((PositiveBody.callPlan result inner sourceScope result
              (.var sourceScope.again)).reconstruct openPremise)
            ((PositiveBody.callPlan result inner targetScope result
              (currentSubstitution sourceScope.again)).reconstruct targetPremise)
      rw [transport.againAgree, PositiveBody.callPlan_again, PositiveBody.callPlan_again]
      intro _
      exact ⟨PUnit.unit, RecurScope.Subst.OperatorPrecomp.call transport⟩
  | bind source continuation sourceInduction continuationInduction =>
      intro target targetEnvironment outerSubstitution outerMeasurable targetCurrent
        sourceScope targetScope currentSubstitution erasedSubstitution transport
        childResult premise
      refine transport.recognize_of_open innerSubstitutable childResult _ ?_ premise
      intro _ openPremise
      obtain ⟨firstType, found⟩ := PositiveBody.recognizeOpen_bind_premise result inner
        source continuation sourceScope childResult openPremise
      revert openPremise
      change ∀ openPremise : (PositiveBody.recognizeOpen result inner (.bind source continuation)
          sourceScope childResult).Premise,
        ∃ targetPremise : (PositiveBody.recognizeOpen result inner
            (.bind (source.subst currentSubstitution)
              (continuation.subst currentSubstitution.lift)) targetScope childResult).Premise,
          transport.OperatorPrecomp
            ((PositiveBody.recognizeOpen result inner (.bind source continuation)
              sourceScope childResult).reconstruct openPremise)
            ((PositiveBody.recognizeOpen result inner
              (.bind (source.subst currentSubstitution)
                (continuation.subst currentSubstitution.lift)) targetScope childResult).reconstruct
              targetPremise)
      rw [PositiveBody.recognizeOpen_bind result inner source continuation sourceScope
          childResult firstType found,
        PositiveBody.recognizeOpen_bind result inner _ _ targetScope childResult firstType found]
      rintro ⟨sourcePremise, continuationPremise⟩
      obtain ⟨sourceTarget, sourcePrecomp⟩ :=
        sourceInduction transport firstType.down sourcePremise
      obtain ⟨continuationTarget, continuationPrecomp⟩ :=
        continuationInduction (transport.cons firstType.down) childResult continuationPremise
      exact ⟨⟨sourceTarget, continuationTarget⟩,
        RecurScope.Subst.OperatorPrecomp.bind sourcePrecomp continuationPrecomp⟩
  | sumCases scrutinee first second _ firstInduction secondInduction =>
      intro target targetEnvironment outerSubstitution outerMeasurable targetCurrent
        sourceScope targetScope currentSubstitution erasedSubstitution transport
        childResult premise
      refine transport.recognize_of_open innerSubstitutable childResult _ ?_ premise
      intro _ openPremise
      obtain ⟨leftType, rightType, dropped, leftFound, rightFound, found⟩ :=
        PositiveBody.recognizeOpen_sumCases_premise result inner scrutinee first second
          sourceScope childResult openPremise
      have targetFound : Finite.renameOption (scrutinee.subst currentSubstitution)
          targetScope.drop = some (dropped.subst erasedSubstitution) := by
        rw [transport.drop_subst, found]
        rfl
      revert openPremise
      change ∀ openPremise : (PositiveBody.recognizeOpen result inner
          (.sumCases scrutinee first second) sourceScope childResult).Premise,
        ∃ targetPremise : (PositiveBody.recognizeOpen result inner
            (.sumCases (scrutinee.subst currentSubstitution)
              (first.subst currentSubstitution.lift) (second.subst currentSubstitution.lift))
            targetScope childResult).Premise,
          transport.OperatorPrecomp
            ((PositiveBody.recognizeOpen result inner (.sumCases scrutinee first second)
              sourceScope childResult).reconstruct openPremise)
            ((PositiveBody.recognizeOpen result inner
              (.sumCases (scrutinee.subst currentSubstitution)
                (first.subst currentSubstitution.lift) (second.subst currentSubstitution.lift))
              targetScope childResult).reconstruct targetPremise)
      rw [PositiveBody.recognizeOpen_sumCases result inner scrutinee first second sourceScope
          childResult leftType rightType leftFound rightFound dropped found,
        PositiveBody.recognizeOpen_sumCases result inner _ _ _ targetScope childResult
          leftType rightType leftFound rightFound _ targetFound]
      intro openPremise
      obtain ⟨leftTarget, leftPrecomp⟩ :=
        firstInduction (transport.cons leftType.down) childResult openPremise.2.1
      obtain ⟨rightTarget, rightPrecomp⟩ :=
        secondInduction (transport.cons rightType.down) childResult openPremise.2.2
      refine ⟨⟨⟨subst_pure openPremise.1.1 erasedSubstitution transport.erasedMeasurable.pure,
        transport.scrutinee_measurable leftType.down rightType.down dropped
          openPremise.1.2⟩, leftTarget, rightTarget⟩, ?_⟩
      exact (RecurScope.Subst.OperatorPrecomp.sumCases leftType.down rightType.down dropped
        openPremise.1.2 leftPrecomp rightPrecomp).congr
        (PositiveBody.sumCasesPlan_kernelMap result inner sourceScope _ _ childResult dropped
          found _ _ openPremise).symm
        (PositiveBody.sumCasesPlan_kernelMap result inner targetScope leftType.down
          rightType.down childResult (dropped.subst erasedSubstitution) targetFound
          (PositiveBody.recognize result inner (targetScope.cons leftType.down) childResult
            (first.subst currentSubstitution.lift))
          (PositiveBody.recognize result inner (targetScope.cons rightType.down) childResult
            (second.subst currentSubstitution.lift))
          ⟨⟨subst_pure openPremise.1.1 erasedSubstitution transport.erasedMeasurable.pure,
            transport.scrutinee_measurable leftType.down rightType.down dropped
              openPremise.1.2⟩, leftTarget, rightTarget⟩).symm
  | _ =>
      first
        | trivial
        | intro target targetEnvironment outerSubstitution outerMeasurable targetCurrent
            sourceScope targetScope currentSubstitution erasedSubstitution transport
            childResult premise
          refine transport.recognize_of_open innerSubstitutable childResult _ ?_ premise
          intro _ openPremise
          exact nomatch openPremise

/-- A syntax-selected premise for a generic recursive body transports through
a measurable substitution. The target reading's least kernel is the source one
precomposed with the substitution's evaluation. -/
@[trust_claim] theorem PositiveBody.recognizeRoot_subst
    {source target : Ctx} {grade : Grade} {ty : Ty}
    (sourceEnvironment : FirstOrderContext source)
    (targetEnvironment : FirstOrderContext target)
    (result : FirstOrder ty) (inner : Derivation.Inner)
    (innerSubstitutable : Derivation.InnerSubstitutable inner)
    (body : Code (.thunk grade ty :: source) grade ty)
    (notLoop : NotLoopBody grade body)
    (substitution : RePPL.Ch.Substitution source target)
    (measurable : MeasurableSubstitution sourceEnvironment targetEnvironment substitution)
    (sourcePremise :
      (PositiveBody.recognizeRoot sourceEnvironment result inner grade body).Premise) :
    ∃ targetPremise :
        (PositiveBody.recognizeRoot targetEnvironment result inner grade
          (body.subst substitution.lift)).Premise,
      ((PositiveBody.recognizeRoot targetEnvironment result inner grade
        (body.subst substitution.lift)).reconstruct targetPremise).leastKernel.kernel =
      ((PositiveBody.recognizeRoot sourceEnvironment result inner grade body).reconstruct
        sourcePremise).leastKernel.kernel.precomp
          (substitution.eval base measurable.pure) measurable.eval_measurable := by
  revert sourcePremise
  rw [recognizeRoot_of_notLoop sourceEnvironment result inner body notLoop,
    recognizeRoot_of_notLoop targetEnvironment result inner _
      (NotLoopBody.subst body notLoop substitution)]
  intro sourcePremise
  obtain ⟨targetPremise, precomp⟩ :=
    PositiveBody.recognize_subst_at sourceEnvironment grade result inner innerSubstitutable body
      (RecurScope.Subst.root (grade := grade) (ty := ty) substitution measurable) result
      sourcePremise
  exact ⟨targetPremise, PositiveBody.leastKernel_precomp _ _ _ _ precomp⟩

/-- A generic recursive reading transports through a measurable substitution.
At probability grade, mass-one termination transports through the kernel
equation. -/
@[trust_claim] theorem RecognizedRecur.subst
    {source target : Ctx} {grade : Grade} {ty : Ty}
    {sourceEnvironment : FirstOrderContext source}
    (targetEnvironment : FirstOrderContext target)
    {result : FirstOrder ty} (inner : Derivation.Inner)
    (innerSubstitutable : Derivation.InnerSubstitutable inner)
    (innerFunctional : Derivation.InnerFunctional inner)
    {body : Code (.thunk grade ty :: source) grade ty}
    (recognized : RecognizedRecur (environment := sourceEnvironment) result inner body)
    (substitution : RePPL.Ch.Substitution source target)
    (measurable : MeasurableSubstitution sourceEnvironment targetEnvironment substitution) :
    ∃ targetRecognized : RecognizedRecur (environment := targetEnvironment) result inner
        (body.subst substitution.lift),
      targetRecognized.meaning.kernel =
        recognized.meaning.kernel.precomp
          (substitution.eval base measurable.pure) measurable.eval_measurable := by
  obtain ⟨targetPremise, transported⟩ := PositiveBody.recognizeRoot_subst sourceEnvironment
    targetEnvironment result inner innerSubstitutable body recognized.notLoop substitution
    measurable (Classical.choice recognized.available)
  let available : Nonempty (PositiveBody.recognizeRoot targetEnvironment result inner grade
      (body.subst substitution.lift)).Premise := ⟨targetPremise⟩
  have same := PositiveBody.recognizeRoot_leastKernel_congr targetEnvironment result inner
    innerFunctional (body.subst substitution.lift) (Classical.choice available) targetPremise
  refine ⟨⟨available, ?_, NotLoopBody.subst body recognized.notLoop substitution⟩, ?_⟩
  · intro probability input
    change ((PositiveBody.recognizeRoot targetEnvironment result inner grade
      (body.subst substitution.lift)).reconstruct (Classical.choice available)).leastKernel.kernel
        input Set.univ = ENNReal.one
    rw [same, transported]
    exact recognized.almostSure probability (substitution.eval base measurable.pure input)
  · change ((PositiveBody.recognizeRoot targetEnvironment result inner grade
      (body.subst substitution.lift)).reconstruct (Classical.choice available)).leastKernel.kernel = _
    rw [same, transported]
    rfl

/-- Transport obligation at code judgments; values and argument tuples carry
none. -/
@[trust_claim] def Derivation.Substitutable (inner : Derivation.Inner) {context : Ctx} :
    {judgment : Judgment} → Phrase context judgment → Prop
  | .code grade ty, source =>
    ∀ {environment : FirstOrderContext context} {result : FirstOrder ty}
      {meaning : Meaning environment result grade},
      Derivation.graphStep inner source environment result meaning →
      ∀ {target : Ctx} (targetEnvironment : FirstOrderContext target)
        (substitution : RePPL.Ch.Substitution context target)
        (measurable : MeasurableSubstitution environment targetEnvironment substitution),
        Derivation.graphStep inner (source.subst substitution) targetEnvironment result
          (meaning.subst targetEnvironment substitution measurable)
  | .val _, _ => True
  | .args _, _ => True

private theorem Derivation.subst_at (inner : Derivation.Inner)
    (innerSubstitutable : Derivation.InnerSubstitutable inner)
    (innerFunctional : Derivation.InnerFunctional inner) {context : Ctx}
    {judgment : Judgment} (phrase : Phrase context judgment) : Substitutable inner phrase := by
  induction phrase with
  | ret value =>
    intro environment result meaning derivation target targetEnvironment substitution measurable
    rcases derivation with ⟨pure, valueMeasurable, equal⟩
    refine ⟨_, valueMeasurable.subst substitution measurable.pure measurable.measurable, ?_⟩
    apply Kernel.ext
    intro input
    change meaning.kernel (substitution.eval base measurable.pure input) = _
    rw [equal]
    change Measure.dirac _ _ = Measure.dirac _ _
    rw [eval_subst_pure pure substitution measurable.pure]
  | realFn function argument =>
    intro environment result meaning derivation target targetEnvironment substitution measurable
    rcases derivation with ⟨pure, valueMeasurable, equal⟩
    refine ⟨_, valueMeasurable.subst substitution measurable.pure measurable.measurable, ?_⟩
    apply Kernel.ext
    intro input
    change meaning.kernel (substitution.eval base measurable.pure input) = _
    rw [equal]
    change Measure.dirac _ (realFunction function
        (argument.eval base pure (substitution.eval base measurable.pure input))) =
      Measure.dirac _ (realFunction function ((argument.subst substitution).eval base _ input))
    rw [eval_subst_pure pure substitution measurable.pure]
  | prim primitive arguments =>
    cases primitive with
    | uniform =>
      cases arguments
      intro environment result meaning derivation target targetEnvironment substitution measurable
      apply Kernel.ext
      intro input
      change meaning.kernel (substitution.eval base measurable.pure input) = _
      rw [derivation]
      rfl
    | categorical count nonzero =>
      cases arguments with
      | argsCons weights rest =>
        cases rest
        intro environment result meaning derivation target targetEnvironment substitution measurable
        rcases derivation with ⟨pure, weightsMeasurable, equal⟩
        refine ⟨_, weightsMeasurable.subst substitution measurable.pure measurable.measurable, ?_⟩
        apply Kernel.ext
        intro input
        change meaning.kernel (substitution.eval base measurable.pure input) = _
        rw [equal]
        change laneDraw count (weights.eval base pure (substitution.eval base measurable.pure input)) =
          laneDraw count ((weights.subst substitution).eval base _ input)
        rw [eval_subst_pure pure substitution measurable.pure]
  | lift source induction =>
    intro environment result meaning derivation target targetEnvironment substitution measurable
    rcases derivation with ⟨sourceMeaning, sourceDerivation, equal⟩
    refine ⟨sourceMeaning.subst targetEnvironment substitution measurable,
      induction sourceDerivation targetEnvironment substitution measurable, ?_⟩
    apply Kernel.ext
    intro input
    change meaning.kernel _ = sourceMeaning.kernel _
    rw [equal]
  | bind source continuation sourceInduction continuationInduction =>
    intro environment result meaning derivation target targetEnvironment substitution measurable
    rcases derivation with ⟨firstType, sourceMeaning, continuationMeaning,
      sourceDerivation, continuationDerivation, equal⟩
    refine ⟨firstType, sourceMeaning.subst targetEnvironment substitution measurable,
      continuationMeaning.subst (FirstOrderContext.cons firstType targetEnvironment)
        substitution.lift (measurable.lift firstType),
      sourceInduction sourceDerivation targetEnvironment substitution measurable,
      continuationInduction continuationDerivation _ substitution.lift
        (measurable.lift firstType), ?_⟩
    apply Kernel.ext
    intro input
    change meaning.kernel (substitution.eval base measurable.pure input) = _
    rw [equal, Meaning.bind_apply, Meaning.bind_apply]
    apply congrArg (Measure.bind (sourceMeaning.kernel (substitution.eval base measurable.pure input)))
    apply Kernel.ext
    intro value
    change continuationMeaning.kernel (value, substitution.eval base measurable.pure input) =
      continuationMeaning.kernel (RePPL.Ch.Substitution.eval base substitution.lift
        (measurable.lift firstType).pure (value, input))
    rw [RePPL.Ch.Substitution.eval_lift base substitution measurable.pure]
  | score weight =>
    intro environment result meaning derivation target targetEnvironment substitution measurable
    rcases derivation with ⟨pure, valueMeasurable, equal⟩
    refine ⟨_, valueMeasurable.subst substitution measurable.pure measurable.measurable, ?_⟩
    apply Kernel.ext
    intro input
    change meaning.kernel (substitution.eval base measurable.pure input) = _
    rw [equal, Meaning.score_apply, Meaning.score_apply,
      eval_subst_pure pure substitution measurable.pure]
  | normalize source induction =>
    intro environment result meaning derivation target targetEnvironment substitution measurable
    rcases derivation with ⟨sourceMeaning, sourceDerivation, ready, equal⟩
    refine ⟨sourceMeaning.subst targetEnvironment substitution measurable,
      induction sourceDerivation targetEnvironment substitution measurable,
      fun input => ready (substitution.eval base measurable.pure input), ?_⟩
    apply Kernel.ext
    intro input
    change meaning.kernel (substitution.eval base measurable.pure input) = _
    rw [equal]
    exact Meaning.normalize_congr_at _ _ _ _ _ _ rfl
  | sumCases scrutinee first second _ firstInduction secondInduction =>
    intro environment result meaning derivation target targetEnvironment substitution measurable
    rcases derivation with ⟨leftType, rightType, pure, valueMeasurable, firstMeaning,
      secondMeaning, firstDerivation, secondDerivation, equal⟩
    refine ⟨leftType, rightType, _,
      valueMeasurable.subst substitution measurable.pure measurable.measurable,
      firstMeaning.subst (FirstOrderContext.cons leftType targetEnvironment) substitution.lift
        (measurable.lift leftType),
      secondMeaning.subst (FirstOrderContext.cons rightType targetEnvironment) substitution.lift
        (measurable.lift rightType),
      firstInduction firstDerivation _ substitution.lift (measurable.lift leftType),
      secondInduction secondDerivation _ substitution.lift (measurable.lift rightType), ?_⟩
    apply Kernel.ext
    intro input
    change meaning.kernel (substitution.eval base measurable.pure input) = _
    rw [equal, Meaning.sumCases_apply, Meaning.sumCases_apply,
      eval_subst_pure pure substitution measurable.pure]
    change Sum.elim _ _ (scrutinee.eval base pure (substitution.eval base measurable.pure input)) =
      Sum.elim _ _ (scrutinee.eval base pure (substitution.eval base measurable.pure input))
    cases scrutinee.eval base pure (substitution.eval base measurable.pure input) with
    | inl value =>
        exact congrArg firstMeaning.kernel (RePPL.Ch.Substitution.eval_lift base substitution
          measurable.pure (measurable.lift leftType).pure value input).symm
    | inr value =>
        exact congrArg secondMeaning.kernel (RePPL.Ch.Substitution.eval_lift base substitution
          measurable.pure (measurable.lift rightType).pure value input).symm
  | vmap values body _ bodyInduction =>
    intro environment result meaning derivation target targetEnvironment substitution measurable
    rcases derivation with ⟨argumentType, pure, valueMeasurable, bodyMeaning, bodyDerivation,
      equal⟩
    refine ⟨argumentType, _, valueMeasurable.subst substitution measurable.pure measurable.measurable,
      bodyMeaning.subst (FirstOrderContext.cons argumentType targetEnvironment) substitution.lift
        (measurable.lift argumentType),
      bodyInduction bodyDerivation _ substitution.lift (measurable.lift argumentType), ?_⟩
    apply Kernel.ext
    intro input
    change meaning.kernel (substitution.eval base measurable.pure input) = _
    rw [equal]
    apply GradedKernel.product_congr_at
    intro index
    change bodyMeaning.kernel (values.eval base pure (substitution.eval base measurable.pure input) index,
      substitution.eval base measurable.pure input) = bodyMeaning.kernel
        (RePPL.Ch.Substitution.eval base substitution.lift (measurable.lift argumentType).pure
          ((values.subst substitution).eval base _ input index, input))
    rw [eval_subst_pure pure substitution measurable.pure,
      RePPL.Ch.Substitution.eval_lift base substitution measurable.pure]
  | superpose countable body bodyInduction =>
    intro environment result meaning derivation target targetEnvironment substitution measurable
    rcases derivation with ⟨bodyMeaning, bodyDerivation, equal⟩
    refine ⟨bodyMeaning.subst (FirstOrderContext.cons countable.firstOrder targetEnvironment)
        substitution.lift (measurable.lift countable.firstOrder),
      bodyInduction bodyDerivation _ substitution.lift (measurable.lift countable.firstOrder), ?_⟩
    apply Kernel.ext
    intro input
    change meaning.kernel (substitution.eval base measurable.pure input) = _
    rw [equal]
    exact (Meaning.superposeKernel_apply_congr environment targetEnvironment countable result
      bodyMeaning.kernel
      (bodyMeaning.subst (FirstOrderContext.cons countable.firstOrder targetEnvironment)
        substitution.lift (measurable.lift countable.firstOrder)).kernel
      (substitution.eval base measurable.pure input) input fun value =>
        congrArg bodyMeaning.kernel (RePPL.Ch.Substitution.eval_lift base substitution
          measurable.pure (measurable.lift countable.firstOrder).pure value input)).symm
  | mem key body bodyInduction =>
    intro environment result meaning derivation target targetEnvironment substitution measurable
    obtain ⟨bodyMeaning, bodyDerivation, equal⟩ := derivation
    refine ⟨bodyMeaning.subst (FirstOrderContext.cons key.countable.firstOrder targetEnvironment)
        substitution.lift (measurable.lift key.countable.firstOrder),
      bodyInduction bodyDerivation _ substitution.lift (measurable.lift key.countable.firstOrder), ?_⟩
    apply Kernel.ext
    intro input
    change meaning.kernel (substitution.eval base measurable.pure input) = _
    rw [equal]
    apply Meaning.mem_apply_congr
    intro point
    change bodyMeaning.kernel (point, substitution.eval base measurable.pure input) =
      bodyMeaning.kernel (RePPL.Ch.Substitution.eval base substitution.lift
        (measurable.lift key.countable.firstOrder).pure (point, input))
    rw [RePPL.Ch.Substitution.eval_lift base substitution measurable.pure]
  | force =>
    intro _ _ _ derivation
    exact False.elim derivation
  | @recur _ grade ty body _ =>
    have generic : ∀ {environment : FirstOrderContext _} {result : FirstOrder ty}
        {meaning : Meaning environment result grade}
        (recognized : RecognizedRecur (environment := environment) result inner body),
        meaning.kernel = recognized.meaning.kernel →
        ∀ {target : Ctx} (targetEnvironment : FirstOrderContext target)
          (substitution : RePPL.Ch.Substitution _ target)
          (measurable : MeasurableSubstitution environment targetEnvironment substitution),
          ∃ targetRecognized : RecognizedRecur (environment := targetEnvironment) result inner
              (body.subst substitution.lift),
            (meaning.subst targetEnvironment substitution measurable).kernel =
              targetRecognized.meaning.kernel := by
      intro environment result meaning recognized equal target targetEnvironment
        substitution measurable
      obtain ⟨targetRecognized, kernel⟩ := RecognizedRecur.subst targetEnvironment inner
        innerSubstitutable innerFunctional recognized substitution measurable
      refine ⟨targetRecognized, ?_⟩
      rw [kernel]
      change meaning.kernel.precomp (substitution.eval base measurable.pure)
        measurable.eval_measurable = _
      rw [equal]
    cases grade with
    | sfin =>
      intro environment result meaning derivation target targetEnvironment substitution measurable
      obtain ⟨recognized, equal⟩ := derivation
      exact generic recognized equal targetEnvironment substitution measurable
    | prob =>
      intro environment result meaning derivation target targetEnvironment substitution measurable
      rcases derivation with loopDerivation | ⟨recognized, equal⟩
      case inr => exact Or.inr (generic recognized equal targetEnvironment substitution measurable)
      obtain ⟨attempt, pattern, available, ready, equal⟩ := loopDerivation
      cases pattern
      let sourcePremise := Classical.choice available
      let data := PositiveBody.recognizeRootLoopBodyData result inner attempt sourcePremise
      let attemptMeaning := data.1
      let attemptReading := data.2.1
      let retReading : ∀ {erased : Ctx} (localEnvironment : FirstOrderContext erased)
          (boundVar : Var erased ty),
          inner.read (.ret (.var boundVar)) localEnvironment result
            (Meaning.ret (.var boundVar)
              (ValueMeasurable.var localEnvironment boundVar)) := data.2.2
      let targetAttempt := attempt.subst substitution
      let targetMeaning := attemptMeaning.subst targetEnvironment substitution measurable
      have targetReading : inner.read targetAttempt targetEnvironment (.sum .unit result)
          targetMeaning := innerSubstitutable attempt attemptReading targetEnvironment
            substitution measurable
      let targetPremise := PositiveBody.recognizeRootLoopBodyPremise result inner
        targetAttempt targetMeaning targetReading retReading
      let targetAvailable : Nonempty
          (PositiveBody.recognizeRoot targetEnvironment result inner .prob
            (Code.loopBody targetAttempt)).Premise := ⟨targetPremise⟩
      let sourceSelected :=
        (PositiveBody.recognizeRoot environment result inner .prob
          (Code.loopBody attempt)).reconstruct sourcePremise
      let targetSelected :=
        (PositiveBody.recognizeRoot targetEnvironment result inner .prob
          (Code.loopBody targetAttempt)).reconstruct (Classical.choice targetAvailable)
      have sourceKernel : sourceSelected.leastKernel.kernel =
          Meaning.loopKernel result attemptMeaning :=
        PositiveBody.recognizeRoot_loopBody_kernel result inner innerFunctional
          attempt attemptMeaning attemptReading sourcePremise
      have targetKernel : targetSelected.leastKernel.kernel =
          Meaning.loopKernel result targetMeaning :=
        PositiveBody.recognizeRoot_loopBody_kernel result inner innerFunctional
          targetAttempt targetMeaning targetReading (Classical.choice targetAvailable)
      have targetReady : targetSelected.AlmostSure := by
        intro input
        have sourceReady := ready rfl (substitution.eval base measurable.pure input)
        change sourceSelected.leastKernel.kernel
          (substitution.eval base measurable.pure input) Set.univ = ENNReal.one at sourceReady
        change targetSelected.leastKernel.kernel input Set.univ = ENNReal.one
        rw [sourceKernel] at sourceReady
        rw [targetKernel]
        rw [Meaning.loopKernel_apply_congr result attemptMeaning targetMeaning
          (substitution.eval base measurable.pure input) input rfl]
        exact sourceReady
      simp only [Phrase.subst, Code.loopBody_subst]
      refine Or.inl ⟨targetAttempt, rfl, targetAvailable, (fun _ => targetReady), ?_⟩
      apply Kernel.ext
      intro input
      change meaning.kernel (substitution.eval base measurable.pure input) =
        targetSelected.leastKernel.kernel input
      rw [equal]
      change sourceSelected.leastKernel.kernel
        (substitution.eval base measurable.pure input) = _
      rw [sourceKernel, targetKernel]
      exact (Meaning.loopKernel_apply_congr result attemptMeaning targetMeaning
        (substitution.eval base measurable.pure input) input rfl).symm
  | _ => trivial

/-- Refusing every loop transports vacuously, so the loop-free graph does. -/
@[trust_claim] theorem Derivation.noLoop_substitutable : Derivation.InnerSubstitutable Derivation.noLoop := by
  intro _ _ _ _ _ _ _ derivation
  exact False.elim derivation

@[trust_claim] theorem Derivation.flat_substitutable : Derivation.InnerSubstitutable Derivation.flat := by
  intro _ _ _ code _ _ _ derivation target targetEnvironment substitution measurable
  exact Derivation.subst_at Derivation.noLoop Derivation.noLoop_substitutable
    Derivation.noLoop_functional code derivation
    targetEnvironment substitution measurable

/-- Every accepted source derivation transports through a measurable
substitution, with the kernel precomposed by the substitution's evaluation. -/
@[trust_claim] theorem Derivation.subst {source target : Ctx} {ty : Ty} {grade : Grade}
    {sourceEnvironment : FirstOrderContext source} {result : FirstOrder ty}
    {code : Code source grade ty} {meaning : Meaning sourceEnvironment result grade}
    (derivation : Derivation code meaning) (targetEnvironment : FirstOrderContext target)
    (substitution : RePPL.Ch.Substitution source target)
    (measurable : MeasurableSubstitution sourceEnvironment targetEnvironment substitution) :
    Derivation (code.subst substitution) (meaning.subst targetEnvironment substitution measurable) :=
  Derivation.subst_at Derivation.flat Derivation.flat_substitutable
    Derivation.flat_functional code derivation
    targetEnvironment substitution measurable

/-- A certified program read after a measurable substitution. -/
@[trust_claim] noncomputable def Interpretation.subst {source target : Ctx} {ty : Ty} {grade : Grade}
    {sourceEnvironment : FirstOrderContext source} {result : FirstOrder ty}
    {code : Code source grade ty} (interpretation : Interpretation sourceEnvironment result code)
    (targetEnvironment : FirstOrderContext target)
    (substitution : RePPL.Ch.Substitution source target)
    (measurable : MeasurableSubstitution sourceEnvironment targetEnvironment substitution) :
    Interpretation targetEnvironment result (code.subst substitution) :=
  ⟨interpretation.meaning.subst targetEnvironment substitution measurable,
    interpretation.derivation.subst targetEnvironment substitution measurable⟩

/-- The substituted program reads the source environment its substitution
evaluates to. -/
@[trust_claim] theorem Interpretation.subst_apply {source target : Ctx} {ty : Ty} {grade : Grade}
    {sourceEnvironment : FirstOrderContext source} {result : FirstOrder ty}
    {code : Code source grade ty} (interpretation : Interpretation sourceEnvironment result code)
    (targetEnvironment : FirstOrderContext target)
    (substitution : RePPL.Ch.Substitution source target)
    (measurable : MeasurableSubstitution sourceEnvironment targetEnvironment substitution)
    (input : Env base target) :
    (interpretation.subst targetEnvironment substitution measurable).meaning.kernel input =
      interpretation.meaning.kernel (substitution.eval base measurable.pure input) := rfl

end RePPL.Ch.Semantics
