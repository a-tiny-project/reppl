import RePPL.Ch.Syntax

/-! # A proved equality test on fold terms

`Phrase` has no decidable equality, because a `literal` holds a function. A
reader that must know a term is one of the library's own list functions tests
it with `sameFold`: a structural walk of two terms over every value constructor
but the general `literal` and `thunk`, where it answers `false`.
`sameFold_sound` proves that a `true` answer is an equality, so a reader's law
holds wherever the reader answers.
-/

set_option autoImplicit false

namespace RePPL.Ag.Elimination

open Ch

deriving instance DecidableEq for
  Ch.IntervalLiteral, Ch.NullaryOp, Ch.UnaryOp, Ch.BinaryOp

/-- Whether two terms are the same term, over every value constructor but the
general `literal` and `thunk`, which answer `false`, as does every code and
argument-list constructor. -/
def sameFold : {context : Ctx} → {judgment : Judgment} →
    Phrase context judgment → Phrase context judgment → Bool
  | _, _, .var boundVar, other =>
      match other with
      | .var otherVar => decide (boundVar = otherVar)
      | _ => false
  | _, _, .real value, other =>
      match other with
      | .real otherValue => decide (value = otherValue)
      | _ => false
  | _, _, .listNil, other =>
      match other with
      | .listNil => true
      | _ => false
  | _, _, .lam body, other =>
      match other with
      | .lam otherBody => sameFold body otherBody
      | _ => false
  | _, _, .pair first second, other =>
      match other with
      | .pair otherFirst otherSecond => sameFold first otherFirst && sameFold second otherSecond
      | _ => false
  | _, _, .bool value, other =>
      match other with
      | .bool otherValue => decide (value = otherValue)
      | _ => false
  | _, _, .nat value, other =>
      match other with
      | .nat otherValue => decide (value = otherValue)
      | _ => false
  | _, _, .nnrat value, other =>
      match other with
      | .nnrat otherValue => decide (value = otherValue)
      | _ => false
  | _, _, .positive value, other =>
      match other with
      | .positive otherValue => decide (value = otherValue)
      | _ => false
  | _, _, .nullary op, other =>
      match other with
      | .nullary otherOp => decide (op = otherOp)
      | _ => false
  | _, _, .ite condition onTrue onFalse, other =>
      match other with
      | .ite otherCondition otherTrue otherFalse =>
          sameFold condition otherCondition &&
            (sameFold onTrue otherTrue && sameFold onFalse otherFalse)
      | _ => false
  | _, _, .listCons head tail, other =>
      match other with
      | .listCons otherHead otherTail => sameFold head otherHead && sameFold tail otherTail
      | _ => false
  | _, _, .listView values, other =>
      match other with
      | .listView otherValues => sameFold values otherValues
      | _ => false
  | _, _, .unit, other =>
      match other with
      | .unit => true
      | _ => false
  | _, _, .inl child, other =>
      match other with
      | .inl otherChild => sameFold child otherChild
      | _ => false
  | _, _, .inr child, other =>
      match other with
      | .inr otherChild => sameFold child otherChild
      | _ => false
  | _, _, .unary (argument := argument) op child, other =>
      match other with
      | .unary (argument := otherArgument) otherOp otherChild =>
          if same : otherArgument = argument then
            decide (same ▸ otherOp = op) && sameFold child (same ▸ otherChild)
          else false
      | _ => false
  | _, _, .binary (left := left) (right := right) op first second, other =>
      match other with
      | .binary (left := otherLeft) (right := otherRight) otherOp otherFirst otherSecond =>
          if sameLeft : otherLeft = left then
            if sameRight : otherRight = right then
              decide (sameLeft ▸ sameRight ▸ otherOp = op) &&
                (sameFold first (sameLeft ▸ otherFirst) &&
                  sameFold second (sameRight ▸ otherSecond))
            else false
          else false
      | _ => false
  | _, _, .app (argument := argument) function value, other =>
      match other with
      | .app (argument := otherArgument) otherFunction otherValue =>
          if same : otherArgument = argument then
            sameFold function (same ▸ otherFunction) && sameFold value (same ▸ otherValue)
          else false
      | _ => false
  | _, _, .projectFirst (right := right) child, other =>
      match other with
      | .projectFirst (right := otherRight) otherChild =>
          if same : otherRight = right then sameFold child (same ▸ otherChild) else false
      | _ => false
  | _, _, .projectSecond (left := left) child, other =>
      match other with
      | .projectSecond (left := otherLeft) otherChild =>
          if same : otherLeft = left then sameFold child (same ▸ otherChild) else false
      | _ => false
  | _, _, .valueSumCases (left := left) (right := right) scrutinee onLeft onRight, other =>
      match other with
      | .valueSumCases (left := otherLeft) (right := otherRight) otherScrutinee otherOnLeft
          otherOnRight =>
          if sameLeft : otherLeft = left then
            if sameRight : otherRight = right then
              sameFold scrutinee (sameLeft ▸ sameRight ▸ otherScrutinee) &&
                (sameFold onLeft (sameLeft ▸ otherOnLeft) &&
                  sameFold onRight (sameRight ▸ otherOnRight))
            else false
          else false
      | _ => false
  | _, _, .listFold (element := element) step initial values, other =>
      match other with
      | .listFold (element := otherElement) otherStep otherInitial otherValues =>
          if same : otherElement = element then
            sameFold step (same ▸ otherStep) &&
              (sameFold initial otherInitial && sameFold values (same ▸ otherValues))
          else false
      | _ => false
  | _, _, .atom value, other =>
      match other with
      | .atom otherValue => decide (value = otherValue)
      | _ => false
  | _, _, .interval value, other =>
      match other with
      | .interval otherValue => decide (value = otherValue)
      | _ => false
  | _, _, .atomEq left right, other =>
      match other with
      | .atomEq otherLeft otherRight => sameFold left otherLeft && sameFold right otherRight
      | _ => false
  | _, _, .indexEq (shape := shape) left right, other =>
      match other with
      | .indexEq (shape := otherShape) otherLeft otherRight =>
          if same : otherShape = shape then
            sameFold left (same ▸ otherLeft) && sameFold right (same ▸ otherRight)
          else false
      | _ => false
  | _, _, .indexArith (m := m) op left right, other =>
      match other with
      | .indexArith (m := otherM) otherOp otherLeft otherRight =>
          if same : otherM = m then
            decide (otherOp = op) &&
              (sameFold left otherLeft && sameFold right (same ▸ otherRight))
          else false
      | _ => false
  | _, _, .reduce (shape := shape) op numeric child, other =>
      match other with
      | .reduce (shape := otherShape) otherOp otherNumeric otherChild =>
          if same : otherShape = shape then
            decide (otherOp = op) &&
              (decide (otherNumeric = numeric) && sameFold child (same ▸ otherChild))
          else false
      | _ => false
  | _, _, .tabulate body, other =>
      match other with
      | .tabulate otherBody => sameFold body otherBody
      | _ => false
  | _, _, .tensorIndex (shape := shape) tensor index, other =>
      match other with
      | .tensorIndex (shape := otherShape) otherTensor otherIndex =>
          if same : otherShape = shape then
            sameFold tensor (same ▸ otherTensor) && sameFold index (same ▸ otherIndex)
          else false
      | _ => false
  | _, _, .literal .., _ => false
  | _, _, .argsNil .., _ => false
  | _, _, .argsCons .., _ => false
  | _, _, .ret .., _ => false
  | _, _, .realFn .., _ => false
  | _, _, .prim .., _ => false
  | _, _, .lift .., _ => false
  | _, _, .bind .., _ => false
  | _, _, .score .., _ => false
  | _, _, .normalize .., _ => false
  | _, _, .sumCases .., _ => false
  | _, _, .superpose .., _ => false
  | _, _, .mem .., _ => false
  | _, _, .vmap .., _ => false
  | _, _, .thunk .., _ => false
  | _, _, .force .., _ => false
  | _, _, .recur .., _ => false

/-- A `true` answer is an equality. -/
theorem sameFold_sound : ∀ {context : Ctx} {judgment : Judgment}
    (term other : Phrase context judgment), sameFold term other = true → term = other := by
  intro context judgment term
  induction term with
  | var boundVar =>
      intro other answer
      cases other <;> simp only [sameFold, decide_eq_true_eq, Bool.false_eq_true] at answer
      cases answer
      rfl
  | real value =>
      intro other answer
      cases other <;> simp only [sameFold, decide_eq_true_eq, Bool.false_eq_true] at answer
      cases answer
      rfl
  | unit =>
      intro other answer
      cases other <;> simp only [sameFold, Bool.false_eq_true] at answer <;> rfl
  | listNil =>
      intro other answer
      cases other <;> simp only [sameFold, Bool.false_eq_true] at answer <;> rfl
  | lam body held =>
      intro other answer
      cases other <;> simp only [sameFold, Bool.false_eq_true] at answer
      cases held _ answer
      rfl
  | inl child held =>
      intro other answer
      cases other <;> simp only [sameFold, Bool.false_eq_true] at answer
      cases held _ answer
      rfl
  | inr child held =>
      intro other answer
      cases other <;> simp only [sameFold, Bool.false_eq_true] at answer
      cases held _ answer
      rfl
  | listView values held =>
      intro other answer
      cases other <;> simp only [sameFold, Bool.false_eq_true] at answer
      cases held _ answer
      rfl
  | nat value =>
      intro other answer
      cases other <;> simp only [sameFold, decide_eq_true_eq, Bool.false_eq_true] at answer
      cases answer
      rfl
  | nnrat value =>
      intro other answer
      cases other <;> simp only [sameFold, decide_eq_true_eq, Bool.false_eq_true] at answer
      cases answer
      rfl
  | positive value =>
      intro other answer
      cases other <;> simp only [sameFold, decide_eq_true_eq, Bool.false_eq_true] at answer
      cases answer
      rfl
  | nullary op =>
      intro other answer
      cases other <;> simp only [sameFold, decide_eq_true_eq, Bool.false_eq_true] at answer
      cases answer
      rfl
  | bool value =>
      intro other answer
      cases other <;> simp only [sameFold, decide_eq_true_eq, Bool.false_eq_true] at answer
      cases answer
      rfl
  | ite condition onTrue onFalse conditionHeld trueHeld falseHeld =>
      intro other answer
      cases other <;> simp only [sameFold, Bool.and_eq_true, Bool.false_eq_true] at answer
      cases conditionHeld _ answer.1
      cases trueHeld _ answer.2.1
      cases falseHeld _ answer.2.2
      rfl
  | pair first second firstHeld secondHeld =>
      intro other answer
      cases other <;> simp only [sameFold, Bool.and_eq_true, Bool.false_eq_true] at answer
      cases firstHeld _ answer.1
      cases secondHeld _ answer.2
      rfl
  | listCons head tail headHeld tailHeld =>
      intro other answer
      cases other <;> simp only [sameFold, Bool.and_eq_true, Bool.false_eq_true] at answer
      cases headHeld _ answer.1
      cases tailHeld _ answer.2
      rfl
  | app function value functionHeld valueHeld =>
      intro other answer
      cases other <;> simp only [sameFold, Bool.false_eq_true] at answer
      split at answer
      · rename_i same
        subst same
        simp only [Bool.and_eq_true] at answer
        cases functionHeld _ answer.1
        cases valueHeld _ answer.2
        rfl
      · exact absurd answer Bool.false_ne_true
  | projectFirst child held =>
      intro other answer
      cases other <;> simp only [sameFold, Bool.false_eq_true] at answer
      split at answer
      · rename_i same
        subst same
        cases held _ answer
        rfl
      · exact absurd answer Bool.false_ne_true
  | projectSecond child held =>
      intro other answer
      cases other <;> simp only [sameFold, Bool.false_eq_true] at answer
      split at answer
      · rename_i same
        subst same
        cases held _ answer
        rfl
      · exact absurd answer Bool.false_ne_true
  | unary op child held =>
      intro other answer
      cases other <;> simp only [sameFold, Bool.false_eq_true] at answer
      split at answer
      · rename_i same
        subst same
        simp only [Bool.and_eq_true, decide_eq_true_eq] at answer
        cases answer.1
        cases held _ answer.2
        rfl
      · exact absurd answer Bool.false_ne_true
  | binary op first second firstHeld secondHeld =>
      intro other answer
      cases other <;> simp only [sameFold, Bool.false_eq_true] at answer
      split at answer
      · rename_i sameLeft
        split at answer
        · rename_i sameRight
          subst sameLeft
          subst sameRight
          simp only [Bool.and_eq_true, decide_eq_true_eq] at answer
          cases answer.1
          cases firstHeld _ answer.2.1
          cases secondHeld _ answer.2.2
          rfl
        · exact absurd answer Bool.false_ne_true
      · exact absurd answer Bool.false_ne_true
  | valueSumCases scrutinee onLeft onRight scrutineeHeld leftHeld rightHeld =>
      intro other answer
      cases other <;> simp only [sameFold, Bool.false_eq_true] at answer
      split at answer
      · rename_i sameLeft
        split at answer
        · rename_i sameRight
          subst sameLeft
          subst sameRight
          simp only [Bool.and_eq_true] at answer
          cases scrutineeHeld _ answer.1
          cases leftHeld _ answer.2.1
          cases rightHeld _ answer.2.2
          rfl
        · exact absurd answer Bool.false_ne_true
      · exact absurd answer Bool.false_ne_true
  | listFold step initial values stepHeld initialHeld valuesHeld =>
      intro other answer
      cases other <;> simp only [sameFold, Bool.false_eq_true] at answer
      split at answer
      · rename_i same
        subst same
        simp only [Bool.and_eq_true] at answer
        cases stepHeld _ answer.1
        cases initialHeld _ answer.2.1
        cases valuesHeld _ answer.2.2
        rfl
      · exact absurd answer Bool.false_ne_true
  | atom value =>
      intro other answer
      cases other <;> simp only [sameFold, decide_eq_true_eq, Bool.false_eq_true] at answer
      cases answer
      rfl
  | interval value =>
      intro other answer
      cases other <;> simp only [sameFold, decide_eq_true_eq, Bool.false_eq_true] at answer
      cases answer
      rfl
  | atomEq left right leftHeld rightHeld =>
      intro other answer
      cases other <;> simp only [sameFold, Bool.and_eq_true, Bool.false_eq_true] at answer
      cases leftHeld _ answer.1
      cases rightHeld _ answer.2
      rfl
  | indexEq left right leftHeld rightHeld =>
      intro other answer
      cases other <;> simp only [sameFold, Bool.false_eq_true] at answer
      split at answer
      · rename_i same
        subst same
        simp only [Bool.and_eq_true] at answer
        cases leftHeld _ answer.1
        cases rightHeld _ answer.2
        rfl
      · exact absurd answer Bool.false_ne_true
  | indexArith op left right leftHeld rightHeld =>
      intro other answer
      cases other <;> simp only [sameFold, Bool.false_eq_true] at answer
      split at answer
      · rename_i same
        subst same
        simp only [Bool.and_eq_true, decide_eq_true_eq] at answer
        cases answer.1
        cases leftHeld _ answer.2.1
        cases rightHeld _ answer.2.2
        rfl
      · exact absurd answer Bool.false_ne_true
  | reduce op numeric child held =>
      intro other answer
      cases other <;> simp only [sameFold, Bool.false_eq_true] at answer
      split at answer
      · rename_i same
        subst same
        simp only [Bool.and_eq_true, decide_eq_true_eq] at answer
        cases answer.1
        cases answer.2.1
        cases held _ answer.2.2
        rfl
      · exact absurd answer Bool.false_ne_true
  | tabulate body held =>
      intro other answer
      cases other <;> simp only [sameFold, Bool.false_eq_true] at answer
      cases held _ answer
      rfl
  | tensorIndex tensor index tensorHeld indexHeld =>
      intro other answer
      cases other <;> simp only [sameFold, Bool.false_eq_true] at answer
      split at answer
      · rename_i same
        subst same
        simp only [Bool.and_eq_true] at answer
        cases tensorHeld _ answer.1
        cases indexHeld _ answer.2
        rfl
      · exact absurd answer Bool.false_ne_true
  | _ =>
      intro other answer
      simp only [sameFold, Bool.false_eq_true] at answer

end RePPL.Ag.Elimination
