import RePPL.Ch.Finite.Sound.Value
import Trust.Claim

/-! # Trust without comparisons

A code environment trusts every function bound in it: each application, at
any represented argument, is the real one. `Cert.full` earns that trust for a
function of a finite argument by checking every key. A function of a real has
no keys to check, but a value that makes no comparison (`Phrase.comparisonFree`)
needs none: its evaluation over `base` never consults `Term.lt?`, every other
operation is a term's smart constructor whose denotation is the operation's,
and each lambda in it takes data, whose certificate does not matter.

`represents_trusted_of_comparisonFree` states it: at an environment represented
under trusted certificates, a comparison-free value is represented under the
trusted certificate of its type.
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite

open RePPL.Ch.Semantics
open Problib.Measure Problib.Real

/-- A variable of a trusted environment reads the trusted certificate. -/
theorem Var.cert_trusted : {context : Ctx} → {ty : Ty} → (boundVar : Var context ty) →
    Var.cert boundVar (EnvCert.trusted context) = Cert.trusted ty
  | _, _, .head => rfl
  | _, _, .tail boundVar => Var.cert_trusted boundVar

/-- Checked index arithmetic is a value of shared discrete carriers, so it
represents itself. -/
private theorem checked_trusted {extent : Nat} (value : (Checked extent).denote base) :
    Represents (Checked extent) value (Cert.trusted _) value := by
  rcases value with (value | value) | value <;> exact rfl

/-- A right fold of a trusted step over a list represented under trusted
certificates is represented under the trusted certificate. -/
theorem foldr_trusted {element result : Ty}
    (step : element.denote base → result.denote base → result.denote base)
    (realStep : element.denote Semantics.base → result.denote Semantics.base →
      result.denote Semantics.base)
    (stepRepresented : Represents (.arrow element (.arrow result result)) step
      (Cert.trusted _) realStep)
    (initial : result.denote base) (realInitial : result.denote Semantics.base)
    (initialRepresented : Represents result initial (Cert.trusted result) realInitial) :
    (values : List (element.denote base)) → (realValues : List (element.denote Semantics.base)) →
      ListRepresents (Represents element) (Cert.trusted element) values [] realValues →
      Represents result (values.foldr step initial) (Cert.trusted result)
        (realValues.foldr realStep realInitial)
  | [], [], _ => initialRepresented
  | [], _ :: _, listed => listed.elim
  | _ :: _, [], listed => listed.elim
  | value :: values, realValue :: realValues, listed =>
      stepRepresented value (Cert.trusted element) realValue listed.1 _ rfl
        (values.foldr step initial) (Cert.trusted result) (realValues.foldr realStep realInitial)
        (foldr_trusted step realStep stepRepresented initial realInitial initialRepresented
          values realValues listed.2)
        _ rfl

/-- A binary operation that makes no comparison decides at every pair of
operands. -/
theorem BinaryOp.decided_of_compares {left right result : Ty} (op : BinaryOp left right result)
    (plain : op.compares = false) {leftValue : left.denote base}
    {rightValue : right.denote base} : BinaryOp.decided op leftValue rightValue = true := by
  cases op <;> first | rfl | cases plain

/-- What trust gives at a judgment: a comparison-free value, at an environment
represented under trusted certificates, is represented under the trusted
certificate. Argument tuples and code claim nothing. -/
def TrustedAt {context : Ctx} : {judgment : Judgment} → Phrase context judgment → Prop
  | .val ty, phrase =>
      ∀ (pure : Pure phrase) (exact : Env base context) (real : Env Semantics.base context),
        EnvRepresents context exact (EnvCert.trusted context) real →
        phrase.comparisonFree = true →
        Represents ty (phrase.eval base pure exact) (Cert.trusted ty)
          (phrase.eval Semantics.base pure real)
  | .args _, _ => True
  | .code _ _, _ => True

/-- A comparison-free value is trusted: every function in it, at every
represented argument, is represented, whatever the argument's type. -/
theorem trustedAt {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    TrustedAt phrase := by
  induction phrase with
  | var boundVar =>
      intro _ exact real represented _
      have found := lookup_represents boundVar exact (EnvCert.trusted _) real represented
      rw [Var.cert_trusted] at found
      exact found
  | unit | bool | atom | nat | real => intro _ _ _ _ _; rfl
  | nnrat value => intro _ _ _ _ _; exact (NNTerm.denote_ofNNRat value).symm
  | positive | interval => intro _ _ _ _ _; exact Subtype.ext rfl
  | literal form value => intro _ _ _ _ _; exact literal_represents form.kind value _
  | nullary op => cases op; intro _ _ _ _ _; exact rfl
  | argsNil | argsCons => trivial
  | ret | realFn | prim | lift | bind | score | normalize | sumCases | superpose | mem | vmap
    | force | recur => trivial
  | thunk => intro pure; nomatch pure
  | atomEq left right leftIH rightIH =>
      intro pure exact real represented free
      simp only [Phrase.comparisonFree, Bool.and_eq_true] at free
      have leftEqual := leftIH (Pure.left pure) exact real represented free.1
      have rightEqual := rightIH (Pure.right pure) exact real represented free.2
      simp only [Represents, Phrase.eval] at leftEqual rightEqual ⊢
      rw [leftEqual, rightEqual]
  | indexEq left right leftIH rightIH =>
      intro pure exact real represented free
      simp only [Phrase.comparisonFree, Bool.and_eq_true] at free
      have leftEqual := leftIH (Pure.left pure) exact real represented free.1
      have rightEqual := rightIH (Pure.right pure) exact real represented free.2
      simp only [Represents, Phrase.eval] at leftEqual rightEqual ⊢
      rw [leftEqual, rightEqual]
  | indexArith op left right leftIH rightIH =>
      intro pure exact real represented free
      simp only [Phrase.comparisonFree, Bool.and_eq_true] at free
      have leftEqual := leftIH (Pure.left pure) exact real represented free.1
      have rightEqual := rightIH (Pure.right pure) exact real represented free.2
      simp only [Represents, Phrase.eval] at leftEqual rightEqual ⊢
      rw [leftEqual, rightEqual]
      exact checked_trusted _
  | pair left right leftIH rightIH =>
      intro pure exact real represented free
      simp only [Phrase.comparisonFree, Bool.and_eq_true] at free
      exact ⟨leftIH (Pure.left pure) exact real represented free.1,
        rightIH (Pure.right pure) exact real represented free.2⟩
  | projectFirst child induction =>
      intro pure exact real represented free
      simp only [Phrase.comparisonFree] at free
      exact (induction (Pure.right (Pure.right pure)) exact real represented free).1
  | projectSecond child induction =>
      intro pure exact real represented free
      simp only [Phrase.comparisonFree] at free
      exact (induction (Pure.right (Pure.right pure)) exact real represented free).2
  | inl child induction =>
      intro pure exact real represented free
      simp only [Phrase.comparisonFree] at free
      exact induction (Pure.right (Pure.right pure)) exact real represented free
  | inr child induction =>
      intro pure exact real represented free
      simp only [Phrase.comparisonFree] at free
      exact induction (Pure.right (Pure.right pure)) exact real represented free
  | valueSumCases scrutinee left right scrutineeIH leftIH rightIH =>
      intro pure exact real represented free
      simp only [Phrase.comparisonFree, Bool.and_eq_true] at free
      have agreement := scrutineeIH (Pure.left pure) exact real represented free.1.1
      simp only [Phrase.eval]
      revert agreement
      generalize scrutinee.eval base (Pure.left pure) exact = exactValue
      generalize scrutinee.eval Semantics.base (Pure.left pure) real = realValue
      intro agreement
      cases exactValue with
      | inl exactValue =>
          cases realValue with
          | inl realValue =>
              exact leftIH (Pure.left (Pure.right pure)) (exactValue, exact) (realValue, real)
                ⟨agreement, represented⟩ free.1.2
          | inr _ => exact agreement.elim
      | inr exactValue =>
          cases realValue with
          | inl _ => exact agreement.elim
          | inr realValue =>
              exact rightIH (Pure.right (Pure.right pure)) (exactValue, exact) (realValue, real)
                ⟨agreement, represented⟩ free.2
  | lam body induction =>
      intro pure exact real represented free
      simp only [Phrase.comparisonFree, Bool.and_eq_true, Bool.not_eq_true'] at free
      intro exactArgument argumentCert realArgument argumentRepresented resultCert found
      cases found
      exact induction (Pure.right (Pure.right pure)) (exactArgument, exact) (realArgument, real)
        ⟨represents_cert_irrelevant _ free.1 exactArgument argumentCert _ realArgument
          argumentRepresented, represented⟩ free.2
  | app function argument functionIH argumentIH =>
      intro pure exact real represented free
      simp only [Phrase.comparisonFree, Bool.and_eq_true] at free
      exact functionIH (Pure.left pure) exact real represented free.1 _ _ _
        (argumentIH (Pure.right pure) exact real represented free.2) _ rfl
  | ite condition left right conditionIH leftIH rightIH =>
      intro pure exact real represented free
      simp only [Phrase.comparisonFree, Bool.and_eq_true] at free
      have equal : condition.eval base (Pure.left pure) exact =
          condition.eval Semantics.base (Pure.left pure) real :=
        conditionIH (Pure.left pure) exact real represented free.1.1
      simp only [Phrase.eval]
      rw [← equal]
      cases condition.eval base (Pure.left pure) exact
      · exact rightIH (Pure.right (Pure.right pure)) exact real represented free.2
      · exact leftIH (Pure.left (Pure.right pure)) exact real represented free.1.2
  | binary op left right leftIH rightIH =>
      intro pure exact real represented free
      simp only [Phrase.comparisonFree, Bool.and_eq_true, Bool.not_eq_true'] at free
      show Represents _ (op.eval base (left.eval base (Pure.left pure) exact)
          (right.eval base (Pure.right pure) exact)) _
        (op.eval Semantics.base (left.eval Semantics.base (Pure.left pure) real)
          (right.eval Semantics.base (Pure.right pure) real))
      exact BinaryOp.represents op _
        (leftIH (Pure.left pure) exact real represented free.1.2)
        (rightIH (Pure.right pure) exact real represented free.2)
        (BinaryOp.decided_of_compares op free.1.1)
  | unary op child childIH =>
      intro pure exact real represented free
      simp only [Phrase.comparisonFree, Bool.and_eq_true, Bool.not_eq_true'] at free
      show Represents _ (op.eval base (child.eval base pure exact)) _
        (op.eval Semantics.base (child.eval Semantics.base pure real))
      exact UnaryOp.represents op _ (childIH pure exact real represented free.2)
        (UnaryOp.decided_of_compares op free.1)
  | reduce op numeric tensor tensorIH =>
      intro pure exact real represented free
      simp only [Phrase.comparisonFree, Bool.and_eq_true, Bool.not_eq_true'] at free
      have entries := tensorIH pure exact real represented free.2
      have plain := free.1
      show Represents _ (base.reduce op numeric (tensor.eval base pure exact)) _
        (Semantics.base.reduce op numeric (tensor.eval Semantics.base pure real))
      generalize tensor.eval base pure exact = values at entries ⊢
      generalize tensor.eval Semantics.base pure real = realValues at entries ⊢
      clear tensorIH free
      have decided : reduceDecided op numeric values = true := by
        cases op with
        | max | min => cases plain
        | sum | prod => cases numeric <;> rfl
      cases numeric with
      | real =>
          have equal : realValues = fun index => (values index).denote :=
            funext fun index => entries index
          subst equal
          exact realReduce_represents op values decided
      | nnreal =>
          have equal : realValues = fun index => (values index).denote :=
            funext fun index => entries index
          subst equal
          exact nnrealReduce_represents op values decided
  | tabulate body induction =>
      intro pure exact real represented free
      simp only [Phrase.comparisonFree] at free
      intro index
      exact induction pure (index, exact) (index, real) ⟨rfl, represented⟩ free
  | tensorIndex tensor index tensorIH indexIH =>
      intro pure exact real represented free
      simp only [Phrase.comparisonFree, Bool.and_eq_true] at free
      have equal := indexIH (Pure.right pure) exact real represented free.2
      have entries := tensorIH (Pure.left pure) exact real represented free.1
      simp only [Represents, Phrase.eval] at equal ⊢
      rw [← equal]
      exact entries _
  | listNil => intro _ _ _ _ _; trivial
  | listCons head tail headIH tailIH =>
      intro pure exact real represented free
      simp only [Phrase.comparisonFree, Bool.and_eq_true] at free
      exact ⟨headIH (Pure.left pure) exact real represented free.1,
        tailIH (Pure.right pure) exact real represented free.2⟩
  | listView child induction =>
      intro pure exact real represented free
      simp only [Phrase.comparisonFree] at free
      have listed := induction pure exact real represented free
      simp only [Phrase.eval]
      revert listed
      generalize child.eval base pure exact = values
      generalize child.eval Semantics.base pure real = realValues
      intro listed
      cases values with
      | nil =>
          cases realValues with
          | nil => exact rfl
          | cons _ _ => exact listed.elim
      | cons head tail =>
          cases realValues with
          | nil => exact listed.elim
          | cons realHead realTail => exact listed
  | listFold step initial values stepIH initialIH valuesIH =>
      intro pure exact real represented free
      simp only [Phrase.comparisonFree, Bool.and_eq_true] at free
      show Represents _ ((values.eval base (Pure.right (Pure.right pure)) exact).foldr
          (step.eval base (Pure.left pure) exact)
          (initial.eval base (Pure.left (Pure.right pure)) exact)) _ _
      exact foldr_trusted _ _ (stepIH (Pure.left pure) exact real represented free.1.1)
        _ _ (initialIH (Pure.left (Pure.right pure)) exact real represented free.1.2)
        _ _ (valuesIH (Pure.right (Pure.right pure)) exact real represented free.2)

/-- A comparison-free value, at an environment represented under trusted
certificates, is represented under the trusted certificate of its type. -/
@[trust_claim] theorem represents_trusted_of_comparisonFree {context : Ctx} {ty : Ty}
    (value : Phrase context (.val ty)) (pure : Pure value) (free : value.comparisonFree = true)
    (exact : Env base context) (real : Env Semantics.base context)
    (represented : EnvRepresents context exact (EnvCert.trusted context) real) :
    Represents ty (value.eval base pure exact) (Cert.trusted ty)
      (value.eval Semantics.base pure real) :=
  trustedAt value pure exact real represented free

end RePPL.Ch.Finite
