module
import RePPL.Ch.Syntax.Type.WalkSimp
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Exact.Representation.Value
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Exact.Representation.Free

open RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Space RePPL.Ch.Syntax RePPL.Ch.Syntax.FirstOrderDecision
open RePPL.Ch.Syntax.FirstOrder hiding index tensor
open Probability.Measure Probability.Real

private theorem checked_trusted {extent : Nat} (value : (Core.Checked extent).denote Core.base) :
    Represents (Core.Checked extent) value (Check.Certificate.Cert.trusted _) value := by
  rcases value with (value | value) | value <;> exact rfl

def TrustedAt {context : Core.Ctx} :
    {judgment : Core.Judgment} → Core.Phrase context judgment → Prop
  | .val ty, phrase =>
      ∀ (pure : Core.Pure phrase) (exact : Core.Env Core.base context)
        (real : Core.Env base context),
        EnvRepresents context exact (Check.EnvCert.trusted context) real →
          phrase.comparisonFree = true →
          Represents ty (phrase.eval Core.base pure exact) (Check.Certificate.Cert.trusted ty)
            (phrase.eval base pure real)
  | .args _, _ => True
  | .code _ _, _ => True

theorem trustedAt {context : Core.Ctx} {judgment : Core.Judgment}
    (phrase : Core.Phrase context judgment) : TrustedAt phrase := by
  induction phrase with
  | var boundVar =>
      intro _ exact real represented _
      have found := lookup_represents boundVar exact (Check.EnvCert.trusted _) real represented
      rw [Check.Var.cert_trusted] at found
      simp only [phrase_eval]
      exact found
  | unit => intro _ _ _ _ _; simp only [phrase_eval]; rfl
  | literal form value =>
      intro _ _ _ _ _
      simp only [phrase_eval]
      exact Value.literal_represents form value _
  | nullary op =>
      cases op with
      | pi => intro _ _ _ _ _; simp only [phrase_eval] <;> exact rfl
      | positions shape =>
          intro _ _ _ _ _
          simp only [phrase_eval]
          exact Value.positions_represents shape _ _
  | argsNil | argsCons => trivial
  | ret
  | prim
  | lift
  | bind
  | score
  | sumCases
  | superpose
  | mem
  | memRec
  | vmap
  | force
  | promote
  | fail
  | fix
  | rankFix
  | foldM
  | normalizeTotal =>
      trivial
  | thunk => intro pure; nomatch pure
  | atomEq left right leftIH rightIH =>
      intro pure exact real represented free
      simp only [phrase_walk, Bool.and_eq_true] at free
      have leftEqual := leftIH (Core.Pure.left pure) exact real represented free.1
      have rightEqual := rightIH (Core.Pure.right pure) exact real represented free.2
      simp only [Represents, phrase_eval] at leftEqual rightEqual ⊢
      rw [leftEqual, rightEqual]
  | indexEq left right leftIH rightIH =>
      intro pure exact real represented free
      simp only [phrase_walk, Bool.and_eq_true] at free
      have leftEqual := leftIH (Core.Pure.left pure) exact real represented free.1
      have rightEqual := rightIH (Core.Pure.right pure) exact real represented free.2
      simp only [Represents, phrase_eval] at leftEqual rightEqual ⊢
      rw [leftEqual, rightEqual]
  | indexArith op left right leftIH rightIH =>
      intro pure exact real represented free
      simp only [phrase_walk, Bool.and_eq_true] at free
      have leftEqual := leftIH (Core.Pure.left pure) exact real represented free.1
      have rightEqual := rightIH (Core.Pure.right pure) exact real represented free.2
      simp only [Represents, phrase_eval] at leftEqual rightEqual ⊢
      rw [leftEqual, rightEqual]
      exact checked_trusted _
  | pair left right leftIH rightIH =>
      intro pure exact real represented free
      simp only [phrase_walk, Bool.and_eq_true] at free
      simp only [phrase_eval]
      exact ⟨leftIH (Core.Pure.left pure) exact real represented free.1,
        rightIH (Core.Pure.right pure) exact real represented free.2⟩
  | projectFirst child induction =>
      intro pure exact real represented free
      simp only [phrase_walk] at free
      simp only [phrase_eval]
      exact (induction (Core.Pure.right (Core.Pure.right pure)) exact real represented free).1
  | projectSecond child induction =>
      intro pure exact real represented free
      simp only [phrase_walk] at free
      simp only [phrase_eval]
      exact (induction (Core.Pure.right (Core.Pure.right pure)) exact real represented free).2
  | inl child induction =>
      intro pure exact real represented free
      simp only [phrase_walk] at free
      simp only [phrase_eval]
      exact induction (Core.Pure.right (Core.Pure.right pure)) exact real represented free
  | inr child induction =>
      intro pure exact real represented free
      simp only [phrase_walk] at free
      simp only [phrase_eval]
      exact induction (Core.Pure.right (Core.Pure.right pure)) exact real represented free
  | valueSumCases scrutinee left right scrutineeIH leftIH rightIH =>
      intro pure exact real represented free
      simp only [phrase_walk, Bool.and_eq_true] at free
      have agreement := scrutineeIH (Core.Pure.left pure) exact real represented free.1.1
      simp only [phrase_eval]
      revert agreement
      generalize scrutinee.eval Core.base (Core.Pure.left pure) exact = exactValue
      generalize scrutinee.eval base (Core.Pure.left pure) real = realValue
      intro agreement
      cases exactValue with
      | inl exactValue =>
          cases realValue with
          | inl realValue =>
              exact leftIH (Core.Pure.left (Core.Pure.right pure)) (exactValue, exact)
                (realValue, real) ⟨agreement, represented⟩ free.1.2
          | inr _ => exact agreement.elim
      | inr exactValue =>
          cases realValue with
          | inl _ => exact agreement.elim
          | inr realValue =>
              exact rightIH (Core.Pure.right (Core.Pure.right pure)) (exactValue, exact)
                (realValue, real) ⟨agreement, represented⟩ free.2
  | lam body induction =>
      intro pure exact real represented free
      simp only [phrase_walk, Bool.and_eq_true, Bool.not_eq_true'] at free
      intro exactArgument argumentCert realArgument argumentRepresented resultCert found
      cases found
      simp only [phrase_eval]
      exact induction (Core.Pure.right (Core.Pure.right pure)) (exactArgument, exact)
        (realArgument, real)
        ⟨represents_cert_irrelevant _ free.1 exactArgument argumentCert _ realArgument
            argumentRepresented,
          represented⟩
        free.2
  | app function argument functionIH argumentIH =>
      intro pure exact real represented free
      simp only [phrase_walk, Bool.and_eq_true] at free
      simp only [phrase_eval]
      exact functionIH (Core.Pure.left pure) exact real represented free.1 _ _ _
        (argumentIH (Core.Pure.right pure) exact real represented free.2) _ rfl
  | ite condition left right conditionIH leftIH rightIH =>
      intro pure exact real represented free
      simp only [phrase_walk, Bool.and_eq_true] at free
      have equal : condition.eval Core.base (Core.Pure.left pure) exact =
          condition.eval base (Core.Pure.left pure) real :=
        conditionIH (Core.Pure.left pure) exact real represented free.1.1
      simp only [phrase_eval]
      rw [← equal]
      cases condition.eval Core.base (Core.Pure.left pure) exact
      · exact rightIH (Core.Pure.right (Core.Pure.right pure)) exact real represented free.2
      · exact leftIH (Core.Pure.left (Core.Pure.right pure)) exact real represented free.1.2
  | binary op left right leftIH rightIH =>
      intro pure exact real represented free
      simp only [phrase_walk, Bool.and_eq_true, Bool.not_eq_true'] at free
      simp only [phrase_eval]
      show Represents _
        (op.eval Core.base (left.eval Core.base (Core.Pure.left pure) exact)
          (right.eval Core.base (Core.Pure.right pure) exact))
        _
        (op.eval base (left.eval base (Core.Pure.left pure) real)
          (right.eval base (Core.Pure.right pure) real))
      exact Value.BinaryOp.represents op _
        (leftIH (Core.Pure.left pure) exact real represented free.1.2)
        (rightIH (Core.Pure.right pure) exact real represented free.2)
        (Check.BinaryOp.decided_of_compares op free.1.1)
  | unary op child childIH =>
      intro pure exact real represented free
      simp only [phrase_walk, Bool.and_eq_true, Bool.not_eq_true'] at free
      simp only [phrase_eval]
      show Represents _ (op.eval Core.base (child.eval Core.base pure exact)) _
        (op.eval base (child.eval base pure real))
      exact Value.UnaryOp.represents op _ (childIH pure exact real represented free.2)
        (Check.UnaryOp.decided_of_compares op free.1)
  | reduce op numeric tensor tensorIH =>
      intro pure exact real represented free
      simp only [phrase_walk, Bool.and_eq_true, Bool.not_eq_true'] at free
      have entries := tensorIH pure exact real represented free.2
      have plain := free.1
      simp only [phrase_eval]
      show Represents _ (Core.base.reduce op numeric (tensor.eval Core.base pure exact)) _
        (base.reduce op numeric (tensor.eval base pure real))
      generalize tensor.eval Core.base pure exact = values at entries ⊢
      generalize tensor.eval base pure real = realValues at entries ⊢
      clear tensorIH free
      have decided : Check.reduceDecided op numeric values = true := by
        cases op with
        | max | min => cases plain
        | sum | prod => cases numeric <;> rfl
      cases numeric with
      | real d row =>
          have equal : realValues =
              fun index => ⟨(values index).val.denote, (values index).property⟩ :=
            funext fun index => entries index
          subst equal
          exact Value.realReduce_represents op d row values decided
  | tabulate body induction =>
      intro pure exact real represented free
      simp only [phrase_walk] at free
      intro index
      simp only [phrase_eval]
      exact induction pure (index, exact) (index, real) ⟨rfl, represented⟩ free
  | tensorIndex tensor index tensorIH indexIH =>
      intro pure exact real represented free
      simp only [phrase_walk, Bool.and_eq_true] at free
      have equal := indexIH (Core.Pure.right pure) exact real represented free.2
      have entries := tensorIH (Core.Pure.left pure) exact real represented free.1
      simp only [Represents, phrase_eval] at equal ⊢
      rw [← equal]
      simpa only [Represents, Check.Certificate.Cert.trusted, Check.Certificate.spec, ty_walk,
        Check.Certificate.algebra, Check.Certificate.Spec.tensor] using entries
        (Core.Phrase.eval Core.base index (Core.Pure.right pure) exact)
  | dotGeneral spec numeric valid lhs rhs lhsIH rhsIH =>
      intro pure exact real represented free
      simp only [phrase_walk, Bool.and_eq_true] at free
      have lhsRep := lhsIH (Core.Pure.left pure) exact real represented free.1
      have rhsRep := rhsIH (Core.Pure.right pure) exact real represented free.2
      simp only [phrase_eval]
      cases numeric with
      | real d row =>
          intro outIdx
          have lhsEq : lhs.eval base (Core.Pure.left pure) real =
              fun index =>
                ⟨(lhs.eval Core.base (Core.Pure.left pure) exact index).val.denote,
                  (lhs.eval Core.base (Core.Pure.left pure) exact index).property⟩ :=
            funext fun index => lhsRep index
          have rhsEq : rhs.eval base (Core.Pure.right pure) real =
              fun index =>
                ⟨(rhs.eval Core.base (Core.Pure.right pure) exact index).val.denote,
                  (rhs.eval Core.base (Core.Pure.right pure) exact index).property⟩ :=
            funext fun index => rhsRep index
          change base.dotGeneralAt spec valid.down d row
              (lhs.eval base (Core.Pure.left pure) real)
              (rhs.eval base (Core.Pure.right pure) real) outIdx = _
          rw [lhsEq, rhsEq]
          exact Value.realDotGeneral_represents spec valid.down d row _ _ outIdx
  | scatterAdd numeric baseTensor indices updates baseIH indicesIH updatesIH =>
      intro pure exact real represented free
      simp only [phrase_walk, Bool.and_eq_true] at free
      have baseRep := baseIH (Core.Pure.left pure) exact real represented free.1.1
      have indicesRep :=
        indicesIH (Core.Pure.left (Core.Pure.right pure)) exact real represented free.1.2
      have updatesRep :=
        updatesIH (Core.Pure.right (Core.Pure.right pure)) exact real represented free.2
      simp only [phrase_eval]
      cases numeric with
      | real d row =>
          intro position
          have baseEq : baseTensor.eval base (Core.Pure.left pure) real =
              fun index =>
                ⟨(baseTensor.eval Core.base (Core.Pure.left pure) exact index).val.denote,
                  (baseTensor.eval Core.base (Core.Pure.left pure) exact index).property⟩ :=
            funext fun index => baseRep index
          have indicesEq : indices.eval base (Core.Pure.left (Core.Pure.right pure)) real =
              indices.eval Core.base (Core.Pure.left (Core.Pure.right pure)) exact :=
            funext fun index => (indicesRep index).symm
          have updatesEq : updates.eval base (Core.Pure.right (Core.Pure.right pure)) real =
              fun index =>
                ⟨(updates.eval Core.base (Core.Pure.right (Core.Pure.right pure)) exact index).val.denote,
                  (updates.eval Core.base (Core.Pure.right (Core.Pure.right pure)) exact index).property⟩ :=
            funext fun index => updatesRep index
          change base.scatterAddAt d row
              (baseTensor.eval base (Core.Pure.left pure) real)
              (indices.eval base (Core.Pure.left (Core.Pure.right pure)) real)
              (updates.eval base (Core.Pure.right (Core.Pure.right pure)) real) position = _
          rw [baseEq, indicesEq, updatesEq]
          exact Value.realScatterAdd_represents d row _ _ _ position
  | roll child induction =>
      intro pure exact real represented free
      have free : child.comparisonFree = true := free
      simp only [phrase_eval]
      exact Check.Certificate.Cert.roll_represents_trusted _ _ _ _
        (induction (Core.Pure.right pure) exact real represented free)
  | unroll child same induction =>
      rcases same with ⟨rfl⟩
      intro pure exact real represented free
      have free : child.comparisonFree = true := free
      simp only [phrase_eval]
      exact Check.Certificate.Cert.unroll_represents_trusted _ _ _ _
        (induction (Core.Pure.right pure) exact real represented free)
  | fold algebra tree same algebraIH treeIH =>
      rcases same with ⟨rfl⟩
      intro pure exact real represented free
      have free : (algebra.comparisonFree && tree.comparisonFree) = true := free
      have free := Bool.and_eq_true_iff.mp free
      simp only [phrase_eval]
      exact Check.Certificate.Cert.fold_represents_trusted _ _ _ _
        (algebraIH (Core.Pure.left (Core.Pure.right pure)) exact real represented free.1) _ _
        (treeIH (Core.Pure.right (Core.Pure.right pure)) exact real represented free.2)

@[trust_claim] theorem represents_trusted_of_comparisonFree {context : Core.Ctx} {ty : Type.Ty}
    (value : Core.Phrase context (.val ty)) (pure : Core.Pure value)
    (free : value.comparisonFree = true) (exact : Core.Env Core.base context)
    (real : Core.Env base context)
    (represented : EnvRepresents context exact (Check.EnvCert.trusted context) real) :
    Represents ty (value.eval Core.base pure exact) (Check.Certificate.Cert.trusted ty)
      (value.eval base pure real) :=
  trustedAt value pure exact real represented free

end RePPL.Ch.Exact.Representation.Free
