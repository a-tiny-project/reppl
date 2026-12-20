module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Meaning.FirstOrder.Data
public import RePPL.Ch.Meaning.Space.Relation
public import RePPL.Ch.Meaning.Safe.Region
-- seal owner: proves `meaningOn_related` by walking `denoteOn`'s body.
import all RePPL.Ch.Meaning.Safe.Core
import all RePPL.Ch.Meaning.Safe.Meaning
meta import Trust.Claim

/-!
# Safe meanings and raw evaluation

A pure value's meaning on a region where it is safe relates to the raw
evaluator's value at every related environment (`meaningOn_related`). The proof
walks `denoteOn` itself: a case split reads the branch its scrutinee's tag
names at the payload beside the environment, and a conditional the branch its
condition selects. No other interpretation is read.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.Relation

open Probability Probability.QuasiBorel

/-- A pure value or argument tuple, safe on a region, means a point related to
the raw evaluator's value at every related environment. -/
@[trust_claim] theorem meaningOn_related {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase context judgment)
    (pure : Syntax.Core.Pure phrase) [notCode : Space.Values.NotCode judgment] :
    ∀ (region : Region context) (safe : Safe phrase region) (point : region.space.Carrier)
      (raw : Syntax.Core.Env Carrier.Base.base context),
      Space.Relation.EnvironmentsRelated context point.val raw →
        Space.Relation.JudgmentRelated judgment (meaningOn phrase region safe point) raw
          (phrase.eval Carrier.Base.base pure) := by
  induction phrase generalizing notCode with
  | var boundVar =>
      intro _ _ point raw related
      simp only [Space.Relation.JudgmentRelated, phrase_eval]
      exact Space.Relation.lookup_related boundVar point.val raw related
  | unit | argsNil =>
      intro _ _ _ _ _
      simp only [Space.Relation.JudgmentRelated, phrase_eval] <;> trivial
  | literal form value =>
      intro _ _ _ _ _
      simp only [Space.Relation.JudgmentRelated, phrase_eval]
      exact Space.Relation.literal_related form value
  | nullary op =>
      intro _ _ _ _ _
      simp only [Space.Relation.JudgmentRelated, phrase_eval]
      exact Space.Relation.nullaryValue_related op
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
      intro _ _ _ _ _
      trivial
  | thunk => nomatch pure
  | atomEq left right leftIH rightIH =>
      intro region safe point raw related
      simp only [Space.Relation.JudgmentRelated, phrase_eval]
      exact congr
        (congrArg Space.Atoms.atomEqual
          (leftIH (Syntax.Core.Pure.left pure) region safe.1 point raw related))
        (rightIH (Syntax.Core.Pure.right pure) region safe.2 point raw related)
  | indexEq left right leftIH rightIH =>
      intro region safe point raw related
      simp only [Space.Relation.JudgmentRelated, phrase_eval]
      exact congr
        (congrArg (Syntax.Type.Shape.indexEqual _)
          (leftIH (Syntax.Core.Pure.left pure) region safe.1 point raw related))
        (rightIH (Syntax.Core.Pure.right pure) region safe.2 point raw related)
  | indexArith op left right leftIH rightIH =>
      intro region safe point raw related
      simp only [Space.Relation.JudgmentRelated, phrase_eval]
      have leftEqual := leftIH (Syntax.Core.Pure.left pure) region safe.1 point raw related
      have rightEqual := rightIH (Syntax.Core.Pure.right pure) region safe.2 point raw related
      change Space.Relation.Related (Syntax.Core.Checked _)
        (op.eval (meaningOn left region safe.1 point) (meaningOn right region safe.2 point))
        (op.eval (left.eval Carrier.Base.base (Syntax.Core.Pure.left pure) raw)
          (right.eval Carrier.Base.base (Syntax.Core.Pure.right pure) raw))
      simp only [Space.Relation.JudgmentRelated, Space.Relation.Related] at leftEqual rightEqual
      rw [leftEqual, rightEqual]
      cases op <;> simp only [Syntax.Core.IndexArith.eval] <;> split <;> rfl
  | pair left right leftIH rightIH =>
      intro region safe point raw related
      simp only [Space.Relation.JudgmentRelated, phrase_eval]
      exact ⟨leftIH (Syntax.Core.Pure.left pure) region safe.1 point raw related,
        rightIH (Syntax.Core.Pure.right pure) region safe.2 point raw related⟩
  | roll child induction =>
      intro region safe point raw related
      simp only [Space.Relation.JudgmentRelated, phrase_eval]
      exact FirstOrder.Data.roll_related _ _
        (induction (Syntax.Core.Pure.right pure) region safe point raw related)
  | unroll child same induction =>
      intro region safe point raw related
      obtain ⟨rfl⟩ := same
      simp only [Space.Relation.JudgmentRelated, phrase_eval]
      exact FirstOrder.Data.unroll_related _ _
        (induction (Syntax.Core.Pure.right pure) region safe point raw related)
  | fold algebra tree same algebraIH treeIH =>
      intro region safe point raw related
      obtain ⟨rfl⟩ := same
      simp only [Space.Relation.JudgmentRelated, phrase_eval]
      exact FirstOrder.Data.fold_related _ _
        (algebraIH (Syntax.Core.Pure.left (Syntax.Core.Pure.right pure)) region safe.2 point raw
          related)
        (treeIH (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) region safe.1 point raw
          related)
  | argsCons first rest firstIH restIH =>
      intro region safe point raw related
      simp only [Space.Relation.JudgmentRelated, phrase_eval]
      exact ⟨firstIH (Syntax.Core.Pure.left pure) region safe.1 point raw related,
        restIH (Syntax.Core.Pure.right pure) region safe.2 point raw related⟩
  | projectFirst child induction =>
      intro region safe point raw related
      simp only [Space.Relation.JudgmentRelated, phrase_eval]
      exact (induction (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) region safe point raw
        related).1
  | projectSecond child induction =>
      intro region safe point raw related
      simp only [Space.Relation.JudgmentRelated, phrase_eval]
      exact (induction (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) region safe point raw
        related).2
  | inl child induction =>
      intro region safe point raw related
      simp only [Space.Relation.JudgmentRelated, phrase_eval]
      exact induction (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) region safe point raw
        related
  | inr child induction =>
      intro region safe point raw related
      simp only [Space.Relation.JudgmentRelated, phrase_eval]
      exact induction (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) region safe point raw
        related
  | valueSumCases scrutinee first second scrutineeIH firstIH secondIH =>
      intro region safe point raw related
      have agreement := scrutineeIH (Syntax.Core.Pure.left pure) region safe.1 point raw related
      simp only [Space.Relation.JudgmentRelated] at agreement ⊢
      simp only [phrase_eval]
      cases tagged : meaningOn scrutinee region safe.1 point with
      | inl payload =>
          have selected : meaningOn (Syntax.Core.Phrase.valueSumCases scrutinee first second) region
                safe point =
              meaningOn first _ safe.2.1 ⟨(payload, point.val), point.property, tagged⟩ :=
            Region.cases_left _ _ _ point tagged
          rw [tagged] at agreement
          cases rawCase : scrutinee.eval Carrier.Base.base (Syntax.Core.Pure.left pure) raw with
          | inr _ => rw [rawCase] at agreement; exact agreement.elim
          | inl rawPayload =>
              rw [rawCase] at agreement
              rw [selected]
              exact firstIH (Syntax.Core.Pure.left (Syntax.Core.Pure.right pure)) _ safe.2.1 _
                (rawPayload, raw) ⟨agreement, related⟩
      | inr payload =>
          have selected : meaningOn (Syntax.Core.Phrase.valueSumCases scrutinee first second) region
                safe point =
              meaningOn second _ safe.2.2 ⟨(payload, point.val), point.property, tagged⟩ :=
            Region.cases_right _ _ _ point tagged
          rw [tagged] at agreement
          cases rawCase : scrutinee.eval Carrier.Base.base (Syntax.Core.Pure.left pure) raw with
          | inl _ => rw [rawCase] at agreement; exact agreement.elim
          | inr rawPayload =>
              rw [rawCase] at agreement
              rw [selected]
              exact secondIH (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) _ safe.2.2 _
                (rawPayload, raw) ⟨agreement, related⟩
  | lam body induction =>
      intro region safe point raw related left right argumentRelated
      simp only [phrase_eval]
      exact induction (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) _ safe
        ⟨(left, point.val), point.property⟩ (right, raw) ⟨argumentRelated, related⟩
  | app function argument functionIH argumentIH =>
      intro region safe point raw related
      simp only [Space.Relation.JudgmentRelated, phrase_eval]
      exact functionIH (Syntax.Core.Pure.left pure) region safe.1 point raw related _ _
        (argumentIH (Syntax.Core.Pure.right pure) region safe.2 point raw related)
  | ite condition first second conditionIH firstIH secondIH =>
      intro region safe point raw related
      have equal : meaningOn condition region safe.1 point =
          condition.eval Carrier.Base.base (Syntax.Core.Pure.left pure) raw :=
        conditionIH (Syntax.Core.Pure.left pure) region safe.1 point raw related
      simp only [Space.Relation.JudgmentRelated, phrase_eval]
      cases holds : meaningOn condition region safe.1 point with
      | true =>
          have selected : meaningOn (Syntax.Core.Phrase.ite condition first second) region safe
                point = meaningOn first _ safe.2.1 ⟨point.val, point.property, holds⟩ :=
            Region.holds_true _ _ _ point holds
          rw [holds] at equal
          rw [selected, ← equal]
          exact firstIH (Syntax.Core.Pure.left (Syntax.Core.Pure.right pure)) _ safe.2.1 _ raw
            related
      | false =>
          have selected : meaningOn (Syntax.Core.Phrase.ite condition first second) region safe
                point =
              meaningOn second _ safe.2.2
                ⟨point.val, point.property,
                  fun holds' => Bool.false_ne_true (holds.symm.trans holds')⟩ :=
            Region.holds_false _ _ _ point holds
          rw [holds] at equal
          rw [selected, ← equal]
          exact secondIH (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) _ safe.2.2 _ raw
            related
  | binary op left right leftIH rightIH =>
      intro region safe point raw related
      simp only [Space.Relation.JudgmentRelated, phrase_eval]
      exact Space.Relation.binaryValue_related op _ _ _ _
        (leftIH (Syntax.Core.Pure.left pure) region safe.1 point raw related)
        (rightIH (Syntax.Core.Pure.right pure) region safe.2 point raw related)
  | unary op child childIH =>
      intro region safe point raw related
      simp only [Space.Relation.JudgmentRelated, phrase_eval]
      exact Space.Relation.unaryValue_related op _ _ (childIH pure region safe point raw related)
  | reduce op numeric child childIH =>
      intro region safe point raw related
      simp only [Space.Relation.JudgmentRelated, phrase_eval]
      cases numeric with
      | real d row =>
          exact congrArg (Carrier.Base.base.reduce op (.real d row))
            (funext (childIH pure region safe point raw related))
  | tabulate body induction =>
      intro region safe point raw related index
      simp only [phrase_eval]
      exact induction pure _ safe ⟨(index, point.val), point.property⟩ (index, raw) ⟨rfl, related⟩
  | tensorIndex tensor index tensorIH indexIH =>
      intro region safe point raw related
      simp only [Space.Relation.JudgmentRelated, phrase_eval]
      have equal : meaningOn index region safe.2 point =
          index.eval Carrier.Base.base (Syntax.Core.Pure.right pure) raw :=
        indexIH (Syntax.Core.Pure.right pure) region safe.2 point raw related
      have result := tensorIH (Syntax.Core.Pure.left pure) region safe.1 point raw related
        (index.eval Carrier.Base.base (Syntax.Core.Pure.right pure) raw)
      change Space.Relation.Related _ (meaningOn tensor region safe.1 point
        (meaningOn index region safe.2 point)) _
      rw [equal]
      exact result
  | dotGeneral spec numeric valid lhs rhs lhsIH rhsIH =>
      intro region safe point raw related
      simp only [Space.Relation.JudgmentRelated, phrase_eval]
      cases numeric with
      | real d row =>
          intro outIdx
          have lhsEq :
              (fun index => meaningOn lhs region safe.1 point index) =
                lhs.eval Carrier.Base.base (Syntax.Core.Pure.left pure) raw :=
            funext (lhsIH (Syntax.Core.Pure.left pure) region safe.1 point raw related)
          have rhsEq :
              (fun index => meaningOn rhs region safe.2 point index) =
                rhs.eval Carrier.Base.base (Syntax.Core.Pure.right pure) raw :=
            funext (rhsIH (Syntax.Core.Pure.right pure) region safe.2 point raw related)
          show Carrier.Base.base.dotGeneralAt spec valid.down d row
              (fun index => meaningOn lhs region safe.1 point index)
              (fun index => meaningOn rhs region safe.2 point index) outIdx =
            Carrier.Base.base.dotGeneralAt spec valid.down d row
              (lhs.eval Carrier.Base.base (Syntax.Core.Pure.left pure) raw)
              (rhs.eval Carrier.Base.base (Syntax.Core.Pure.right pure) raw) outIdx
          exact congrFun
            (congr (congrArg (Carrier.Base.base.dotGeneralAt spec valid.down d row) lhsEq) rhsEq)
            outIdx
  | scatterAdd numeric baseTensor indices updates baseIH indicesIH updatesIH =>
      intro region safe point raw related
      simp only [Space.Relation.JudgmentRelated, phrase_eval]
      cases numeric with
      | real d row =>
          intro position
          have baseEq :
              (fun index => meaningOn baseTensor region safe.1 point index) =
                baseTensor.eval Carrier.Base.base (Syntax.Core.Pure.left pure) raw :=
            funext (baseIH (Syntax.Core.Pure.left pure) region safe.1 point raw related)
          have indicesEq :
              (fun index => meaningOn indices region safe.2.1 point index) =
                indices.eval Carrier.Base.base (Syntax.Core.Pure.left (Syntax.Core.Pure.right pure)) raw :=
            funext (indicesIH (Syntax.Core.Pure.left (Syntax.Core.Pure.right pure)) region safe.2.1 point raw related)
          have updatesEq :
              (fun index => meaningOn updates region safe.2.2 point index) =
                updates.eval Carrier.Base.base (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) raw :=
            funext (updatesIH (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) region safe.2.2 point raw related)
          show Carrier.Base.base.scatterAddAt d row
              (fun index => meaningOn baseTensor region safe.1 point index)
              (fun index => meaningOn indices region safe.2.1 point index)
              (fun index => meaningOn updates region safe.2.2 point index) position =
            Carrier.Base.base.scatterAddAt d row
              (baseTensor.eval Carrier.Base.base (Syntax.Core.Pure.left pure) raw)
              (indices.eval Carrier.Base.base (Syntax.Core.Pure.left (Syntax.Core.Pure.right pure)) raw)
              (updates.eval Carrier.Base.base (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) raw) position
          exact congrFun
            (congr
              (congr (congrArg (Carrier.Base.base.scatterAddAt d row) baseEq) indicesEq)
              updatesEq)
            position

/-- A pure value or argument tuple, safe everywhere, means at every environment
a point related to the raw evaluator's value at every related environment. -/
@[trust_claim] theorem meaning_related {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) (pure : Syntax.Core.Pure phrase)
    [Space.Values.NotCode judgment] (safe : Safe phrase Measure.Set.univ)
    (point : (Space.Types.environment context).Carrier)
    (raw : Syntax.Core.Env Carrier.Base.base context)
    (related : Space.Relation.EnvironmentsRelated context point raw) :
    Space.Relation.JudgmentRelated judgment (Meaning.meaning phrase safe point) raw
      (phrase.eval Carrier.Base.base pure) :=
  meaningOn_related phrase pure _ safe ⟨point, trivial⟩ raw related

end RePPL.Ch.Meaning.Safe.Relation
