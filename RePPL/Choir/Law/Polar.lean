module
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Ch.Surface
public import RePPL.Choir.Law.Lowerable
public import RePPL.Choir.Binary64.Polar
meta import Trust.Claim
public import RePPL.Ch.Syntax.Walk
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law.Polar

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Walk.Step RePPL.Ch.Syntax.Type.Domain RePPL.Ch.Syntax.Type

/-- The actual typed source draw, including the binder whose payload is
embedded into the real line. This is a proof view, not an alternate sampler. -/
inductive UniformRealView : {context : Ctx} → {judgment : Judgment} →
    Phrase context judgment → Prop where
  | draw {context : Ctx} : UniformRealView
      (context := context)
      (.bind (.prim .uniform .argsNil) (.ret (.unary (.widen (d := .unitInterval) (e := .all) rfl) (.var .head))))

private theorem isSub_spec {left right result : Ty} {op : BinaryOp left right result}
    (found : Lower.Fragment.IsSub op = true) :
    ∃ (_ : left = .real .all) (_ : right = .real .all) (_ : result = .real .all),
      HEq op BinaryOp.sub := by
  unfold Lower.Fragment.IsSub at found
  split at found
  next same =>
    obtain ⟨rfl, rfl, rfl⟩ := same
    exact ⟨rfl, rfl, rfl, heq_of_eq (of_decide_eq_true found)⟩
  next => cases found

private theorem isLog_spec {argument result : Ty} {op : UnaryOp argument result}
    (found : Lower.Fragment.IsLog op = true) :
    ∃ (_ : argument = .real .positive) (_ : result = .real .all), HEq op UnaryOp.log := by
  unfold Lower.Fragment.IsLog at found
  split at found
  next same =>
    obtain ⟨rfl, rfl⟩ := same
    exact ⟨rfl, rfl, heq_of_eq (of_decide_eq_true found)⟩
  next => cases found

private theorem classifiesAs_spec {domain : Domain} {argument result : Ty}
    {op : UnaryOp argument result} (found : Lower.Fragment.ClassifiesAs domain op = true) :
    ∃ (_ : argument = .real .all) (_ : result = .sum .unit (.real domain)),
      HEq op (UnaryOp.classify domain) := by
  unfold Lower.Fragment.ClassifiesAs at found
  split at found
  next same =>
    obtain ⟨rfl, rfl⟩ := same
    exact ⟨rfl, rfl, heq_of_eq (of_decide_eq_true found)⟩
  next => cases found

@[trust_claim] theorem drawReal_view {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment)
    (found : Lower.Fragment.PolarCertificate.drawReal phrase = true) : UniformRealView phrase := by
  cases phrase with
  | bind source body =>
      obtain ⟨sourceFound, bodyFound⟩ := Bool.and_eq_true_iff.mp found
      cases source with
      | prim primitive arguments =>
          cases primitive with
          | uniform =>
              cases arguments
              cases body with
              | ret value =>
                  cases value with
                  | unary op argument =>
                      cases op with
                      | widen le =>
                          simp only [Lower.Fragment.PolarCertificate.returnedRealHead_ret,
                            Lower.Fragment.PolarCertificate.intervalRealAt_widen, Bool.and_eq_true,
                            decide_eq_true_eq] at bodyFound
                          obtain ⟨⟨rfl, rfl⟩, atHead⟩ := bodyFound
                          have same : argument = Phrase.var Var.head :=
                            eq_of_heq (Lower.Fragment.isVarAt_eq argument Var.head atHead).2
                          subst argument
                          exact .draw
                      | _ => cases bodyFound
                  | _ => cases bodyFound
              | _ => cases bodyFound
          | _ => cases sourceFound
      | _ => cases sourceFound
  | _ => cases found

private theorem realLiteral_eq {context : Ctx} (phrase : Val context (.real .all)) {value : Rat}
    (found : Lower.Fragment.realLiteral? phrase = some value) :
    phrase = .rat .all ⟨value, rfl⟩ := by
  cases phrase with
  | literal form literal =>
      cases form
      simp only [Lower.Fragment.realLiteral?_real, ↓reduceIte, Option.some.injEq] at found
      obtain ⟨literal, holds⟩ := literal
      subst found
      rfl
  | _ => cases found

/-- A successful position test recovers the exact source coordinate. -/
@[trust_claim] theorem doubledAt_eq {context : Ctx} (boundVar : Var context (.real .all))
    (phrase : Val context (.real .all))
    (found : Lower.Fragment.PolarCertificate.doubledAt (Lower.Fragment.varIndex boundVar) phrase =
      true) :
    phrase = .binary (.mul (d := .all) (e := .all) rfl) ((.rat .all ⟨2, rfl⟩)) (.var boundVar) := by
  cases phrase with
  | binary op first second =>
      cases op with
      | mul row =>
          simp only [Lower.Fragment.PolarCertificate.doubledAt_mul,
            Lower.Fragment.PolarCertificate.AllReal, Bool.and_eq_true, decide_eq_true_eq] at found
          obtain ⟨⟨⟨⟨rfl, rfl⟩, -⟩, literal⟩, atVariable⟩ := found
          have firstSame := realLiteral_eq first (beq_iff_eq.mp literal)
          have secondSame : second = Phrase.var boundVar :=
            eq_of_heq (Lower.Fragment.isVarAt_eq second boundVar atVariable).2
          subst first
          subst second
          rfl
      | _ => cases found
  | _ => cases found

@[trust_claim] theorem centeredAt_eq {context : Ctx} (boundVar : Var context (.real .all))
    (phrase : Val context (.real .all))
    (found : Lower.Fragment.PolarCertificate.centeredAt (Lower.Fragment.varIndex boundVar) phrase =
      true) :
    phrase =
      .binary .sub
        (.binary (.mul (d := .all) (e := .all) rfl) ((.rat .all ⟨2, rfl⟩)) (.var boundVar))
        ((.rat .all ⟨1, rfl⟩)) := by
  cases phrase with
  | binary op first second =>
      have ⟨isSub, doubled, literal⟩ : Lower.Fragment.IsSub op = true ∧
          Lower.Fragment.PolarCertificate.doubledAt (Lower.Fragment.varIndex boundVar) first =
            true ∧
          (Lower.Fragment.realLiteral? second == some 1) = true := by
        simpa only [Lower.Fragment.PolarCertificate.centeredAt_binary, Bool.and_eq_true,
          and_assoc] using found
      obtain ⟨rfl, rfl, -, same⟩ := isSub_spec isSub
      obtain rfl := eq_of_heq same
      have firstSame := doubledAt_eq boundVar first doubled
      have secondSame := realLiteral_eq second (beq_iff_eq.mp literal)
      subst first
      subst second
      rfl
  | _ => cases found

@[trust_claim] theorem squaredAt_eq {context : Ctx} (boundVar : Var context (.real .all))
    (phrase : Val context (.real .all))
    (found : Lower.Fragment.PolarCertificate.squaredAt (Lower.Fragment.varIndex boundVar) phrase =
      true) :
    phrase = .binary (.mul (d := .all) (e := .all) rfl) (.var boundVar) (.var boundVar) := by
  cases phrase with
  | binary op first second =>
      cases op with
      | mul row =>
          simp only [Lower.Fragment.PolarCertificate.squaredAt_mul,
            Lower.Fragment.PolarCertificate.AllReal, Bool.and_eq_true, decide_eq_true_eq] at found
          obtain ⟨⟨⟨⟨rfl, rfl⟩, -⟩, atFirst⟩, atSecond⟩ := found
          have firstSame : first = Phrase.var boundVar :=
            eq_of_heq (Lower.Fragment.isVarAt_eq first boundVar atFirst).2
          have secondSame : second = Phrase.var boundVar :=
            eq_of_heq (Lower.Fragment.isVarAt_eq second boundVar atSecond).2
          subst first
          subst second
          rfl
      | _ => cases found
  | _ => cases found

@[trust_claim] theorem logAt_eq {context : Ctx} (boundVar : Var context (.real .positive))
    (phrase : Val context (.real .all))
    (found : Lower.Fragment.PolarCertificate.logAt (Lower.Fragment.varIndex boundVar) phrase =
      true) : phrase = .unary .log (.var boundVar) := by
  cases phrase with
  | unary op child =>
      have ⟨isLog, atVariable⟩ : Lower.Fragment.IsLog op = true ∧
          Lower.Fragment.IsVarAt (Lower.Fragment.varIndex boundVar) child = true := by
        simpa only [Lower.Fragment.PolarCertificate.logAt_unary, Bool.and_eq_true] using found
      obtain ⟨rfl, -, same⟩ := isLog_spec isLog
      obtain rfl := eq_of_heq same
      have same : child = Phrase.var boundVar :=
        eq_of_heq (Lower.Fragment.isVarAt_eq child boundVar atVariable).2
      subst child
      rfl
  | _ => cases found

@[trust_claim] theorem nonzeroAt_eq {context : Ctx} (boundVar : Var context (.real .positive))
    (phrase : Val context (.real .nonzero))
    (found : Lower.Fragment.PolarCertificate.nonzeroAt (Lower.Fragment.varIndex boundVar) phrase =
      true) : phrase = .unary (.widen (d := .positive) (e := .nonzero) rfl) (.var boundVar) := by
  cases phrase with
  | unary op child =>
      cases op with
      | widen le =>
          simp only [Lower.Fragment.PolarCertificate.nonzeroAt_widen, Bool.and_eq_true,
            decide_eq_true_eq] at found
          obtain ⟨⟨rfl, -⟩, atVariable⟩ := found
          have same : child = Phrase.var boundVar :=
            eq_of_heq (Lower.Fragment.isVarAt_eq child boundVar atVariable).2
          subst child
          rfl
      | _ => cases found
  | _ => cases found

@[trust_claim] theorem positiveRealAt_eq {context : Ctx} (boundVar : Var context (.real .positive))
    (phrase : Val context (.real .all))
    (found : Lower.Fragment.PolarCertificate.positiveRealAt (Lower.Fragment.varIndex boundVar)
        phrase = true) :
    phrase = .unary (.widen (d := .positive) (e := .all) rfl) (.var boundVar) := by
  cases phrase with
  | unary op child =>
      cases op with
      | widen le =>
          simp only [Lower.Fragment.PolarCertificate.positiveRealAt_widen, Bool.and_eq_true,
            decide_eq_true_eq] at found
          obtain ⟨⟨rfl, -⟩, atVariable⟩ := found
          have same : child = Phrase.var boundVar :=
            eq_of_heq (Lower.Fragment.isVarAt_eq child boundVar atVariable).2
          subst child
          rfl
      | _ => cases found
  | _ => cases found

@[trust_claim] theorem negativeLogAt_eq {context : Ctx} (boundVar : Var context (.real .positive))
    (phrase : Val context (.real .all))
    (found : Lower.Fragment.PolarCertificate.negativeLogAt (Lower.Fragment.varIndex boundVar)
        phrase = true) :
    phrase =
      .binary (.mul (d := .all) (e := .all) rfl) ((.rat .all ⟨(-2), rfl⟩))
        (.unary .log (.var boundVar)) := by
  cases phrase with
  | binary op first second =>
      cases op with
      | mul row =>
          simp only [Lower.Fragment.PolarCertificate.negativeLogAt_mul,
            Lower.Fragment.PolarCertificate.AllReal, Bool.and_eq_true, decide_eq_true_eq] at found
          obtain ⟨⟨⟨⟨rfl, rfl⟩, -⟩, literal⟩, logarithm⟩ := found
          have firstSame := realLiteral_eq first (beq_iff_eq.mp literal)
          have secondSame := logAt_eq boundVar second logarithm
          subst first
          subst second
          rfl
      | _ => cases found
  | _ => cases found

/-- The checked factor's two reads are the identical typed bound radius. -/
@[trust_claim] theorem factorAt_eq {context : Ctx} (boundVar : Var context (.real .positive))
    (phrase : Val context (.real .all))
    (found : Lower.Fragment.PolarCertificate.factorAt (Lower.Fragment.varIndex boundVar) phrase =
      true) :
    phrase =
      .binary (.div (d := .all) (e := .nonzero) rfl)
        (.binary (.mul (d := .all) (e := .all) rfl) ((.rat .all ⟨(-2), rfl⟩))
          (.unary .log (.var boundVar)))
        (.unary (.widen (d := .positive) (e := .nonzero) rfl) (.var boundVar)) := by
  cases phrase with
  | binary op first second =>
      cases op with
      | div row =>
          simp only [Lower.Fragment.PolarCertificate.factorAt_div, Bool.and_eq_true,
            decide_eq_true_eq] at found
          obtain ⟨⟨⟨⟨rfl, rfl⟩, -⟩, numerator⟩, denominator⟩ := found
          have firstSame := negativeLogAt_eq boundVar first numerator
          have secondSame := nonzeroAt_eq boundVar second denominator
          subst first
          subst second
          rfl
      | _ => cases found
  | _ => cases found

@[trust_claim] theorem squaredRadius_eq {context : Ctx} (x y : Var context (.real .all))
    (xIndex : Lower.Fragment.varIndex x = 1) (yIndex : Lower.Fragment.varIndex y = 0)
    (phrase : Val context (.real .all))
    (found : Lower.Fragment.PolarCertificate.squaredRadius phrase = true) :
    phrase =
      .binary (.add (d := .all) (e := .all) rfl)
        (.binary (.mul (d := .all) (e := .all) rfl) (.var x) (.var x))
        (.binary (.mul (d := .all) (e := .all) rfl) (.var y) (.var y)) := by
  cases phrase with
  | binary op first second =>
      cases op with
      | add row =>
          simp only [Lower.Fragment.PolarCertificate.squaredRadius_add,
            Lower.Fragment.PolarCertificate.AllReal, Bool.and_eq_true, decide_eq_true_eq] at found
          obtain ⟨⟨⟨⟨rfl, rfl⟩, -⟩, firstSquare⟩, secondSquare⟩ := found
          have firstSame := squaredAt_eq x first (by simpa only [xIndex] using firstSquare)
          have secondSame := squaredAt_eq y second (by simpa only [yIndex] using secondSquare)
          subst first
          subst second
          rfl
      | _ => cases found
  | _ => cases found

/-- The coordinate return fixes its actual value type to real. -/
inductive CenteredReturnView : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Prop where
  | returned {context : Ctx} (value : Val context (.real .all)) (found : Lower.Fragment.PolarCertificate.centeredAt 1 value = true) :
      CenteredReturnView (.ret value)

@[trust_claim] theorem centeredReturn_view {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment)
    (found : Lower.Fragment.PolarCertificate.centeredReturn phrase = true) :
    CenteredReturnView phrase := by
  cases phrase with
  | ret value =>
      cases value with
      | binary op first second =>
          have isSub : Lower.Fragment.IsSub op = true := by
            simp only [Lower.Fragment.PolarCertificate.centeredReturn_ret,
              Lower.Fragment.PolarCertificate.centeredAt_binary, Bool.and_eq_true] at found
            exact found.1.1
          obtain ⟨rfl, rfl, rfl, same⟩ := isSub_spec isSub
          obtain rfl := eq_of_heq same
          exact .returned _ found
      | _ => cases found
  | _ => cases found

inductive RadiusReturnView : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Prop where
  | returned {context : Ctx} (value : Val context (.real .all)) (found : Lower.Fragment.PolarCertificate.squaredRadius value = true) :
      RadiusReturnView (.ret value)

@[trust_claim] theorem radiusReturn_view {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment)
    (found : Lower.Fragment.PolarCertificate.radiusReturn phrase = true) :
    RadiusReturnView phrase := by
  cases phrase with
  | ret value =>
      cases value with
      | binary op first second =>
          cases op with
          | add row =>
              have domains := found
              simp only [Lower.Fragment.PolarCertificate.radiusReturn_ret,
                Lower.Fragment.PolarCertificate.squaredRadius_add,
                Lower.Fragment.PolarCertificate.AllReal, Bool.and_eq_true,
                decide_eq_true_eq] at domains
              obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, -⟩, -⟩ := domains
              exact .returned _ found
          | _ => cases found
      | _ => cases found
  | _ => cases found

inductive PositiveHeadView : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Prop where
  | classified {context : Ctx} (radius : Val context (.real .all)) (atHead : Lower.Fragment.IsVarAt 0 radius = true) :
      PositiveHeadView (.unary (.classify .positive) radius)

@[trust_claim] theorem positiveHead_view {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment)
    (found : Lower.Fragment.PolarCertificate.positiveHead phrase = true) :
    PositiveHeadView phrase := by
  cases phrase with
  | unary op child =>
      have ⟨classifies, rest⟩ : Lower.Fragment.ClassifiesAs .positive op = true ∧
          Lower.Fragment.IsVarAt 0 child = true := by
        simpa only [Lower.Fragment.PolarCertificate.positiveHead_unary,
          Bool.and_eq_true] using found
      obtain ⟨rfl, rfl, same⟩ := classifiesAs_spec classifies
      obtain rfl := eq_of_heq same
      exact .classified _ rest
  | _ => cases found

inductive PositiveFactorView : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Prop where
  | classified {context : Ctx} (factor : Val context (.real .all)) (found : Lower.Fragment.PolarCertificate.factorAt 1 factor = true) :
      PositiveFactorView (.unary (.classify .positive) factor)

@[trust_claim] theorem positiveFactor_view {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment)
    (found : Lower.Fragment.PolarCertificate.positiveFactor phrase = true) :
    PositiveFactorView phrase := by
  cases phrase with
  | unary op child =>
      have ⟨classifies, rest⟩ : Lower.Fragment.ClassifiesAs .positive op = true ∧
          Lower.Fragment.PolarCertificate.factorAt 1 child = true := by
        simpa only [Lower.Fragment.PolarCertificate.positiveFactor_unary,
          Bool.and_eq_true] using found
      obtain ⟨rfl, rfl, same⟩ := classifiesAs_spec classifies
      obtain rfl := eq_of_heq same
      exact .classified _ rest
  | _ => cases found

inductive LiftedView : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Prop where
  | lifted {context : Ctx} {result : Ty} (body : Code context .prob result) : LiftedView (.lift body)

@[trust_claim] theorem lifted_view {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment)
    (found : Lower.Fragment.PolarCertificate.lifted phrase = true) : LiftedView phrase := by
  cases phrase with
  | lift body => exact .lifted body
  | _ => cases found

inductive ReturnedCastView : {context : Ctx} → {head : Ty} → {judgment : Judgment} →
    Phrase (head :: context) judgment → Prop where
  | returned {context : Ctx} {head : Ty} : ReturnedCastView (.lift (.ret (.var (Var.head (context := context) (ty := head)))))

inductive ReturnedHeadView : {context : Ctx} → {head : Ty} → {judgment : Judgment} →
    Phrase (head :: context) judgment → Prop where
  | returned {context : Ctx} {head : Ty} : ReturnedHeadView (.ret (.var (Var.head (context := context) (ty := head))))

private theorem returnedHead_view {context : Ctx} {head : Ty} {judgment : Judgment}
    (phrase : Phrase (head :: context) judgment)
    (found : Lower.Fragment.PolarCertificate.returnedHead phrase = true) :
    ReturnedHeadView phrase := by
  cases phrase with
  | ret value =>
      obtain ⟨rfl, same⟩ := Lower.Fragment.isVarAt_eq value (Var.head (context := context) (ty := head)) found
      have same := eq_of_heq same
      subst value
      exact .returned
  | _ => cases found

@[trust_claim] theorem returnedCast_view {context : Ctx} {head : Ty} {judgment : Judgment}
    (phrase : Phrase (head :: context) judgment)
    (found : Lower.Fragment.PolarCertificate.returnedCast phrase = true) :
    ReturnedCastView phrase := by
  cases phrase with
  | lift body =>
      cases returnedHead_view body found
      exact .returned
  | _ => cases found

inductive UnitRightView : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Prop where
  | unit {context : Ctx} {left : Ty} : UnitRightView (.inr (.unit : Val context .unit) : Val context (.sum left .unit))

@[trust_claim] theorem unitRight_view {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment)
    (found : Lower.Fragment.PolarCertificate.unitRight phrase = true) : UnitRightView phrase := by
  cases phrase with
  | inr value =>
      cases value with
      | unit => exact .unit
      | _ => cases found
  | _ => cases found

inductive UnitLeftView : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Prop where
  | unit {context : Ctx} {right : Ty} : UnitLeftView (.inl (.unit : Val context .unit) : Val context (.sum .unit right))

@[trust_claim] theorem unitLeft_view {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment)
    (found : Lower.Fragment.PolarCertificate.unitLeft phrase = true) : UnitLeftView phrase := by
  cases phrase with
  | inl value =>
      cases value with
      | unit => exact .unit
      | _ => cases found
  | _ => cases found

inductive PositiveRealView : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Prop where
  | embedded {context : Ctx} (radius : Val context (.real .positive)) (atHead : Lower.Fragment.IsVarAt 0 radius = true) :
      PositiveRealView (.unary (.widen (d := .positive) (e := .all) rfl) radius)

@[trust_claim] theorem positiveReal_view {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment)
    (found : Lower.Fragment.PolarCertificate.positiveRealAt 0 phrase = true) :
    PositiveRealView phrase := by
  cases phrase with
  | unary op child =>
      cases op with
      | widen le =>
          simp only [Lower.Fragment.PolarCertificate.positiveRealAt_widen, Bool.and_eq_true,
            decide_eq_true_eq] at found
          obtain ⟨⟨rfl, rfl⟩, atHead⟩ := found
          exact .embedded _ atHead
      | _ => cases found
  | _ => cases found

inductive RadiusLtOneView : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Prop where
  | below {context : Ctx} (radius : Val context (.real .positive)) (atHead : Lower.Fragment.IsVarAt 0 radius = true) :
      RadiusLtOneView (.binary (.lt .all) (.unary (.widen (d := .positive) (e := .all) rfl) radius) ((.rat .all ⟨1, rfl⟩)))

@[trust_claim] theorem radiusLtOne_view {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment)
    (found : Lower.Fragment.PolarCertificate.radiusLtOne phrase = true) :
    RadiusLtOneView phrase := by
  cases phrase with
  | binary op first second =>
      cases op with
      | lt domain =>
          simp only [Lower.Fragment.PolarCertificate.radiusLtOne_lt, Bool.and_eq_true,
            decide_eq_true_eq] at found
          obtain ⟨⟨rfl, onRadius⟩, literal⟩ := found
          cases positiveReal_view first onRadius with
          | embedded radius atHead =>
              have same := realLiteral_eq second (beq_iff_eq.mp literal)
              subst second
              exact .below radius atHead
      | _ => cases found
  | _ => cases found

/-- The true/right unit branch and positive source payload are typed facts.
Native finiteness is a separate primitive input/producer obligation. -/
inductive BelowOneView : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Prop where
  | guarded {context : Ctx} (radius : Val context (.real .positive)) (atHead : Lower.Fragment.IsVarAt 0 radius = true) :
      BelowOneView (.ite (.binary (.lt .all) (.unary (.widen (d := .positive) (e := .all) rfl) radius) ((.rat .all ⟨1, rfl⟩)))
        (.inr (.unit : Val context .unit)) (.inl (.unit : Val context .unit)))

@[trust_claim] theorem belowOne_view {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment)
    (found : Lower.Fragment.PolarCertificate.belowOne phrase = true) : BelowOneView phrase := by
  cases phrase with
  | ite condition first second =>
      have ⟨conditionOK, firstOK, secondOK⟩ : Lower.Fragment.PolarCertificate.radiusLtOne
              condition = true ∧
          Lower.Fragment.PolarCertificate.unitRight first = true ∧
          Lower.Fragment.PolarCertificate.unitLeft second = true := by
        simpa only [Lower.Fragment.PolarCertificate.belowOne, Bool.and_eq_true,
          and_assoc] using found
      cases radiusLtOne_view condition conditionOK with
      | below radius atHead =>
          cases unitRight_view first firstOK
          cases unitLeft_view second secondOK
          exact .guarded radius atHead
  | _ => cases found

inductive FailView : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Prop where
  | failed {context : Ctx} {result : Ty} : FailView (Phrase.fail (context := context) (result := result))

private theorem fail_view {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment)
    (found : Lower.Fragment.IsFail phrase = true) : FailView phrase := by
  cases phrase with
  | fail => exact .failed
  | _ => cases found

/-- This typed view locates the actual failure classifier and returned payload. -/
inductive ScaleCastView : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Prop where
  | cast {context : Ctx} (factor : Val context (.real .all)) (found : Lower.Fragment.PolarCertificate.factorAt 1 factor = true) :
      ScaleCastView (.sumCases (.unary (.classify .positive) factor) .fail (.lift (.ret (.var .head))))

@[trust_claim] theorem scaleCast_view {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment)
    (found : Lower.Fragment.PolarCertificate.scaleCast phrase = true) : ScaleCastView phrase := by
  cases phrase with
  | sumCases classified rejected accepted =>
      have ⟨classifiedOK, rejectedOK, acceptedOK⟩ : Lower.Fragment.PolarCertificate.positiveFactor
              classified = true ∧
          Lower.Fragment.IsFail rejected = true ∧
          Lower.Fragment.PolarCertificate.returnedCast accepted = true := by
        simpa only [Lower.Fragment.PolarCertificate.scaleCast, Bool.and_eq_true,
          and_assoc] using found
      cases positiveFactor_view classified classifiedOK with
      | classified factor factorOK =>
          cases fail_view rejected rejectedOK
          cases returnedCast_view accepted acceptedOK
          exact .cast factor factorOK
  | _ => cases found

inductive InsideView : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Prop where
  | bound {context : Ctx} {result : Ty} (cast : Code context .sfin (.real .positive))
      (continuation : Code ((.real .positive) :: context) .prob result) (castView : ScaleCastView cast) :
      InsideView (.bind cast (.lift continuation))

@[trust_claim] theorem inside_view {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment)
    (found : Lower.Fragment.PolarCertificate.inside phrase = true) : InsideView phrase := by
  cases phrase with
  | bind cast continuation =>
      obtain ⟨castOK, continuationOK⟩ := Bool.and_eq_true_iff.mp found
      cases scaleCast_view cast castOK
      cases lifted_view continuation continuationOK
      exact .bound _ _ (scaleCast_view _ castOK)
  | _ => cases found

inductive RadialView : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Prop where
  | guarded {context : Ctx} {result : Ty} (radius : Val context (.real .positive))
      (atHead : Lower.Fragment.IsVarAt 0 radius = true) (rejected : Code (.unit :: context) .prob result)
      (accepted : Code (.unit :: context) .sfin result) (acceptedView : InsideView accepted) :
      RadialView (.sumCases
        (.ite (.binary (.lt .all) (.unary (.widen (d := .positive) (e := .all) rfl) radius) ((.rat .all ⟨1, rfl⟩)))
          (.inr (.unit : Val context .unit)) (.inl (.unit : Val context .unit)))
        (.lift rejected) accepted)

@[trust_claim] theorem radial_view {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment)
    (found : Lower.Fragment.PolarCertificate.radial phrase = true) : RadialView phrase := by
  cases phrase with
  | sumCases condition rejected accepted =>
      have ⟨conditionOK, rejectedOK, acceptedOK⟩ : Lower.Fragment.PolarCertificate.belowOne
              condition = true ∧
          Lower.Fragment.PolarCertificate.lifted rejected = true ∧
          Lower.Fragment.PolarCertificate.inside accepted = true := by
        simpa only [Lower.Fragment.PolarCertificate.radial, Bool.and_eq_true, and_assoc] using found
      cases belowOne_view condition conditionOK with
      | guarded radius atHead =>
          cases lifted_view rejected rejectedOK
          cases inside_view accepted acceptedOK
          exact .guarded radius atHead _ _ (inside_view _ acceptedOK)
  | _ => cases found

inductive ClassifiedView : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Prop where
  | classified {context : Ctx} {result : Ty} (radius : Val context (.real .all))
      (atHead : Lower.Fragment.IsVarAt 0 radius = true) (rejected : Code (.unit :: context) .prob result)
      (accepted : Code ((.real .positive) :: context) .sfin result) (acceptedView : RadialView accepted) :
      ClassifiedView (.sumCases (.unary (.classify .positive) radius) (.lift rejected) accepted)

@[trust_claim] theorem classified_view {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment)
    (found : Lower.Fragment.PolarCertificate.classified phrase = true) : ClassifiedView phrase := by
  cases phrase with
  | sumCases radius rejected accepted =>
      have ⟨radiusOK, rejectedOK, acceptedOK⟩ : Lower.Fragment.PolarCertificate.positiveHead
              radius = true ∧
          Lower.Fragment.PolarCertificate.lifted rejected = true ∧
          Lower.Fragment.PolarCertificate.radial accepted = true := by
        simpa only [Lower.Fragment.PolarCertificate.classified, Bool.and_eq_true,
          and_assoc] using found
      cases positiveHead_view radius radiusOK with
      | classified actual atHead =>
          cases lifted_view rejected rejectedOK
          cases radial_view accepted acceptedOK
          exact .classified actual atHead _ _ (radial_view _ acceptedOK)
  | _ => cases found

inductive AfterYView : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Prop where
  | bound {context : Ctx} {result : Ty} (source : Code context .prob (.real .all))
      (body : Code ((.real .all) :: context) .sfin result)
      (sourceView : RadiusReturnView source) (bodyView : ClassifiedView body) : AfterYView (.bind source body)

@[trust_claim] theorem afterY_view {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment)
    (found : Lower.Fragment.PolarCertificate.afterY phrase = true) : AfterYView phrase := by
  cases phrase with
  | bind source body =>
      obtain ⟨sourceOK, bodyOK⟩ := Bool.and_eq_true_iff.mp found
      cases radiusReturn_view source sourceOK
      cases classified_view body bodyOK
      exact .bound _ _ (radiusReturn_view _ sourceOK) (classified_view _ bodyOK)
  | _ => cases found

inductive AfterXView : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Prop where
  | bound {context : Ctx} {result : Ty} (source : Code context .prob (.real .all))
      (body : Code ((.real .all) :: context) .sfin result)
      (sourceView : CenteredReturnView source) (bodyView : AfterYView body) : AfterXView (.bind source body)

@[trust_claim] theorem afterX_view {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment)
    (found : Lower.Fragment.PolarCertificate.afterX phrase = true) : AfterXView phrase := by
  cases phrase with
  | bind source body =>
      obtain ⟨sourceOK, bodyOK⟩ := Bool.and_eq_true_iff.mp found
      cases centeredReturn_view source sourceOK
      cases afterY_view body bodyOK
      exact .bound _ _ (centeredReturn_view _ sourceOK) (afterY_view _ bodyOK)
  | _ => cases found

inductive AfterSecondView : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Prop where
  | bound {context : Ctx} {result : Ty} (source : Code context .prob (.real .all))
      (body : Code ((.real .all) :: context) .sfin result)
      (sourceView : CenteredReturnView source) (bodyView : AfterXView body) : AfterSecondView (.bind source body)

@[trust_claim] theorem afterSecond_view {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment)
    (found : Lower.Fragment.PolarCertificate.afterSecond phrase = true) :
    AfterSecondView phrase := by
  cases phrase with
  | bind source body =>
      obtain ⟨sourceOK, bodyOK⟩ := Bool.and_eq_true_iff.mp found
      cases centeredReturn_view source sourceOK
      cases afterX_view body bodyOK
      exact .bound _ _ (centeredReturn_view _ sourceOK) (afterX_view _ bodyOK)
  | _ => cases found

inductive AfterFirstView : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Prop where
  | bound {context : Ctx} {result : Ty} (source : Code context .prob (.real .all))
      (body : Code ((.real .all) :: context) .sfin result)
      (sourceView : UniformRealView source) (bodyView : AfterSecondView body) : AfterFirstView (.bind source body)

@[trust_claim] theorem afterFirst_view {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment)
    (found : Lower.Fragment.PolarCertificate.afterFirst phrase = true) : AfterFirstView phrase := by
  cases phrase with
  | bind source body =>
      obtain ⟨sourceOK, bodyOK⟩ := Bool.and_eq_true_iff.mp found
      cases drawReal_view source sourceOK
      cases afterSecond_view body bodyOK
      exact .bound _ _ (drawReal_view _ sourceOK) (afterSecond_view _ bodyOK)
  | _ => cases found

inductive SpineView : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Prop where
  | bound {context : Ctx} {result : Ty} (source : Code context .prob (.real .all))
      (body : Code ((.real .all) :: context) .sfin result)
      (sourceView : UniformRealView source) (bodyView : AfterFirstView body) : SpineView (.bind source body)

@[trust_claim] theorem check_view {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment)
    (found : Lower.Fragment.PolarCertificate.check phrase = true) : SpineView phrase := by
  cases phrase with
  | bind source body =>
      obtain ⟨sourceOK, bodyOK⟩ := Bool.and_eq_true_iff.mp found
      cases drawReal_view source sourceOK
      cases afterFirst_view body bodyOK
      exact .bound _ _ (drawReal_view _ sourceOK) (afterFirst_view _ bodyOK)
  | _ => cases found

/-- The arithmetic expressions extracted from the actual enclosing binds. -/
structure Arithmetic (context : Ctx) where
  x : Val ((.real .all) :: (.real .all) :: context) (.real .all)
  y : Val ((.real .all) :: (.real .all) :: (.real .all) :: context) (.real .all)
  radius : Val ((.real .all) :: (.real .all) :: (.real .all) :: (.real .all) :: context) (.real .all)
  factor : Val (.unit :: (.real .positive) :: (.real .all) :: (.real .all) :: (.real .all) :: (.real .all) :: (.real .all) :: context) (.real .all)
  x_checked : Lower.Fragment.PolarCertificate.centeredAt 1 x = true
  y_checked : Lower.Fragment.PolarCertificate.centeredAt 1 y = true
  radius_checked : Lower.Fragment.PolarCertificate.squaredRadius radius = true
  factor_checked : Lower.Fragment.PolarCertificate.factorAt 1 factor = true

/-- Reconstruct exactly the certified source, including both classifiers and
all independently checked probability children. -/
def Arithmetic.program {context : Ctx} {result : Ty} (arithmetic : Arithmetic context)
    (first : Code context .prob (.real .all))
    (second : Code ((.real .all) :: context) .prob (.real .all))
    (rejectNonpositive : Code
      (.unit ::
        (.real .all) ::
        (.real .all) ::
        (.real .all) ::
        (.real .all) ::
        (.real .all) ::
        context)
      .prob result)
    (rejectUpper : Code
      (.unit ::
        (.real .positive) ::
        (.real .all) ::
        (.real .all) ::
        (.real .all) ::
        (.real .all) ::
        (.real .all) ::
        context)
      .prob result)
    (continuation : Code
      ((.real .positive) ::
        .unit ::
        (.real .positive) ::
        (.real .all) ::
        (.real .all) ::
        (.real .all) ::
        (.real .all) ::
        (.real .all) ::
        context)
      .prob result) : Code context .sfin result :=
  ch% do
    let firstDraw ← first
    let secondDraw ← second
    let x ← pure arithmetic.x
    let y ← pure arithmetic.y
    let radius ← pure arithmetic.radius
    (match toPositive? radius with
    | inl nonpositive => lift rejectNonpositive
    | inr positiveRadius =>
        match ((if toReal positiveRadius < (1 : ℝ) then inr () else inl ()) : Unit ⊕ Unit) with
        | inl upper => lift rejectUpper
        | inr inside => do
            let factor ← do
              match toPositive? arithmetic.factor with
              | inl nonpositive => fail
              | inr positiveFactor => lift (pure positiveFactor)
            lift continuation)

/-- Full source identity retains the original draw owners and arbitrary lifted
children. Arithmetic fields cannot be detached from the checked program. -/
inductive SourceSpine {context : Ctx} {result : Ty} : Code context .sfin result → Arithmetic context → Prop where
  | original (arithmetic : Arithmetic context)
      (first : Code context .prob (.real .all)) (second : Code ((.real .all) :: context) .prob (.real .all))
      (firstUniform : UniformRealView first) (secondUniform : UniformRealView second)
      (rejectNonpositive : Code (.unit :: (.real .all) :: (.real .all) :: (.real .all) :: (.real .all) :: (.real .all) :: context) .prob result)
      (rejectUpper : Code (.unit :: (.real .positive) :: (.real .all) :: (.real .all) :: (.real .all) :: (.real .all) :: (.real .all) :: context) .prob result)
      (continuation : Code ((.real .positive) :: .unit :: (.real .positive) :: (.real .all) :: (.real .all) :: (.real .all) :: (.real .all) :: (.real .all) :: context) .prob result) :
      SourceSpine (arithmetic.program first second rejectNonpositive rejectUpper continuation) arithmetic

/-- Successful recognition extracts the exact source arithmetic, payload and
true branch, rather than assuming a successful factor computation. -/
@[trust_claim] theorem check_source {context : Ctx} {result : Ty} (code : Code context .sfin result)
    (found : Lower.Fragment.PolarCertificate.check code = true) :
    ∃ arithmetic, SourceSpine code arithmetic := by
  cases check_view code found with
  | bound first _ firstUniform firstView =>
      cases firstView with
      | bound second _ secondUniform secondView =>
          cases secondView with
          | bound _ _ xView xTail =>
              cases xView with
              | returned x xChecked =>
                  cases xTail with
                  | bound _ _ yView yTail =>
                      cases yView with
                      | returned y yChecked =>
                          cases yTail with
                          | bound _ _ radiusView classifierView =>
                              cases radiusView with
                              | returned radius radiusChecked =>
                                  cases classifierView with
                                  | classified selected selectedHead rejectNonpositive _ radialView =>
                                      have selectedEq : selected = Phrase.var Var.head := eq_of_heq
                                        (Lower.Fragment.isVarAt_eq selected Var.head selectedHead).2
                                      subst selected
                                      cases radialView with
                                      | guarded guarded guardedHead rejectUpper _ insideView =>
                                          have guardedEq : guarded = Phrase.var Var.head :=
                                            eq_of_heq (Lower.Fragment.isVarAt_eq guarded Var.head
                                              guardedHead).2
                                          subst guarded
                                          cases insideView with
                                          | bound _ continuation castView =>
                                              cases castView with
                                              | cast factor factorChecked =>
                                                  let arithmetic : Arithmetic context :=
                                                    ⟨x, y, radius, factor, xChecked, yChecked,
                                                      radiusChecked, factorChecked⟩
                                                  exact ⟨arithmetic,
                                                    .original arithmetic first second firstUniform
                                                      secondUniform rejectNonpositive rejectUpper
                                                      continuation⟩

namespace PrimitiveReading

open Probability Probability.Real Probability.Measure Probability.Measure.Real
open Probability.Real.Construction.Dedekind

/-- Numeric projection of a source environment. Non-numeric slots are never
read by the certified arithmetic; no caller grid or radius facts are seeded. -/
def Environment (context : Ctx) : Type := {ty : Ty} → Var context ty → Binary64.Polar.Value

def Environment.push {context : Ctx} {head : Ty} (environment : Environment context)
    (value : Binary64.Polar.Value) : Environment (head :: context)
  | _, .head => value
  | _, .tail outer => environment outer

/-- Source-order composition of two primitive rounded arithmetic reads. -/
noncomputable def binary (model : Binary64.Polar.Rounding) (operation : Rat → Rat → Rat)
    (first second : Binary64.Polar.Value) : Binary64.Polar.Value :=
  first.andThen fun left =>
    second.andThen fun right => model.round (selection.ofRat (operation left right))

/-- A partial mathematical reading of the arithmetic used by this certificate.
It is not an implementation of native execution. Primitive/native agreement,
literal decoding, domains and FP state remain explicit support obligations. -/
noncomputable def scalarAlgebra (model : Binary64.Polar.Rounding) :
    Phrase.Algebra (fun context _ _ => Environment context → Option Binary64.Polar.Value) where
  var := fun bound environment => some (environment bound)
  unit := by intros; exact none
  atomEq := by intros; exact none
  indexEq := by intros; exact none
  indexArith := by intros; exact none
  literal := by
    intro context ty form value environment
    cases form with
    | real domain => exact if domain = .all then some (.finite value.val) else none
    | _ => exact none
  pair := by intros; exact none
  projectFirst := by intros; exact none
  projectSecond := by intros; exact none
  inl := by intros; exact none
  inr := by intros; exact none
  valueSumCases := by intros; exact none
  lam := by intros; exact none
  app := by intros; exact none
  ite := by intros; exact none
  nullary := by intros; exact none
  unary := by
    intro context argument result op child reading environment
    cases op with
    | @widen source target le =>
        exact if (source = Domain.unitInterval ∧ target = Domain.all) ∨
            (source = Domain.positive ∧ target = Domain.all) ∨
            (source = Domain.positive ∧ target = Domain.nonzero) then
          reading environment
        else none
    | log =>
        exact (reading environment).map fun value =>
          value.andThen fun radius =>
            model.round (Probability.Analysis.Logarithm.logIntegral (selection.ofRat radius))
    | _ => exact none
  binary := by
    intro context left right result op first second readFirst readSecond environment
    cases op with
    | @mul left right result row =>
        exact if Lower.Fragment.PolarCertificate.AllReal left right result then
          do pure (binary model (· * ·) (← readFirst environment) (← readSecond environment))
        else none
    | sub =>
        exact do pure (binary model (· - ·) (← readFirst environment) (← readSecond environment))
    | @add left right result row =>
        exact if Lower.Fragment.PolarCertificate.AllReal left right result then
          do pure (binary model (· + ·) (← readFirst environment) (← readSecond environment))
        else none
    | @div left right result row =>
        exact if left = Domain.all ∧ right = Domain.nonzero ∧ result = Domain.all then
          do pure (binary model (· / ·) (← readFirst environment) (← readSecond environment))
        else none
    | _ => exact none
  reduce := by intros; exact none
  tabulate := by intros; exact none
  tensorIndex := by intros; exact none
  dotGeneral := by intros; exact none
  scatterAdd := by intros; exact none
  roll := by intros; exact none
  unroll := by intros; exact none
  fold := by intros; exact none
  argsNil := by intros; exact none
  argsCons := by intros; exact none
  ret := by intros; exact none
  prim := by intros; exact none
  lift := by intros; exact none
  bind := by intros; exact none
  score := by intros; exact none
  sumCases := by intros; exact none
  superpose := by intros; exact none
  mem := by intros; exact none
  memRec := by intros; exact none
  vmap := by intros; exact none
  thunk := by intros; exact none
  force := by intros; exact none
  promote := by intros; exact none
  fail := by intros; exact none
  fix := by intros; exact none
  rankFix := by intros; exact none
  foldM := by intros; exact none
  normalizeTotal := by intros; exact none

noncomputable def scalar (model : Binary64.Polar.Rounding) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Environment context → Option Binary64.Polar.Value :=
  Phrase.walk (scalarAlgebra model) phrase

run_meta addFoldUnfolding ``scalar

open Lean Meta in
dsimproc [phrase_walk] scalar_step (scalar _ _ _) := fun e => withDefault do
  unless (← isConstructorApp? (← whnfR e.getAppArgs[3]!)).isSome do return .continue
  let some stepped ← unfoldDefinition? e | return .continue
  return .visit stepped.headBeta

private theorem scalar_rat (model : Binary64.Polar.Rounding) {context : Ctx} (value : RatIn .all)
    (environment : Environment context) :
    scalar model (Phrase.rat (context := context) .all value) environment =
      some (.finite value.val) :=
  rfl

/-- The checked source coordinate performs both rounded operations in order. -/
@[trust_claim] theorem centered_source_read {context : Ctx} (model : Binary64.Polar.Rounding)
    (environment : Environment context) (bound : Var context (.real .all)) (value : Rat)
    (lookup : environment bound = .finite value) (phrase : Val context (.real .all))
    (checked : Lower.Fragment.PolarCertificate.centeredAt (Lower.Fragment.varIndex bound) phrase =
      true) : scalar model phrase environment = some (model.center value) := by
  rw [centeredAt_eq bound phrase checked]
  simp only [phrase_walk, binary, lookup, Binary64.Polar.Value.andThen, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, Binary64.Polar.Rounding.center, scalar_rat,
    Lower.Fragment.PolarCertificate.AllReal, decide_true, Bool.and_self, ↓reduceIte]

/-- The checked numerator and denominator read the identical actual radius. -/
@[trust_claim] theorem factor_source_read {context : Ctx} (model : Binary64.Polar.Rounding)
    (environment : Environment context) (bound : Var context (.real .positive)) (radius : Rat)
    (lookup : environment bound = .finite radius) (phrase : Val context (.real .all))
    (checked : Lower.Fragment.PolarCertificate.factorAt (Lower.Fragment.varIndex bound) phrase =
      true) : scalar model phrase environment = some (model.factor radius) := by
  rw [factorAt_eq bound phrase checked]
  simp only [phrase_walk, binary, lookup, Binary64.Polar.Value.andThen, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, Option.map_some, Binary64.Polar.Rounding.factor, scalar_rat,
    Lower.Fragment.PolarCertificate.AllReal, decide_true, Bool.and_self, ↓reduceIte, reduceCtorEq,
    and_self, or_true]
  cases model.round (Probability.Analysis.Logarithm.logIntegral (selection.ofRat radius)) <;> rfl

/-- The squared radius retains the separate rounded square operations. -/
@[trust_claim] theorem radius_source_read {context : Ctx} (model : Binary64.Polar.Rounding)
    (environment : Environment context) (x y : Var context (.real .all)) (first second : Rat)
    (xIndex : Lower.Fragment.varIndex x = 1) (yIndex : Lower.Fragment.varIndex y = 0)
    (lookupX : environment x = .finite first) (lookupY : environment y = .finite second)
    (phrase : Val context (.real .all))
    (checked : Lower.Fragment.PolarCertificate.squaredRadius phrase = true) :
    scalar model phrase environment =
      some ((model.round (selection.ofRat (first * first))).andThen fun squaredFirst =>
        (model.round (selection.ofRat (second * second))).andThen fun squaredSecond =>
          model.round (selection.ofRat (squaredFirst + squaredSecond))) := by
  rw [squaredRadius_eq x y xIndex yIndex phrase checked]
  simp only [phrase_walk, binary, lookupX, lookupY, Binary64.Polar.Value.andThen,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Lower.Fragment.PolarCertificate.AllReal,
    decide_true, Bool.and_self, ↓reduceIte]

/-- The original draw bindings, newest first. -/
def inputs {context : Ctx} (environment : Environment context) (first second : Rat) :
    Environment ((.real .all) :: (.real .all) :: context) :=
  Environment.push (head := (.real .all))
    (Environment.push (head := (.real .all)) environment (.finite first)) (.finite second)

def coordinates {context : Ctx} (environment : Environment context) (first second x y : Rat) :
    Environment ((.real .all) :: (.real .all) :: (.real .all) :: (.real .all) :: context) :=
  Environment.push (head := (.real .all))
    (Environment.push (head := (.real .all)) (inputs environment first second) (.finite x))
    (.finite y)

/-- The positive classifier preserves the computed payload; the true upper
arm pushes its unit slot without changing that radius one binder below. -/
def accepted {context : Ctx} (environment : Environment context) (first second x y radius : Rat)
    (unitSlot : Binary64.Polar.Value) :
    Environment (.unit ::
      (.real .positive) ::
      (.real .all) ::
      (.real .all) ::
      (.real .all) ::
      (.real .all) ::
      (.real .all) ::
      context) :=
  Environment.push (head := .unit)
    (Environment.push (head := (.real .positive))
      (Environment.push (head := (.real .all)) (coordinates environment first second x y)
        (.finite radius))
      (.finite radius))
    unitSlot

/-- Actual source-expression reads establish the full rounded radius pipeline,
then the same selected radius certifies the factor. No radius-floor or
whole-factor-success assumption occurs. Native/primitive agreement is separate. -/
@[trust_claim] theorem source_prefix_factor {context : Ctx} (model : Binary64.Polar.Rounding)
    (environment : Environment context) (first second x y radius : Rat)
    (unitSlot : Binary64.Polar.Value) (firstGrid : Binary64.Grid first)
    (secondGrid : Binary64.Grid second)
    (xSource : Val ((.real .all) :: (.real .all) :: context) (.real .all))
    (ySource : Val ((.real .all) :: (.real .all) :: (.real .all) :: context) (.real .all))
    (radiusSource : Val ((.real .all) :: (.real .all) :: (.real .all) :: (.real .all) :: context)
      (.real .all))
    (factorSource : Val
      (.unit ::
        (.real .positive) ::
        (.real .all) ::
        (.real .all) ::
        (.real .all) ::
        (.real .all) ::
        (.real .all) ::
        context)
      (.real .all))
    (checkedX : Lower.Fragment.PolarCertificate.centeredAt 1 xSource = true)
    (checkedY : Lower.Fragment.PolarCertificate.centeredAt 1 ySource = true)
    (checkedRadius : Lower.Fragment.PolarCertificate.squaredRadius radiusSource = true)
    (checkedFactor : Lower.Fragment.PolarCertificate.factorAt 1 factorSource = true)
    (readX : scalar model xSource (inputs environment first second) = some (.finite x))
    (readY : scalar model ySource
        (Environment.push (head := (.real .all)) (inputs environment first second) (.finite x)) =
      some (.finite y))
    (readRadius : scalar model radiusSource (coordinates environment first second x y) =
      some (.finite radius))
    (positive : Binary64.Polar.positiveTag (.finite radius) = true) (below : radius < 1) :
    ∃ result,
      scalar model factorSource (accepted environment first second x y radius unitSlot) =
          some (.finite result) ∧
        Binary64.Polar.FiniteValue result ∧
        Binary64.Polar.power (-1073) ≤ result ∧
        result ≤ Binary64.Polar.power 209 ∧
        Binary64.Polar.positiveTag (.finite result) = true := by
  have sourceX := centered_source_read model (inputs environment first second) (Var.tail Var.head)
    first rfl xSource checkedX
  rw [model.center_exact firstGrid] at sourceX
  have sameX : x = 2 * first - 1 :=
    (Binary64.Polar.Value.finite.inj (Option.some.inj (sourceX.symm.trans readX))).symm
  have sourceY := centered_source_read model
    (Environment.push (head := (.real .all)) (inputs environment first second) (.finite x))
    (Var.tail Var.head) second rfl ySource checkedY
  rw [model.center_exact secondGrid] at sourceY
  have sameY : y = 2 * second - 1 :=
    (Binary64.Polar.Value.finite.inj (Option.some.inj (sourceY.symm.trans readY))).symm
  subst x
  subst y
  have sourceRadius := radius_source_read model
    (coordinates environment first second (2 * first - 1) (2 * second - 1)) (Var.tail Var.head)
    Var.head (2 * first - 1) (2 * second - 1) rfl rfl rfl rfl radiusSource checkedRadius
  have pipeline : scalar model radiusSource
        (coordinates environment first second (2 * first - 1) (2 * second - 1)) =
      some (model.radius first second) := by
    simpa only [Binary64.Polar.Rounding.radius, model.center_exact firstGrid,
      model.center_exact secondGrid, Binary64.Polar.Value.andThen] using sourceRadius
  have computed : model.radius first second = .finite radius :=
    Option.some.inj (pipeline.symm.trans readRadius)
  obtain ⟨result, factor, finite, lower, upper, tagged⟩ :=
    model.grid_factor_positive firstGrid secondGrid computed positive below
  have sourceFactor := factor_source_read model
    (accepted environment first second (2 * first - 1) (2 * second - 1) radius unitSlot)
    (Var.tail Var.head) radius rfl factorSource checkedFactor
  rw [factor] at sourceFactor
  exact ⟨result, sourceFactor, finite, lower, upper, tagged⟩

end PrimitiveReading

/-- Primitive support for the actual source fields under their real bind
prefix. Grid draws and primitive read equations are the conditional boundary;
the radius floor and finite-positive factor are conclusions. -/
def Arithmetic.Supported {context : Ctx} (arithmetic : Arithmetic context) : Prop :=
  ∀ (model : Binary64.Polar.Rounding) (environment : PrimitiveReading.Environment context)
    (first second x y radius : Rat) (unitSlot : Binary64.Polar.Value),
    Binary64.Grid first →
      Binary64.Grid second →
      PrimitiveReading.scalar model arithmetic.x
          (PrimitiveReading.inputs environment first second) = some (.finite x) →
      PrimitiveReading.scalar model arithmetic.y
          (PrimitiveReading.Environment.push (head := (.real .all))
            (PrimitiveReading.inputs environment first second) (.finite x)) = some (.finite y) →
      PrimitiveReading.scalar model arithmetic.radius
          (PrimitiveReading.coordinates environment first second x y) = some (.finite radius) →
      Binary64.Polar.positiveTag (.finite radius) = true →
      radius < 1 →
      ∃ result,
        PrimitiveReading.scalar model arithmetic.factor
              (PrimitiveReading.accepted environment first second x y radius unitSlot) =
            some (.finite result) ∧
          Binary64.Polar.FiniteValue result ∧
          Binary64.Polar.power (-1073) ≤ result ∧
          result ≤ Binary64.Polar.power 209 ∧
          Binary64.Polar.positiveTag (.finite result) = true

@[trust_claim] theorem Arithmetic.supported {context : Ctx} (arithmetic : Arithmetic context) :
    arithmetic.Supported := by
  intro model environment first second x y radius unitSlot firstGrid secondGrid readX readY readRadius positive below
  exact PrimitiveReading.source_prefix_factor model environment first second x y radius unitSlot
    firstGrid secondGrid arithmetic.x arithmetic.y arithmetic.radius arithmetic.factor
    arithmetic.x_checked arithmetic.y_checked arithmetic.radius_checked arithmetic.factor_checked
    readX readY readRadius positive below

/-- The successful recognizer's exact source identity and primitive-support
proof share the same extracted fields. Native implementation correspondence is
not asserted by this conditional theorem. -/
@[trust_claim] theorem check_supported {context : Ctx} {result : Ty}
    (code : Code context .sfin result) (found : Lower.Fragment.PolarCertificate.check code = true) :
    ∃ arithmetic, SourceSpine code arithmetic ∧ arithmetic.Supported := by
  obtain ⟨arithmetic, source⟩ := check_source code found
  exact ⟨arithmetic, source, arithmetic.supported⟩

end RePPL.Choir.Law.Polar

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
