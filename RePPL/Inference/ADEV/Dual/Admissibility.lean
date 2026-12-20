module
import RePPL.Meta.ArmEquations
import RePPL.Ch.Syntax.Type.WalkSimp
meta import Trust.Claim

public import RePPL.Inference.ADEV.Dual.Relation
public import RePPL.Ch.Surface.Derived.List
meta import RePPL.Meta.CoreSpecialization

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Dual.Admissibility

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base

variable {side : Side}

def Steady (side : Side) {context : Ctx} {α : Type} (reading : Env base context → α)
    (environment : Env base context) : Prop :=
  ∀ (curve : selection.Carrier → Env base context) (dual : Env base (Core.dualCtx context)),
    Relation.EnvRelated side context curve dual →
      curve zero = environment →
      Relation.LocallyConstant side fun step => reading (curve step)

@[trust_claim] theorem Steady.of_constant {context : Ctx} {α : Type}
    {reading : Env base context → α} (constant : ∀ first second, reading first = reading second)
    (environment : Env base context) : Steady side reading environment :=
  fun curve _ _ _ => NearZeroOn.of_forall fun step => constant (curve step) (curve zero)

def realOf : {element : Ty} → Numeric element → element.denote base → selection.Carrier
  | _, .real _ _, value => value.val

def ReduceAdmissible {shape : Shape} : Reduction → (Shape.Index shape → selection.Carrier) → Prop
  | .sum, _ => True
  | .prod, values => ∀ index, values index ≠ zero
  | .max, values =>
      (Shape.Index shape → False) ∨ ∃ best, ∀ index, index ≠ best → lt (values index) (values best)
  | .min, values =>
      (Shape.Index shape → False) ∨ ∃ best, ∀ index, index ≠ best → lt (values best) (values index)

def KinkFree : Side → Prop → Prop
  | .two, fact => fact
  | .right, _ => True

@[trust_claim] theorem KinkFree.imp {fact other : Prop} (implies : fact → other) :
    {side : Side} → KinkFree side fact → KinkFree side other
  | .two, holds => implies holds
  | .right, _ => True.intro

def UnaryOp.Admissible (side : Side) {context : Ctx} :
    {argument result : Ty} →
      UnaryOp argument result →
      Prop →
      (Env base context → argument.denote base) →
      Env base context →
      Prop
  | _, _, .widen _, operand, _, _ => operand
  | _, _, .clamp, operand, value, environment =>
      operand ∧
        KinkFree side
          ((value environment).val ≠ zero ∨
            Steady side (fun input => (value input).val) environment)
  | _, _, .classify .all, operand, _, _ => operand
  | _, _, .classify .nonneg, operand, value, environment =>
      operand ∧
        ((value environment).val ≠ zero ∨ Steady side (fun input => (value input).val) environment)
  | _, _, .classify .positive, operand, value, environment =>
      operand ∧
        ((value environment).val ≠ zero ∨ Steady side (fun input => (value input).val) environment)
  | _, _, .classify .nonzero, operand, value, environment =>
      operand ∧
        ((value environment).val ≠ zero ∨ Steady side (fun input => (value input).val) environment)
  | _, _, .classify .aboveMinusOne, operand, value, environment =>
      operand ∧
        ((value environment).val ≠ selection.ofRat (-1) ∨
          Steady side (fun input => (value input).val) environment)
  | _, _, .classify .unitInterval, operand, value, environment =>
      operand ∧ Steady side (fun input => base.classify .unitInterval (value input).val) environment
  | _, _, .sqrt (d := d) (r := r) row, operand, value, environment => by
      cases d <;> cases r <;> cases row
      · exact operand ∧ (lt zero (value environment).val ∨ Steady side value environment)
      · exact operand
  | _, _, .exp, operand, _, _ => operand
  | _, _, .log, operand, _, _ => operand
  | _, _, .log1p, operand, _, _ => operand
  | _, _, .natToReal, operand, _, _ => operand
  | _, _, .natFloor, operand, value, environment =>
      operand ∧
        ((∀ n : Nat, (value environment).val ≠ base.rat ((n + 1 : Nat) : Rat)) ∨
          Steady side (fun input => base.natFloor (value input).val) environment)
  | _, _, .neg, operand, _, _ => operand
  | _, _, .lgamma, operand, value, environment =>
      operand ∧ Steady side (fun input => base.lgamma (value input)) environment
  | _, _, .sin, operand, _, _ => operand
  | _, _, .cos, operand, _, _ => operand
  | _, _, .atan, operand, _, _ => operand
  | _, _, .normalCdf, operand, value, environment =>
      operand ∧ Steady side (fun input => UnaryOp.eval base .normalCdf (value input)) environment
  | _, _, .logNormalCdf, operand, _, _ => operand
  | _, _, .tanh, operand, _, _ => operand
  | _, _, .logistic, operand, value, environment =>
      operand ∧ Steady side (fun input => UnaryOp.eval base .logistic (value input)) environment

def BinaryOp.Admissible (side : Side) {context : Ctx} :
    {left right result : Ty} →
      BinaryOp left right result →
      Prop →
      Prop →
      (Env base context → left.denote base) →
      (Env base context → right.denote base) →
      Env base context →
      Prop
  | _, _, _, .add _, first, second, _, _, _ => first ∧ second
  | _, _, _, .mul _, first, second, _, _, _ => first ∧ second
  | _, _, _, .sub, first, second, _, _, _ => first ∧ second
  | _, _, _, .div _, first, second, _, _, _ => first ∧ second
  | _, _, _, .lt .unitInterval, first, second, _, _, _ => first ∧ second
  | _, _, _, .lt _, first, second, leftValue, rightValue, environment =>
      first ∧
        second ∧
        ((leftValue environment).val ≠ (rightValue environment).val ∨
          Steady side (fun input => base.lt (leftValue input).val (rightValue input).val)
            environment)
  | _, _, _, .natEq, first, second, _, _, _ => first ∧ second
  | _, _, _, .natAdd, first, second, _, _, _ => first ∧ second
  | _, _, _, .natSub, first, second, _, _, _ => first ∧ second
  | _, _, _, .natMul, first, second, _, _, _ => first ∧ second
  | _, _, _, .natDiv, first, second, _, _, _ => first ∧ second
  | _, _, _, .natMod, first, second, _, _, _ => first ∧ second
  | _, _, _, .natLt, first, second, _, _, _ => first ∧ second

noncomputable abbrev liftHead {outer context : Ctx} {head : Ty}
    (lift : Env base outer → Env base context) :
    Env base (head :: outer) → Env base (head :: context) :=
  fun environment => (environment.1, lift environment.2)

noncomputable def armLeft {outer context : Ctx} {left right : Ty}
    (lift : Env base outer → Env base context) (scrutinee : context ⊢ left ⊕ right)
    (pure : Pure scrutinee) (inhabited : Nonempty (left.denote base)) :
    Env base outer → Env base (left :: context) :=
  fun environment =>
    ((scrutinee.eval base pure (lift environment)).elim id fun _ => Classical.choice inhabited,
      lift environment)

noncomputable def armRight {outer context : Ctx} {left right : Ty}
    (lift : Env base outer → Env base context) (scrutinee : context ⊢ left ⊕ right)
    (pure : Pure scrutinee) (inhabited : Nonempty (right.denote base)) :
    Env base outer → Env base (right :: context) :=
  fun environment =>
    ((scrutinee.eval base pure (lift environment)).elim (fun _ => Classical.choice inhabited) id,
      lift environment)

structure OuterView (side : Side) {context : Ctx} (curve : selection.Carrier → Env base context)
    where
  {outer : Ctx}
  lift : Env base outer → Env base context
  outerCurve : selection.Carrier → Env base outer
  outerDual : Env base (Core.dualCtx outer)
  related : Relation.EnvRelated side outer outerCurve outerDual
  agree : Relation.AgreeNear side curve fun step => lift (outerCurve step)

def OuterView.self {context : Ctx} {curve : selection.Carrier → Env base context}
    {dual : Env base (Core.dualCtx context)}
    (related : Relation.EnvRelated side context curve dual) : OuterView side curve where
  lift := fun environment => environment
  outerCurve := curve
  outerDual := dual
  related := related
  agree := NearZeroOn.of_forall fun _ => rfl

theorem OuterView.steady {context : Ctx} {curve : selection.Carrier → Env base context}
    (view : OuterView side curve) {α : Type} {reading : Env base context → α}
    (steady : Steady side (fun outer => reading (view.lift outer)) (view.outerCurve zero)) :
    Relation.LocallyConstant side fun step => reading (curve step) := by
  have along := steady view.outerCurve view.outerDual view.related rfl
  have start := NearZeroOn.at_zero view.agree
  refine NearZeroOn.mono (NearZeroOn.and view.agree along) fun step both => ?_
  have equal : curve step = view.lift (view.outerCurve step) := both.1
  have constant : reading (view.lift (view.outerCurve step)) =
      reading (view.lift (view.outerCurve zero)) := both.2
  show reading (curve step) = reading (curve zero)
  rw [equal, constant, start]

noncomputable def OuterView.extend {context : Ctx} {curve : selection.Carrier → Env base context}
    (view : OuterView side curve) {head : Ty} {input : selection.Carrier → head.denote base}
    {dualInput : (Core.dualTy head).denote base}
    (inputRelated : Relation.Related side head input dualInput) :
    OuterView side (context := head :: context) fun step => (input step, curve step) where
  outer := head :: view.outer
  lift := liftHead view.lift
  outerCurve := fun step => (input step, view.outerCurve step)
  outerDual := (dualInput, view.outerDual)
  related := ⟨inputRelated, view.related⟩
  agree := NearZeroOn.mono view.agree fun _ equal => congrArg (Prod.mk _) equal

noncomputable def OuterView.armLeft {context : Ctx} {curve : selection.Carrier → Env base context}
    (view : OuterView side curve) {left right : Ty} (scrutinee : context ⊢ left ⊕ right)
    (pure : Pure scrutinee) {branch : selection.Carrier → left.denote base}
    (near : NearZeroOn side fun step =>
      scrutinee.eval base pure (curve step) = Sum.inl (branch step)) :
    OuterView side (context := left :: context) fun step => (branch step, curve step) where
  outer := view.outer
  lift := Admissibility.armLeft view.lift scrutinee pure ⟨branch zero⟩
  outerCurve := view.outerCurve
  outerDual := view.outerDual
  related := view.related
  agree := NearZeroOn.mono (NearZeroOn.and view.agree near) fun step both => by
    have equal : curve step = view.lift (view.outerCurve step) := both.1
    have taken : scrutinee.eval base pure (curve step) = Sum.inl (branch step) := both.2
    show (branch step, curve step) =
      ((scrutinee.eval base pure (view.lift (view.outerCurve step))).elim id fun _ =>
          Classical.choice ⟨branch zero⟩,
        view.lift (view.outerCurve step))
    rw [← equal, taken]
    rfl

noncomputable def OuterView.armRight {context : Ctx} {curve : selection.Carrier → Env base context}
    (view : OuterView side curve) {left right : Ty} (scrutinee : context ⊢ left ⊕ right)
    (pure : Pure scrutinee) {branch : selection.Carrier → right.denote base}
    (near : NearZeroOn side fun step =>
      scrutinee.eval base pure (curve step) = Sum.inr (branch step)) :
    OuterView side (context := right :: context) fun step => (branch step, curve step) where
  outer := view.outer
  lift := Admissibility.armRight view.lift scrutinee pure ⟨branch zero⟩
  outerCurve := view.outerCurve
  outerDual := view.outerDual
  related := view.related
  agree := NearZeroOn.mono (NearZeroOn.and view.agree near) fun step both => by
    have equal : curve step = view.lift (view.outerCurve step) := both.1
    have taken : scrutinee.eval base pure (curve step) = Sum.inr (branch step) := both.2
    show (branch step, curve step) =
      ((scrutinee.eval base pure (view.lift (view.outerCurve step))).elim
          (fun _ => Classical.choice ⟨branch zero⟩) id,
        view.lift (view.outerCurve step))
    rw [← equal, taken]
    rfl

theorem OuterView.start {context : Ctx} {curve : selection.Carrier → Env base context}
    (view : OuterView side curve) : view.lift (view.outerCurve zero) = curve zero :=
  (NearZeroOn.at_zero view.agree).symm

def AdmissibleVia (side : Side) :
    {outer context : Ctx} →
      {judgment : Judgment} →
      (Env base outer → Env base context) →
      (phrase : Phrase context judgment) →
      Pure phrase →
      Env base outer →
      Prop
  | _, _, _, _, .var _, _, _ => True
  | _, _, _, _, .unit, _, _ => True
  | _, _, _, lift, .atomEq left right, pure, environment =>
      AdmissibleVia side lift left (Pure.left pure) environment ∧
        AdmissibleVia side lift right (Pure.right pure) environment
  | _, _, _, lift, .indexEq left right, pure, environment =>
      AdmissibleVia side lift left (Pure.left pure) environment ∧
        AdmissibleVia side lift right (Pure.right pure) environment
  | _, _, _, lift, .indexArith _ left right, pure, environment =>
      AdmissibleVia side lift left (Pure.left pure) environment ∧
        AdmissibleVia side lift right (Pure.right pure) environment
  | _, _, _, _, .nullary _, _, _ => True
  | _, _, _, _, .literal _ _, _, _ => True
  | _, _, _, lift, .pair left right, pure, environment =>
      AdmissibleVia side lift left (Pure.left pure) environment ∧
        AdmissibleVia side lift right (Pure.right pure) environment
  | _, _, _, lift, .projectFirst child, pure, environment =>
      AdmissibleVia side lift child (Pure.right (Pure.right pure)) environment
  | _, _, _, lift, .projectSecond child, pure, environment =>
      AdmissibleVia side lift child (Pure.right (Pure.right pure)) environment
  | _, _, _, lift, .inl child, pure, environment =>
      AdmissibleVia side lift child (Pure.right (Pure.right pure)) environment
  | _, _, _, lift, .inr child, pure, environment =>
      AdmissibleVia side lift child (Pure.right (Pure.right pure)) environment
  | _, _, _, lift, .valueSumCases scrutinee left right, pure, environment =>
      AdmissibleVia side lift scrutinee (Pure.left pure) environment ∧
        (∀ value,
          scrutinee.eval base (Pure.left pure) (lift environment) = Sum.inl value →
            AdmissibleVia side (armLeft lift scrutinee (Pure.left pure) ⟨value⟩) left
              (Pure.left (Pure.right pure)) environment) ∧
        (∀ value,
          scrutinee.eval base (Pure.left pure) (lift environment) = Sum.inr value →
            AdmissibleVia side (armRight lift scrutinee (Pure.left pure) ⟨value⟩) right
              (Pure.right (Pure.right pure)) environment)
  | _, _, _, lift, .lam (argument := argument) body, pure, environment =>
      ∀ input : argument.denote base,
        AdmissibleVia side (liftHead lift) body (Pure.right (Pure.right pure)) (input, environment)
  | _, _, _, lift, .app function argument, pure, environment =>
      AdmissibleVia side lift function (Pure.left pure) environment ∧
        AdmissibleVia side lift argument (Pure.right pure) environment
  | _, _, _, lift, .ite condition left right, pure, environment =>
      AdmissibleVia side lift condition (Pure.left pure) environment ∧
        (condition.eval base (Pure.left pure) (lift environment) = true →
          AdmissibleVia side lift left (Pure.left (Pure.right pure)) environment) ∧
        (condition.eval base (Pure.left pure) (lift environment) = false →
          AdmissibleVia side lift right (Pure.right (Pure.right pure)) environment)
  | _, _, _, lift, .unary op child, pure, environment =>
      UnaryOp.Admissible side op (AdmissibleVia side lift child pure environment)
        (fun outer => child.eval base pure (lift outer)) environment
  | _, _, _, lift, .binary op left right, pure, environment =>
      BinaryOp.Admissible side op (AdmissibleVia side lift left (Pure.left pure) environment)
        (AdmissibleVia side lift right (Pure.right pure) environment)
        (fun outer => left.eval base (Pure.left pure) (lift outer))
        (fun outer => right.eval base (Pure.right pure) (lift outer)) environment
  | _, _, _, lift, .reduce op numeric tensor, pure, environment =>
      AdmissibleVia side lift tensor pure environment ∧ ReduceAdmissible op fun index =>
        realOf numeric (tensor.eval base pure (lift environment) index)
  | _, _, _, lift, .tabulate (shape := shape) body, pure, environment =>
      ∀ index : Shape.Index shape, AdmissibleVia side (liftHead lift) body pure (index, environment)
  | _, _, _, lift, .tensorIndex tensor index, pure, environment =>
      AdmissibleVia side lift tensor (Pure.left pure) environment ∧
        AdmissibleVia side lift index (Pure.right pure) environment
  | _, _, _, lift, .dotGeneral _ _ _ lhs rhs, pure, environment =>
      AdmissibleVia side lift lhs (Pure.left pure) environment ∧
        AdmissibleVia side lift rhs (Pure.right pure) environment
  | _, _, _, lift, .scatterAdd _ baseTensor indices updates, pure, environment =>
      AdmissibleVia side lift baseTensor (Pure.left pure) environment ∧
        AdmissibleVia side lift indices (Pure.left (Pure.right pure)) environment ∧
        AdmissibleVia side lift updates (Pure.right (Pure.right pure)) environment
  | _, _, _, lift, .roll child, pure, environment =>
      AdmissibleVia side lift child (Pure.right pure) environment
  | _, _, _, lift, .unroll child _, pure, environment =>
      AdmissibleVia side lift child (Pure.right pure) environment
  | _, _, _, lift, .fold algebra tree _, pure, environment =>
      AdmissibleVia side lift algebra (Pure.left (Pure.right pure)) environment ∧
        AdmissibleVia side lift tree (Pure.right (Pure.right pure)) environment
  | _, _, _, _, .thunk _, _, _ => True
  | _, _, _, _, .argsNil, _, _ => True
  | _, _, _, _, .argsCons _ _, _, _ => True
  | _, _, _, _, .ret _, _, _ => True
  | _, _, _, _, .prim _ _, _, _ => True
  | _, _, _, _, .lift _, _, _ => True
  | _, _, _, _, .bind _ _, _, _ => True
  | _, _, _, _, .score _, _, _ => True
  | _, _, _, _, .sumCases _ _ _, _, _ => True
  | _, _, _, _, .superpose _ _, _, _ => True
  | _, _, _, _, .mem _ _, _, _ => True
  | _, _, _, _, .memRec _ _ _ _, _, _ => True
  | _, _, _, _, .vmap _ _, _, _ => True
  | _, _, _, _, .force _, _, _ => True
  | _, _, _, _, .promote _, _, _ => True
  | _, _, _, _, .fail, _, _ => True
  | _, _, _, _, .fix _ _, _, _ => True
  | _, _, _, _, .rankFix _ _ _ _, _, _ => True
  | _, _, _, _, .foldM _ _ _, _, _ => True
  | _, _, _, _, .normalizeTotal _, _, _ => True
termination_by structural _ _ _ _ phrase => phrase

arm_equations AdmissibleVia

structure EnvTransport (side : Side) (source target : Ctx) where
  apply : Env base target → Env base source
  dual : Env base (Core.dualCtx target) → Env base (Core.dualCtx source)
  related : ∀ (curve : selection.Carrier → Env base target)
    (input : Env base (Core.dualCtx target)), Relation.EnvRelated side target curve input →
      Relation.EnvRelated side source (fun step => apply (curve step)) (dual input)

noncomputable def EnvTransport.lift {source target : Ctx}
    (transport : EnvTransport side source target) (head : Ty) :
    EnvTransport side (head :: source) (head :: target) where
  apply := liftHead transport.apply
  dual := fun input => (input.1, transport.dual input.2)
  related := fun curve input related =>
    ⟨related.1, transport.related (fun step => (curve step).2) input.2 related.2⟩

def EnvTransport.tail (context : Ctx) (head : Ty) :
    EnvTransport side context (head :: context) where
  apply := Prod.snd
  dual := Prod.snd
  related := fun _ _ related => related.2

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.EnvRelated.rename :
    {source target : Ctx} →
      (rename : Renaming source target) →
      (curve : selection.Carrier → Env base target) →
      (dual : Env base (Core.dualCtx target)) →
      Relation.EnvRelated side target curve dual →
      Relation.EnvRelated side source (fun step => rename.eval base (curve step))
        (Renaming.eval base (Core.dualRenaming rename) dual)
  | [], _, _, _, _, _ => True.intro
  | _ :: _, _, rename, curve, dual, related =>
      ⟨Relation.EnvRelated.get (rename .head) related,
        Relation.EnvRelated.rename (fun boundVar => rename (.tail boundVar)) curve dual related⟩

noncomputable def EnvTransport.rename {source target : Ctx} (rename : Renaming source target) :
    EnvTransport side source target where
  apply := rename.eval base
  dual := Renaming.eval base (Core.dualRenaming rename)
  related := Relation.EnvRelated.rename rename

theorem Steady.pullback {source target : Ctx} {α : Type}
    (transport : EnvTransport side source target) {reading : Env base source → α}
    {environment : Env base target} (steady : Steady side reading (transport.apply environment)) :
    Steady side (fun input => reading (transport.apply input)) environment := by
  intro curve dual related start
  exact steady (fun step => transport.apply (curve step)) (transport.dual dual)
    (transport.related curve dual related) (congrArg transport.apply start)

theorem UnaryOp.Admissible.pullback {source target : Ctx} {argument result : Ty}
    (transport : EnvTransport side source target) (op : UnaryOp argument result)
    {operand other : Prop} (implies : operand → other)
    {value : Env base source → argument.denote base} {environment : Env base target} :
    UnaryOp.Admissible side op operand value (transport.apply environment) →
      UnaryOp.Admissible side op other (fun input => value (transport.apply input))
        environment := by
  cases op with
  | widen | exp | log | log1p | natToReal | neg | sin | cos | atan | logNormalCdf | tanh => exact implies
  | clamp =>
      exact fun holds =>
        ⟨implies holds.1,
          KinkFree.imp (Or.imp_right fun steady => Steady.pullback transport steady) holds.2⟩
  | classify domain =>
      cases domain with
      | all => exact implies
      | nonneg | positive | nonzero | aboveMinusOne =>
          exact fun holds =>
            ⟨implies holds.1, holds.2.imp_right fun steady => Steady.pullback transport steady⟩
      | unitInterval => exact fun holds => ⟨implies holds.1, Steady.pullback transport holds.2⟩
  | @sqrt domain result row =>
      cases domain <;> cases result <;> cases row
      · exact fun holds =>
          ⟨implies holds.1, holds.2.imp_right fun steady => Steady.pullback transport steady⟩
      · exact implies
  | natFloor =>
      exact fun holds =>
        ⟨implies holds.1, holds.2.imp_right fun steady => Steady.pullback transport steady⟩
  | lgamma | normalCdf | logistic => exact fun holds => ⟨implies holds.1, Steady.pullback transport holds.2⟩

theorem BinaryOp.Admissible.pullback {source target : Ctx} {left right result : Ty}
    (transport : EnvTransport side source target) (op : BinaryOp left right result)
    {first second otherFirst otherSecond : Prop} (firstImplies : first → otherFirst)
    (secondImplies : second → otherSecond) {leftValue : Env base source → left.denote base}
    {rightValue : Env base source → right.denote base} {environment : Env base target} :
    BinaryOp.Admissible side op first second leftValue rightValue (transport.apply environment) →
      BinaryOp.Admissible side op otherFirst otherSecond
        (fun input => leftValue (transport.apply input))
        (fun input => rightValue (transport.apply input)) environment := by
  cases op with
  | add | mul | sub | div | natEq | natAdd | natSub | natMul | natDiv | natMod | natLt =>
      exact fun holds => ⟨firstImplies holds.1, secondImplies holds.2⟩
  | lt domain =>
      cases domain with
      | unitInterval => exact fun holds => ⟨firstImplies holds.1, secondImplies holds.2⟩
      | all | nonneg | positive | nonzero | aboveMinusOne =>
          exact fun holds =>
            ⟨firstImplies holds.1, secondImplies holds.2.1,
              holds.2.2.imp_right fun steady => Steady.pullback transport steady⟩

private theorem eval_rename_value {source target : Ctx} {ty : Ty} (value : source ⊢ ty)
    (rename : Renaming source target) (renamedPure : Pure (value.rename rename))
    (environment : Env base target) :
    (value.rename rename).eval base renamedPure environment =
      value.eval base ((value.admitted_rename rename).symm.trans renamedPure)
        (rename.eval base environment) :=
  congrFun (Phrase.eval_rename base value rename renamedPure) environment

private theorem rename_liftHead {outer source target : Ctx} {head : Ty}
    (rename : Renaming source target) (lift : Env base outer → Env base target) :
    (fun environment => Renaming.eval base rename.lift (liftHead (head := head) lift environment)) =
      liftHead (fun environment => rename.eval base (lift environment)) := by
  funext environment
  exact Renaming.eval_lift base rename environment.1 (lift environment.2)

private theorem rename_armLeft {outer source target : Ctx} {left right : Ty}
    (rename : Renaming source target) (lift : Env base outer → Env base target)
    (scrutinee : source ⊢ left ⊕ right) (renamedPure : Pure (scrutinee.rename rename))
    (inhabited : Nonempty (left.denote base)) :
    (fun environment =>
        Renaming.eval base rename.lift
          (armLeft lift (scrutinee.rename rename) renamedPure inhabited environment)) =
      armLeft (fun environment => rename.eval base (lift environment)) scrutinee
        ((scrutinee.admitted_rename rename).symm.trans renamedPure) inhabited := by
  funext environment
  simp only [armLeft, Renaming.eval_lift, eval_rename_value]

private theorem rename_armRight {outer source target : Ctx} {left right : Ty}
    (rename : Renaming source target) (lift : Env base outer → Env base target)
    (scrutinee : source ⊢ left ⊕ right) (renamedPure : Pure (scrutinee.rename rename))
    (inhabited : Nonempty (right.denote base)) :
    (fun environment =>
        Renaming.eval base rename.lift
          (armRight lift (scrutinee.rename rename) renamedPure inhabited environment)) =
      armRight (fun environment => rename.eval base (lift environment)) scrutinee
        ((scrutinee.admitted_rename rename).symm.trans renamedPure) inhabited := by
  funext environment
  simp only [armRight, Renaming.eval_lift, eval_rename_value]

set_option backward.isDefEq.respectTransparency false in
theorem AdmissibleVia.rename_iff {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) :
    ∀ {target outer : Ctx} (rename : Renaming source target)
      (lift : Env base outer → Env base target) (renamedPure : Pure (phrase.rename rename))
      (environment : Env base outer),
      AdmissibleVia side lift (phrase.rename rename) renamedPure environment ↔
        AdmissibleVia side (fun input => rename.eval base (lift input)) phrase
          ((phrase.admitted_rename rename).symm.trans renamedPure) environment := by
  induction phrase <;>
    intros <;>
    simp_all only [phrase_walk, AdmissibleVia, eval_rename_value, rename_liftHead, rename_armLeft,
      rename_armRight]

theorem AdmissibleVia.pullback {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    ∀ {source target : Ctx} (lift : Env base source → Env base context)
      (transport : EnvTransport side source target) (pure : Pure phrase)
      (environment : Env base target),
      AdmissibleVia side lift phrase pure (transport.apply environment) →
        AdmissibleVia side (fun input => lift (transport.apply input)) phrase pure environment := by
  induction phrase <;> intros source target lift transport pure environment holds
  all_goals simp only [AdmissibleVia] at holds ⊢
  all_goals try trivial
  case atomEq left right leftIH rightIH =>
    exact ⟨leftIH _ _ _ _ holds.1, rightIH _ _ _ _ holds.2⟩
  case indexEq left right leftIH rightIH =>
    exact ⟨leftIH _ _ _ _ holds.1, rightIH _ _ _ _ holds.2⟩
  case indexArith op left right leftIH rightIH =>
    exact ⟨leftIH _ _ _ _ holds.1, rightIH _ _ _ _ holds.2⟩
  case pair left right leftIH rightIH =>
    exact ⟨leftIH _ _ _ _ holds.1, rightIH _ _ _ _ holds.2⟩
  case projectFirst child childIH => exact childIH _ _ _ _ holds
  case projectSecond child childIH => exact childIH _ _ _ _ holds
  case inl child childIH => exact childIH _ _ _ _ holds
  case inr child childIH => exact childIH _ _ _ _ holds
  case valueSumCases scrutinee left right scrutineeIH leftIH rightIH =>
    exact ⟨scrutineeIH _ _ _ _ holds.1,
      fun value taken => leftIH _ _ _ _ (holds.2.1 value taken),
      fun value taken => rightIH _ _ _ _ (holds.2.2 value taken)⟩
  case lam body bodyIH =>
    intro input
    exact bodyIH (liftHead lift) (transport.lift _) _ (input, environment) (holds input)
  case app function argument functionIH argumentIH =>
    exact ⟨functionIH _ _ _ _ holds.1, argumentIH _ _ _ _ holds.2⟩
  case ite condition left right conditionIH leftIH rightIH =>
    exact ⟨conditionIH _ _ _ _ holds.1,
      fun taken => leftIH _ _ _ _ (holds.2.1 taken),
      fun taken => rightIH _ _ _ _ (holds.2.2 taken)⟩
  case unary op child childIH =>
    exact UnaryOp.Admissible.pullback transport op (childIH _ _ _ _) holds
  case binary op left right leftIH rightIH =>
    exact BinaryOp.Admissible.pullback transport op (leftIH _ _ _ _) (rightIH _ _ _ _) holds
  case reduce op numeric tensor tensorIH => exact ⟨tensorIH _ _ _ _ holds.1, holds.2⟩
  case tabulate body bodyIH =>
    intro index
    exact bodyIH (liftHead lift) (transport.lift _) _ (index, environment) (holds index)
  case tensorIndex tensor index tensorIH indexIH =>
    exact ⟨tensorIH _ _ _ _ holds.1, indexIH _ _ _ _ holds.2⟩
  case dotGeneral spec numeric valid lhs rhs lhsIH rhsIH =>
    exact ⟨lhsIH _ _ _ _ holds.1, rhsIH _ _ _ _ holds.2⟩
  case scatterAdd numeric baseTensor indices updates baseIH indicesIH updatesIH =>
    exact ⟨baseIH _ _ _ _ holds.1, indicesIH _ _ _ _ holds.2.1, updatesIH _ _ _ _ holds.2.2⟩
  case roll child childIH => exact childIH _ _ _ _ holds
  case unroll child same childIH => exact childIH _ _ _ _ holds
  case fold algebra tree same algebraIH treeIH =>
    exact ⟨algebraIH _ _ _ _ holds.1, treeIH _ _ _ _ holds.2⟩

theorem AdmissibleVia.weaken {outer context : Ctx} {judgment : Judgment}
    (lift : Env base outer → Env base context) (phrase : Phrase context judgment) (bound : Ty)
    (pure : Pure phrase) (weakenedPure : Pure (phrase.weaken bound)) (environment : Env base outer)
    (input : bound.denote base) (holds : AdmissibleVia side lift phrase pure environment) :
    AdmissibleVia side (liftHead lift) (phrase.weaken bound) weakenedPure (input, environment) := by
  apply (AdmissibleVia.rename_iff phrase (Renaming.weaken bound) (liftHead lift) weakenedPure
    (input, environment)).2
  simpa only [Renaming.eval_weaken, EnvTransport.tail] using AdmissibleVia.pullback phrase lift
    (EnvTransport.tail outer bound) pure (input, environment) holds

theorem AdmissibleVia.listNil {outer context : Ctx} {element : Ty}
    (lift : Env base outer → Env base context) (pure : Pure (Phrase.listNil (element := element)))
    (environment : Env base outer) : AdmissibleVia side lift Phrase.listNil pure environment := by
  trivial

theorem AdmissibleVia.listCons {outer context : Ctx} {element : Ty}
    (lift : Env base outer → Env base context) (head : context ⊢ element)
    (tail : context ⊢ .list element) (pure : Pure (Phrase.listCons head tail))
    (environment : Env base outer)
    (holds : AdmissibleVia side lift head
        ((Surface.Derived.List.consValue_pure_iff head tail).mp pure).1 environment ∧
      AdmissibleVia side lift tail ((Surface.Derived.List.consValue_pure_iff head tail).mp pure).2
        environment) : AdmissibleVia side lift (Phrase.listCons head tail) pure environment := by
  exact holds

theorem AdmissibleVia.listView {outer context : Ctx} {element : Ty}
    (lift : Env base outer → Env base context) (values : context ⊢ .list element)
    (pure : Pure (Phrase.listView values)) (environment : Env base outer)
    (holds : AdmissibleVia side lift values (Pure.right pure) environment) :
    AdmissibleVia side lift (Phrase.listView values) pure environment := by
  exact holds

theorem AdmissibleVia.listFold {outer context : Ctx} {element result : Ty}
    (lift : Env base outer → Env base context) (step : context ⊢ element → result → result)
    (initial : context ⊢ result) (values : context ⊢ .list element)
    (pure : Pure (Phrase.listFold step initial values)) (environment : Env base outer)
    (holds : AdmissibleVia side lift step
        ((Surface.Derived.List.foldValue_pure_iff step initial values).mp pure).1 environment ∧
      AdmissibleVia side lift initial
        ((Surface.Derived.List.foldValue_pure_iff step initial values).mp pure).2.1 environment ∧
      AdmissibleVia side lift values
        ((Surface.Derived.List.foldValue_pure_iff step initial values).mp pure).2.2 environment) :
    AdmissibleVia side lift (Phrase.listFold step initial values) pure environment := by
  change ((∀ stepInput, ∀ initialInput, _) ∧ _) ∧ _
  refine ⟨⟨?_, holds.1⟩, holds.2.1⟩
  intro stepInput initialInput
  change AdmissibleVia side _ _ _ _ ∧ AdmissibleVia side _ _ _ _
  constructor
  · simp only [AdmissibleVia, and_self, implies_true]
  · have valuesPure := ((Surface.Derived.List.foldValue_pure_iff step initial values).mp pure).2.2
    have firstPure : Pure (values.weaken (.arrow element (.arrow result result))) :=
      (values.admitted_rename (Renaming.weaken (.arrow element (.arrow result result)))).trans
        valuesPure
    have secondPure : Pure
        ((values.weaken (.arrow element (.arrow result result))).weaken result) :=
      ((values.weaken (.arrow element (.arrow result result))).admitted_rename
          (Renaming.weaken result)).trans
        firstPure
    exact AdmissibleVia.weaken _ _ result firstPure secondPure _ initialInput
      (AdmissibleVia.weaken lift values (.arrow element (.arrow result result)) valuesPure firstPure
        environment stepInput holds.2.2)

abbrev Admissible (side : Side) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (pure : Pure phrase) (environment : Env base context) :
    Prop :=
  AdmissibleVia side (fun environment => environment) phrase pure environment

theorem Admissible.rename {source target : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) (rename : Renaming source target) (pure : Pure phrase)
    (renamedPure : Pure (phrase.rename rename)) (environment : Env base target)
    (holds : Admissible side phrase pure (rename.eval base environment)) :
    Admissible side (phrase.rename rename) renamedPure environment := by
  apply (AdmissibleVia.rename_iff phrase rename (fun input => input) renamedPure environment).2
  exact AdmissibleVia.pullback phrase (fun input => input) (EnvTransport.rename rename) pure
    environment holds

theorem Admissible.weaken {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment)
    (bound : Ty) (pure : Pure phrase) (weakenedPure : Pure (phrase.weaken bound))
    (environment : Env base context) (input : bound.denote base)
    (holds : Admissible side phrase pure environment) :
    Admissible side (phrase.weaken bound) weakenedPure (input, environment) := by
  apply Admissible.rename phrase (Renaming.weaken bound) pure weakenedPure (input, environment)
  simpa only [Renaming.eval_weaken] using holds

theorem Admissible.listNil {context : Ctx} {element : Ty}
    (pure : Pure (Phrase.listNil (context := context) (element := element)))
    (environment : Env base context) : Admissible side Phrase.listNil pure environment :=
  AdmissibleVia.listNil (fun input => input) pure environment

theorem Admissible.listCons {context : Ctx} {element : Ty} (head : context ⊢ element)
    (tail : context ⊢ .list element) (pure : Pure (Phrase.listCons head tail))
    (environment : Env base context)
    (holds : Admissible side head ((Surface.Derived.List.consValue_pure_iff head tail).mp pure).1
        environment ∧
      Admissible side tail ((Surface.Derived.List.consValue_pure_iff head tail).mp pure).2
        environment) : Admissible side (Phrase.listCons head tail) pure environment :=
  AdmissibleVia.listCons (fun input => input) head tail pure environment holds

theorem Admissible.listView {context : Ctx} {element : Ty} (values : context ⊢ .list element)
    (pure : Pure (Phrase.listView values)) (environment : Env base context)
    (holds : Admissible side values (Pure.right pure) environment) :
    Admissible side (Phrase.listView values) pure environment :=
  AdmissibleVia.listView (fun input => input) values pure environment holds

theorem Admissible.listFold {context : Ctx} {element result : Ty}
    (step : context ⊢ element → result → result) (initial : context ⊢ result)
    (values : context ⊢ .list element) (pure : Pure (Phrase.listFold step initial values))
    (environment : Env base context)
    (holds : Admissible side step
        ((Surface.Derived.List.foldValue_pure_iff step initial values).mp pure).1 environment ∧
      Admissible side initial
        ((Surface.Derived.List.foldValue_pure_iff step initial values).mp pure).2.1 environment ∧
      Admissible side values
        ((Surface.Derived.List.foldValue_pure_iff step initial values).mp pure).2.2 environment) :
    Admissible side (Phrase.listFold step initial values) pure environment :=
  AdmissibleVia.listFold (fun input => input) step initial values pure environment holds

theorem admissible_transport {context : Ctx} {ty : Ty} {side : Side} {value other : context ⊢ ty}
    (same : value = other) {pure : Pure value} {otherPure : Pure other}
    {environment : Env base context} (holds : Admissible side other otherPure environment) :
    Admissible side value pure environment := by
  subst same
  exact holds

end RePPL.Inference.ADEV.Dual.Admissibility
