import RePPL.Ag.Continuous.ADEV.Dual
import RePPL.Ch.Semantics.Build
import RePPL.Ch.Semantics.Renaming
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! The generated program of the continuous ADEV fold, with its interpretation.

For source code `c : Code Γ g τ` the fold generates one direct-style program
`dualCtx Γ ⊢ Prob (dualTy τ × Jet)`. It draws the dual of the result
together with the jet of the weight the source accumulated on the way, so the
program is a probability program whatever the grade of its source. A `score`
contributes the jet of its weight, a `bind` multiplies the two weight jets
with the product rule, and a `normalize` divides the weight jet by a supplied
jet of the source's mass. The generated code does not depend on the
continuation of its source, so each code index has one generated program, as
the appendix's `AdevCode(i)` asks.

`Generated` packages the program with an `Interpretation` of it, built
together: each combinator below takes the generated children and returns the
parent with its derivation. No combinator states what the program estimates.
That is the fold's relation, and its rules state their premises against it.

The generated values are dual values, and `dualValue` binds each real
operation's operand jets with a beta redex that the continuous build plan
leaves open. `dualPlan` is the dual's own measurability plan: it follows
`buildPlan` clause by clause on the source value and proves each redex's
measurability from its body's, which the build plan solves because a jet body
is a closed first-order term. It leaves open exactly the premises the build
plan leaves at the source, at an equality of atoms, an abstraction or an
application outside a memo table, a list fold, and a thunk.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous.ADEV

open Problib.Measure Problib.Measure.Real Problib.Real
open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Ch.Semantics.Build

/-! ### Measurability of dual values -/

/-- The carrier of a jet. -/
abbrev jetFirstOrder : FirstOrder Jet := .product .real .real

/-- The carrier of a pair of jets, the operand of a binary jet body. -/
abbrev jetPairFirstOrder : FirstOrder (ty% Jet × Jet) := .product jetFirstOrder jetFirstOrder

/-- The carrier of a positive jet. -/
abbrev positiveJetFirstOrder : FirstOrder PJet := .product .positive .real

/-- A beta redex is measurable when its body and its argument are. Its
evaluation is the body at the argument and the captured environment. -/
def unaryEvidence {context : Ctx} {argument result : Ty}
    {environment : FirstOrderContext context} {argumentType : FirstOrder argument}
    {resultType : FirstOrder result} {body : (context, argument) ⊢ result}
    {value : context ⊢ argument}
    (bodyEvidence :
      ValueEvidence (FirstOrderContext.cons argumentType environment) resultType body)
    (valueEvidence : ValueEvidence environment argumentType value) :
    ValueEvidence environment resultType (unary body value) where
  pure := Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨argumentType.total,
      Bool.and_eq_true_iff.mpr ⟨resultType.total, bodyEvidence.pure⟩⟩, valueEvidence.pure⟩
  measurable := MeasurableMap.comp bodyEvidence.measurable
    (Space.pair_measurable valueEvidence.measurable (MeasurableMap.identity environment.space))

/-- A binary jet site is measurable when its body and both operands are. -/
def binaryEvidence {context : Ctx} {left right result : Ty}
    {environment : FirstOrderContext context} {leftType : FirstOrder left}
    {rightType : FirstOrder right} {resultType : FirstOrder result}
    {body : (context, left × right) ⊢ result}
    {leftValue : context ⊢ left} {rightValue : context ⊢ right}
    (bodyEvidence : ValueEvidence
      (FirstOrderContext.cons (.product leftType rightType) environment) resultType body)
    (leftEvidence : ValueEvidence environment leftType leftValue)
    (rightEvidence : ValueEvidence environment rightType rightValue) :
    ValueEvidence environment resultType (binary body leftValue rightValue) :=
  unaryEvidence bodyEvidence
    ⟨_, ValueMeasurable.pair leftEvidence.measurable rightEvidence.measurable⟩

namespace Body

variable {context : Ctx}

/-- The build plan solves every jet body, which is closed and first order. -/
noncomputable def addEvidence (environment : FirstOrderContext context) :
    ValueEvidence (FirstOrderContext.cons jetPairFirstOrder environment) jetFirstOrder add :=
  (ValueEvidence.build? _ _ add).reconstruct (by repeat constructor)

noncomputable def subEvidence (environment : FirstOrderContext context) :
    ValueEvidence (FirstOrderContext.cons jetPairFirstOrder environment) jetFirstOrder sub :=
  (ValueEvidence.build? _ _ sub).reconstruct (by repeat constructor)

noncomputable def mulEvidence (environment : FirstOrderContext context) :
    ValueEvidence (FirstOrderContext.cons jetPairFirstOrder environment) jetFirstOrder mul :=
  (ValueEvidence.build? _ _ mul).reconstruct (by repeat constructor)

noncomputable def divEvidence (environment : FirstOrderContext context) :
    ValueEvidence (FirstOrderContext.cons jetPairFirstOrder environment) jetFirstOrder div :=
  (ValueEvidence.build? _ _ div).reconstruct (by repeat constructor)

noncomputable def negEvidence (environment : FirstOrderContext context) :
    ValueEvidence (FirstOrderContext.cons jetFirstOrder environment) jetFirstOrder neg :=
  (ValueEvidence.build? _ _ neg).reconstruct (by repeat constructor)

noncomputable def includePositiveEvidence (environment : FirstOrderContext context) :
    ValueEvidence (FirstOrderContext.cons (.product .positive .real) environment) jetFirstOrder
      includePositive :=
  (ValueEvidence.build? _ _ includePositive).reconstruct (by repeat constructor)

noncomputable def clampEvidence (environment : FirstOrderContext context) :
    ValueEvidence (FirstOrderContext.cons jetFirstOrder environment) jetFirstOrder clamp :=
  (ValueEvidence.build? _ _ clamp).reconstruct (by repeat constructor)

noncomputable def positiveAddEvidence (environment : FirstOrderContext context) :
    ValueEvidence (FirstOrderContext.cons (.product positiveJetFirstOrder positiveJetFirstOrder)
      environment) positiveJetFirstOrder positiveAdd :=
  (ValueEvidence.build? _ _ positiveAdd).reconstruct (by repeat constructor)

noncomputable def positiveAddNNRealEvidence (environment : FirstOrderContext context) :
    ValueEvidence (FirstOrderContext.cons (.product positiveJetFirstOrder jetFirstOrder)
      environment) positiveJetFirstOrder positiveAddNNReal :=
  (ValueEvidence.build? _ _ positiveAddNNReal).reconstruct (by repeat constructor)

noncomputable def positiveMulEvidence (environment : FirstOrderContext context) :
    ValueEvidence (FirstOrderContext.cons (.product positiveJetFirstOrder positiveJetFirstOrder)
      environment) positiveJetFirstOrder positiveMul :=
  (ValueEvidence.build? _ _ positiveMul).reconstruct (by repeat constructor)

noncomputable def positiveDivEvidence (environment : FirstOrderContext context) :
    ValueEvidence (FirstOrderContext.cons (.product positiveJetFirstOrder positiveJetFirstOrder)
      environment) positiveJetFirstOrder positiveDiv :=
  (ValueEvidence.build? _ _ positiveDiv).reconstruct (by repeat constructor)

noncomputable def realDivPositiveEvidence (environment : FirstOrderContext context) :
    ValueEvidence (FirstOrderContext.cons (.product jetFirstOrder positiveJetFirstOrder)
      environment) jetFirstOrder realDivPositive :=
  (ValueEvidence.build? _ _ realDivPositive).reconstruct (by repeat constructor)

noncomputable def positiveSqrtEvidence (environment : FirstOrderContext context) :
    ValueEvidence (FirstOrderContext.cons positiveJetFirstOrder environment)
      positiveJetFirstOrder positiveSqrt :=
  (ValueEvidence.build? _ _ positiveSqrt).reconstruct (by repeat constructor)

noncomputable def expPositiveEvidence (environment : FirstOrderContext context) :
    ValueEvidence (FirstOrderContext.cons jetFirstOrder environment) positiveJetFirstOrder
      expPositive :=
  (ValueEvidence.build? _ _ expPositive).reconstruct (by repeat constructor)

noncomputable def reduceEvidence {shape : Shape} (environment : FirstOrderContext context) :
    (op : Reduction) →
      ValueEvidence (FirstOrderContext.cons (.tensor shape jetFirstOrder) environment)
        jetFirstOrder (reduce op)
  | .sum => (ValueEvidence.build? _ _ (reduce .sum)).reconstruct (by repeat constructor)
  | .prod => (ValueEvidence.build? _ _ (reduce .prod)).reconstruct (by repeat constructor)
  | .max => (ValueEvidence.build? _ _ (reduce .max)).reconstruct (by repeat constructor)
  | .min => (ValueEvidence.build? _ _ (reduce .min)).reconstruct (by repeat constructor)

end Body

/-- The measurability plan of a unary row's dual, from its operand's plan. A
jet body's redex is measurable from its body and its operand jet. -/
noncomputable def UnaryOp.dualPlan {context : Ctx} (environment : FirstOrderContext context) :
    {argument result : Ty} → (op : UnaryOp argument result) →
      {child : dualCtx context ⊢ dualTy argument} →
      ((operand : FirstOrder argument) → Refinement.{1, 1}
        (ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder operand) child)) →
      (resultType : FirstOrder result) → Refinement.{1, 1}
        (ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder resultType)
          (UnaryOp.dual op child))
  | _, _, .natToReal, _, childPlan, _ =>
      (childPlan .nat).map fun evidence =>
        ⟨_, ValueMeasurable.pair (ValueMeasurable.natToReal evidence.measurable)
          (ValueMeasurable.real (dual_firstOrderContext environment) 0)⟩
  | _, _, .natFloor, _, childPlan, _ =>
      (childPlan .real).map fun evidence =>
        ⟨_, ValueMeasurable.natFloor
          (ValueMeasurable.fst (leftType := .real) (rightType := .real) evidence.measurable)⟩
  | _, _, .intervalToReal, _, childPlan, _ =>
      (childPlan .unitInterval).map fun evidence =>
        ⟨_, ValueMeasurable.pair (ValueMeasurable.intervalToReal evidence.measurable)
          (ValueMeasurable.real (dual_firstOrderContext environment) 0)⟩
  | _, _, .intervalToNNReal, _, childPlan, _ =>
      (childPlan .unitInterval).map fun evidence =>
        ⟨_, ValueMeasurable.pair (ValueMeasurable.intervalToReal evidence.measurable)
          (ValueMeasurable.real (dual_firstOrderContext environment) 0)⟩
  | _, _, .toNNReal, _, childPlan, _ =>
      (childPlan .real).map fun evidence =>
        unaryEvidence (Body.clampEvidence (dual_firstOrderContext environment)) evidence
  | _, _, .nnrealToReal, _, childPlan, _ => childPlan .nnreal
  | _, _, .positiveToReal, _, childPlan, _ =>
      (childPlan .positive).map fun evidence =>
        unaryEvidence (Body.includePositiveEvidence (dual_firstOrderContext environment)) evidence
  | _, _, .positiveToNNReal, _, childPlan, _ =>
      (childPlan .positive).map fun evidence =>
        unaryEvidence (Body.includePositiveEvidence (dual_firstOrderContext environment)) evidence
  | _, _, .realNeg, _, childPlan, _ =>
      (childPlan .real).map fun evidence =>
        unaryEvidence (Body.negEvidence (dual_firstOrderContext environment)) evidence
  | _, _, .positiveSqrt, _, childPlan, _ =>
      (childPlan .positive).map fun evidence =>
        unaryEvidence (Body.positiveSqrtEvidence (dual_firstOrderContext environment)) evidence
  | _, _, .expPositive, _, childPlan, _ =>
      (childPlan .real).map fun evidence =>
        unaryEvidence (Body.expPositiveEvidence (dual_firstOrderContext environment)) evidence
  | _, _, .logPositive, _, childPlan, _ =>
      (childPlan .positive).map fun evidence =>
        unaryEvidence ((ValueEvidence.build? (FirstOrderContext.cons positiveJetFirstOrder
          (dual_firstOrderContext environment)) jetFirstOrder
          (.pair (.logPositive (.fst (.var .head)))
            (.realDivPositive (.snd (.var .head)) (.fst (.var .head))))).reconstruct
          (by repeat constructor)) evidence
  | _, _, .lgamma, _, childPlan, _ =>
      (childPlan .positive).map fun evidence =>
        ⟨_, ValueMeasurable.pair
          (ValueMeasurable.lgamma
            (ValueMeasurable.fst (leftType := .positive) (rightType := .real) evidence.measurable))
          (ValueMeasurable.real (dual_firstOrderContext environment) 0)⟩
  | _, _, .log1p, _, childPlan, _ =>
      (childPlan .real).map fun evidence =>
        unaryEvidence ((ValueEvidence.build? (FirstOrderContext.cons jetFirstOrder
          (dual_firstOrderContext environment)) jetFirstOrder Body.log1p).reconstruct
          (by repeat constructor)) evidence
  | _, _, .sin, _, childPlan, _ =>
      (childPlan .real).map fun evidence =>
        unaryEvidence ((ValueEvidence.build? (FirstOrderContext.cons jetFirstOrder
          (dual_firstOrderContext environment)) jetFirstOrder Body.sin).reconstruct
          (by repeat constructor)) evidence
  | _, _, .cos, _, childPlan, _ =>
      (childPlan .real).map fun evidence =>
        unaryEvidence ((ValueEvidence.build? (FirstOrderContext.cons jetFirstOrder
          (dual_firstOrderContext environment)) jetFirstOrder Body.cos).reconstruct
          (by repeat constructor)) evidence
  | _, _, .atan, _, childPlan, _ =>
      (childPlan .real).map fun evidence =>
        unaryEvidence ((ValueEvidence.build? (FirstOrderContext.cons jetFirstOrder
          (dual_firstOrderContext environment)) jetFirstOrder Body.atan).reconstruct
          (by repeat constructor)) evidence
  | _, _, .normalCdf, _, childPlan, _ =>
      (childPlan .real).map fun evidence =>
        ⟨_, ValueMeasurable.normalCdf
          (ValueMeasurable.fst (leftType := .real) (rightType := .real) evidence.measurable)⟩
  | _, _, .logNormalCdf, _, childPlan, _ =>
      (childPlan .real).map fun evidence =>
        unaryEvidence ((ValueEvidence.build? (FirstOrderContext.cons jetFirstOrder
          (dual_firstOrderContext environment)) jetFirstOrder Body.logNormalCdf).reconstruct
          (by repeat constructor)) evidence
  | _, _, .toPositive, _, childPlan, _ =>
      (childPlan .real).map fun evidence =>
        unaryEvidence ((ValueEvidence.build? (FirstOrderContext.cons jetFirstOrder
          (dual_firstOrderContext environment)) (.sum .unit positiveJetFirstOrder)
          Body.toPositive).reconstruct (by repeat constructor)) evidence

/-- The measurability plan of a binary row's dual, from its operands' plans. A
comparison reads the primals, and a natural equality is left open, as the
build plan leaves it at the source. -/
noncomputable def BinaryOp.dualPlan {context : Ctx} (environment : FirstOrderContext context) :
    {left right result : Ty} → (op : BinaryOp left right result) →
      {leftDual : dualCtx context ⊢ dualTy left} → {rightDual : dualCtx context ⊢ dualTy right} →
      ((operand : FirstOrder left) → Refinement.{1, 1}
        (ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder operand) leftDual)) →
      ((operand : FirstOrder right) → Refinement.{1, 1}
        (ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder operand) rightDual)) →
      (resultType : FirstOrder result) → Refinement.{1, 1}
        (ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder resultType)
          (BinaryOp.dual op leftDual rightDual))
  | _, _, _, .intervalLt, _, _, leftPlan, rightPlan, _ =>
      pairWith
        (fun leftEvidence rightEvidence =>
          ⟨_, ValueMeasurable.intervalLt leftEvidence.measurable rightEvidence.measurable⟩)
        (leftPlan .unitInterval) (rightPlan .unitInterval)
  | _, _, _, .realAdd, _, _, leftPlan, rightPlan, _ =>
      pairWith (binaryEvidence (Body.addEvidence (dual_firstOrderContext environment)))
        (leftPlan .real) (rightPlan .real)
  | _, _, _, .realMul, _, _, leftPlan, rightPlan, _ =>
      pairWith (binaryEvidence (Body.mulEvidence (dual_firstOrderContext environment)))
        (leftPlan .real) (rightPlan .real)
  | _, _, _, .realSub, _, _, leftPlan, rightPlan, _ =>
      pairWith (binaryEvidence (Body.subEvidence (dual_firstOrderContext environment)))
        (leftPlan .real) (rightPlan .real)
  | _, _, _, .realDiv, _, _, leftPlan, rightPlan, _ =>
      pairWith (binaryEvidence (Body.divEvidence (dual_firstOrderContext environment)))
        (leftPlan .real) (rightPlan .real)
  | _, _, _, .realLt, _, _, leftPlan, rightPlan, _ =>
      pairWith
        (fun leftEvidence rightEvidence =>
          ⟨_, ValueMeasurable.realLt
            (ValueMeasurable.fst (leftType := .real) (rightType := .real)
              leftEvidence.measurable)
            (ValueMeasurable.fst (leftType := .real) (rightType := .real)
              rightEvidence.measurable)⟩)
        (leftPlan .real) (rightPlan .real)
  | _, _, _, .nnrealAdd, _, _, leftPlan, rightPlan, _ =>
      pairWith (binaryEvidence (Body.addEvidence (dual_firstOrderContext environment)))
        (leftPlan .nnreal) (rightPlan .nnreal)
  | _, _, _, .nnrealMul, _, _, leftPlan, rightPlan, _ =>
      pairWith (binaryEvidence (Body.mulEvidence (dual_firstOrderContext environment)))
        (leftPlan .nnreal) (rightPlan .nnreal)
  | _, _, _, .positiveAdd, _, _, leftPlan, rightPlan, _ =>
      pairWith (binaryEvidence (Body.positiveAddEvidence (dual_firstOrderContext environment)))
        (leftPlan .positive) (rightPlan .positive)
  | _, _, _, .positiveAddNNReal, _, _, leftPlan, rightPlan, _ =>
      pairWith
        (binaryEvidence (Body.positiveAddNNRealEvidence (dual_firstOrderContext environment)))
        (leftPlan .positive) (rightPlan .nnreal)
  | _, _, _, .positiveMul, _, _, leftPlan, rightPlan, _ =>
      pairWith (binaryEvidence (Body.positiveMulEvidence (dual_firstOrderContext environment)))
        (leftPlan .positive) (rightPlan .positive)
  | _, _, _, .positiveDiv, _, _, leftPlan, rightPlan, _ =>
      pairWith (binaryEvidence (Body.positiveDivEvidence (dual_firstOrderContext environment)))
        (leftPlan .positive) (rightPlan .positive)
  | _, _, _, .realDivPositive, _, _, leftPlan, rightPlan, _ =>
      pairWith
        (binaryEvidence (Body.realDivPositiveEvidence (dual_firstOrderContext environment)))
        (leftPlan .real) (rightPlan .positive)
  | _, _, _, .natEq, _, _, _, _, _ => Refinement.identity _
  | _, _, _, .natAdd, _, _, _, _, _ => Refinement.identity _
  | _, _, _, .natSub, _, _, _, _, _ => Refinement.identity _
  | _, _, _, .natLt, _, _, _, _, _ => Refinement.identity _

/-- What the dual measurability plan delivers at each judgment: at a value, a
plan for the measurability of its dual on the dual environment. -/
def DualPlanMotive {context : Ctx} : {judgment : Judgment} → Phrase context judgment → Type 1
  | .val ty, value => (environment : FirstOrderContext context) → (result : FirstOrder ty) →
      Refinement.{1, 1}
        (ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder result)
          (dualValue value))
  | .code _ _, _ => PUnit.{2}
  | .args _, _ => PUnit.{2}

/-- The dual's measurability plan, one structural recursion over the source. A
real operation's redex is measurable from its jet body and its operand jets. -/
@[trust_claim] noncomputable def dualPlan : {context : Ctx} → {judgment : Judgment} →
    (phrase : Phrase context judgment) → DualPlanMotive phrase
  | _, _, .var boundVar => fun environment _ =>
      Refinement.solved
        ⟨_, ValueMeasurable.var (dual_firstOrderContext environment) (dualVar boundVar)⟩
  | _, _, .unit => fun environment _ =>
      Refinement.solved ⟨_, ValueMeasurable.unit (dual_firstOrderContext environment)⟩
  | _, _, .bool value => fun environment _ =>
      Refinement.solved ⟨_, ValueMeasurable.bool (dual_firstOrderContext environment) value⟩
  | _, _, .atom value => fun environment _ =>
      Refinement.solved ⟨_, ValueMeasurable.atom (dual_firstOrderContext environment) value⟩
  | _, _, .nat value => fun environment _ =>
      Refinement.solved ⟨_, ValueMeasurable.nat (dual_firstOrderContext environment) value⟩
  | _, _, .real value => fun environment _ =>
      Refinement.solved ⟨_, ValueMeasurable.pair
        (ValueMeasurable.real (dual_firstOrderContext environment) value)
        (ValueMeasurable.real (dual_firstOrderContext environment) 0)⟩
  | _, _, .nnrat value => fun environment _ =>
      Refinement.solved ⟨_, ValueMeasurable.pair
        (ValueMeasurable.real (dual_firstOrderContext environment) value.val)
        (ValueMeasurable.real (dual_firstOrderContext environment) 0)⟩
  | _, _, .positive value => fun environment _ =>
      Refinement.solved ⟨_, ValueMeasurable.pair
        (ValueMeasurable.positive (dual_firstOrderContext environment) value)
        (ValueMeasurable.real (dual_firstOrderContext environment) 0)⟩
  | _, _, .nullary .positivePi => fun environment _ =>
      Refinement.solved ⟨_, ValueMeasurable.pair
        (ValueMeasurable.nullary (dual_firstOrderContext environment) .positivePi)
        (ValueMeasurable.real (dual_firstOrderContext environment) 0)⟩
  | _, _, .interval value => fun environment _ =>
      Refinement.solved ⟨_, ValueMeasurable.interval (dual_firstOrderContext environment) value⟩
  | _, _, .literal form value => fun environment _ =>
      Refinement.solved
        ⟨_, ValueMeasurable.literal (dual_firstOrderContext environment) form.dual (form.jet value)⟩
  | _, _, .pair (left := left) (right := right) leftValue rightValue => fun environment _ =>
      match firstOrder? left, firstOrder? right with
      | some leftType, some rightType =>
          pairWith
            (fun leftEvidence rightEvidence =>
              ⟨_, ValueMeasurable.pair leftEvidence.measurable rightEvidence.measurable⟩)
            (dualPlan leftValue environment leftType.down)
            (dualPlan rightValue environment rightType.down)
      | _, _ => Refinement.identity _
  | _, _, .projectFirst (right := right) child => fun environment result =>
      match firstOrder? right with
      | some rightType =>
          (dualPlan child environment (.product result rightType.down)).map fun evidence =>
            ⟨_, ValueMeasurable.fst (leftType := dual_firstOrder result)
              (rightType := dual_firstOrder rightType.down) evidence.measurable⟩
      | none => Refinement.identity _
  | _, _, .projectSecond (left := left) child => fun environment result =>
      match firstOrder? left with
      | some leftType =>
          (dualPlan child environment (.product leftType.down result)).map fun evidence =>
            ⟨_, ValueMeasurable.snd (leftType := dual_firstOrder leftType.down)
              (rightType := dual_firstOrder result) evidence.measurable⟩
      | none => Refinement.identity _
  | _, _, .inl (left := left) (right := right) child => fun environment _ =>
      match firstOrder? left, firstOrder? right with
      | some leftType, some rightType =>
          (dualPlan child environment leftType.down).map fun evidence =>
            ⟨_, ValueMeasurable.inl (dual_firstOrder rightType.down) evidence.measurable⟩
      | _, _ => Refinement.identity _
  | _, _, .inr (left := left) (right := right) child => fun environment _ =>
      match firstOrder? left, firstOrder? right with
      | some leftType, some rightType =>
          (dualPlan child environment rightType.down).map fun evidence =>
            ⟨_, ValueMeasurable.inr (dual_firstOrder leftType.down) evidence.measurable⟩
      | _, _ => Refinement.identity _
  | _, _, .valueSumCases (left := left) (right := right) scrutinee firstBranch secondBranch =>
      fun environment result =>
      match firstOrder? left, firstOrder? right with
      | some leftType, some rightType =>
          tripleWith
            (fun scrutineeEvidence firstEvidence secondEvidence =>
              ⟨_, ValueMeasurable.sumCases (dual_firstOrder leftType.down)
                (dual_firstOrder rightType.down) scrutineeEvidence.measurable
                firstEvidence.measurable secondEvidence.measurable⟩)
            (dualPlan scrutinee environment (.sum leftType.down rightType.down))
            (dualPlan firstBranch (FirstOrderContext.cons leftType.down environment) result)
            (dualPlan secondBranch (FirstOrderContext.cons rightType.down environment) result)
      | _, _ => Refinement.identity _
  | _, _, .ite condition thenValue elseValue => fun environment result =>
      tripleWith
        (fun conditionEvidence thenEvidence elseEvidence =>
          ⟨_, ValueMeasurable.ite conditionEvidence.measurable thenEvidence.measurable
            elseEvidence.measurable⟩)
        (dualPlan condition environment .bool) (dualPlan thenValue environment result)
        (dualPlan elseValue environment result)
  | _, _, .unary op child => fun environment result =>
      UnaryOp.dualPlan environment op (dualPlan child environment) result
  | _, _, .binary op left right => fun environment result =>
      BinaryOp.dualPlan environment op (dualPlan left environment) (dualPlan right environment)
        result
  | _, _, .reduce op .real tensor => fun environment _ =>
      (dualPlan tensor environment (.tensor _ .real)).map fun evidence =>
        unaryEvidence (Body.reduceEvidence (dual_firstOrderContext environment) op) evidence
  | _, _, .reduce op .nnreal tensor => fun environment _ =>
      (dualPlan tensor environment (.tensor _ .nnreal)).map fun evidence =>
        unaryEvidence (Body.reduceEvidence (dual_firstOrderContext environment) op) evidence
  | _, _, .tabulate body => fun environment result =>
      (dualPlan body (FirstOrderContext.cons (.index _) environment)
        result.tensor_element).map fun evidence =>
          ⟨_, ValueMeasurable.tabulate evidence.measurable⟩
  | _, _, .tensorIndex tensor index => fun environment result =>
      pairWith
        (fun tensorEvidence indexEvidence =>
          ⟨_, ValueMeasurable.tensorIndex tensorEvidence.measurable indexEvidence.measurable⟩)
        (dualPlan tensor environment (.tensor _ result))
        (dualPlan index environment (.index _))
  | _, _, .listNil => fun environment result =>
      Refinement.solved ⟨_, ValueMeasurable.listNil (dual_firstOrderContext environment)
        (dual_firstOrder result.list_element)⟩
  | _, _, .listCons head tail => fun environment result =>
      pairWith (fun first rest => ⟨_, ValueMeasurable.listCons first.measurable rest.measurable⟩)
        (dualPlan head environment result.list_element) (dualPlan tail environment result)
  | _, _, .listView (element := element) child => fun environment _ =>
      match firstOrder? element with
      | some item => (dualPlan child environment (.list item.down)).map
          (fun evidence => ⟨_, ValueMeasurable.listView (item := dual_firstOrder item.down)
            evidence.measurable⟩)
      | none => Refinement.identity _
  | _, _, .atomEq _ _ => fun _ _ => Refinement.identity _
  | _, _, .indexEq _ _ => fun _ _ => Refinement.identity _
  | _, _, .indexArith _ _ _ => fun _ _ => Refinement.identity _
  | _, _, .lam _ => fun _ _ => Refinement.identity _
  | _, _, .app _ _ => fun _ _ => Refinement.identity _
  | _, _, .listFold _ _ _ => fun _ _ => Refinement.identity _
  | _, _, .thunk _ => fun _ _ => Refinement.identity _
  | _, _, .argsNil => ⟨⟩
  | _, _, .argsCons _ _ => ⟨⟩
  | _, _, .ret _ => ⟨⟩
  | _, _, .realFn _ _ => ⟨⟩
  | _, _, .prim _ _ => ⟨⟩
  | _, _, .lift _ => ⟨⟩
  | _, _, .bind _ _ => ⟨⟩
  | _, _, .score _ => ⟨⟩
  | _, _, .normalize _ => ⟨⟩
  | _, _, .sumCases _ _ _ => ⟨⟩
  | _, _, .superpose _ _ => ⟨⟩
  | _, _, .mem _ _ => ⟨⟩
  | _, _, .vmap _ _ => ⟨⟩
  | _, _, .force _ => ⟨⟩
  | _, _, .recur _ => ⟨⟩
termination_by structural _ _ phrase => phrase

/-- The measurability plan of a value's dual. -/
noncomputable abbrev dualEvidence? {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty) (value : context ⊢ ty) :
    Refinement.{1, 1}
      (ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder result)
        (dualValue value)) :=
  dualPlan value environment result

/-! ### The generated program -/

/-- The jet of the unit weight. -/
abbrev unitJet {context : Ctx} : context ⊢ Jet := .pair (.real 1) (.real 0)

theorem unitJet_measurable {context : Ctx} (environment : FirstOrderContext context) :
    ValueMeasurable environment jetFirstOrder (unitJet (context := context)) rfl :=
  ValueMeasurable.pair (ValueMeasurable.real environment 1) (ValueMeasurable.real environment 0)

/-! ### Delivery shapes -/

/-- How a generated program delivers its result: one dual result with the jet
of its weight, or a fixed count of such entries whose readings add. -/
inductive ReadoutShape where
  | point
  | terms (count : Nat)
  deriving DecidableEq, Repr

/-- A count of entries of one type: the unit at zero, a pair above it. -/
@[reducible] def entriesTy (entry : Ty) : Nat → Ty
  | 0 => .unit
  | count + 1 => .product entry (entriesTy entry count)

/-- Entries of a first-order type are first-order. -/
theorem entries_firstOrder {entry : Ty} (entryType : FirstOrder entry) :
    (count : Nat) → FirstOrder (entriesTy entry count)
  | 0 => .unit
  | count + 1 => .product entryType (entries_firstOrder entryType count)

/-- One delivered entry for source results of type `ty`: a dual result and
the jet of its weight. -/
@[reducible] def entryTy (ty : Ty) : Ty := .product (dualTy ty) Jet

/-- An entry is first-order. -/
abbrev entry_firstOrder {ty : Ty} (result : FirstOrder ty) : FirstOrder (entryTy ty) :=
  .product (dual_firstOrder result) jetFirstOrder

/-- The result a shape delivers for source results of type `ty`: one entry,
or a count of them. -/
@[reducible] def ReadoutShape.outputTy (ty : Ty) : ReadoutShape → Ty
  | .point => entryTy ty
  | .terms count => entriesTy (entryTy ty) count

/-- A shape's delivered result is first-order. -/
theorem ReadoutShape.output_firstOrder {ty : Ty} (result : FirstOrder ty) :
    (shape : ReadoutShape) → FirstOrder (shape.outputTy ty)
  | .point => entry_firstOrder result
  | .terms count => entries_firstOrder (entry_firstOrder result) count

/-- The count of entries a shape's result occupies once laid out as entries. -/
@[reducible] def ReadoutShape.width : ReadoutShape → Nat
  | .point => 1
  | .terms count => count

/-- The width of a block of entries followed by a rest, counted so that one
more entry in the block is one more pair. -/
@[reducible] def entriesAppendWidth : Nat → Nat → Nat
  | 0, rest => rest
  | width + 1, rest => entriesAppendWidth width rest + 1

/-- The width of a row of blocks of one width. -/
@[reducible] def entriesBlocksWidth (width : Nat) : Nat → Nat
  | 0 => 0
  | count + 1 => entriesAppendWidth width (entriesBlocksWidth width count)

/-- The shape a bind delivers. A point source delivers its continuation's
shape. A source of entries runs the continuation once at each entry and lays
the results out in a row of entries. -/
@[reducible] def ReadoutShape.bind : ReadoutShape → ReadoutShape → ReadoutShape
  | .point, continuation => continuation
  | .terms count, continuation => .terms (entriesBlocksWidth continuation.width count)

/-- A generated program for source code of result type `ty`: a probability
program on the dual context that draws what its shape delivers, together with
its interpretation on the dual environment. At the default point shape it draws
the result's dual and the jet of the source's weight. -/
structure Generated {context : Ctx} {ty : Ty} (environment : FirstOrderContext context)
    (result : FirstOrder ty) (shape : ReadoutShape := .point) : Type where
  program : dualCtx context ⊢ Prob (shape.outputTy ty)
  interpretation : Interpretation (dual_firstOrderContext environment)
    (shape.output_firstOrder result) program

/-! ### Entries -/

section Entries

variable {context : Ctx} {ty : Ty}

/-- An entry whose weight jet is multiplied by another weight jet, by the
product rule. -/
def scaleEntry (weight : context ⊢ Jet) (entry : context ⊢ entryTy ty) : context ⊢ entryTy ty :=
  .pair (.projectFirst entry) (binary Body.mul weight (.projectSecond entry))

/-- Every entry of a row scaled by one weight jet. -/
def scaleEntries (weight : context ⊢ Jet) :
    (count : Nat) → (context ⊢ entriesTy (entryTy ty) count) →
      (context ⊢ entriesTy (entryTy ty) count)
  | 0, entries => entries
  | count + 1, entries =>
      .pair (scaleEntry weight (.projectFirst entries))
        (scaleEntries weight count (.projectSecond entries))

/-- What a shape delivers, scaled by one weight jet. -/
def scaleOutput (weight : context ⊢ Jet) :
    (shape : ReadoutShape) → (context ⊢ shape.outputTy ty) → (context ⊢ shape.outputTy ty)
  | .point, output => scaleEntry weight output
  | .terms count, output => scaleEntries weight count output

/-- What a shape delivers, laid out as entries: a point is a row of one. -/
def asEntries :
    (shape : ReadoutShape) → (context ⊢ shape.outputTy ty) →
      (context ⊢ entriesTy (entryTy ty) shape.width)
  | .point, output => .pair output .unit
  | .terms _, output => output

/-- A block of entries followed by a rest of entries. -/
def appendEntries {rest : Nat} :
    (width : Nat) → (context ⊢ entriesTy (entryTy ty) width) →
      (context ⊢ entriesTy (entryTy ty) rest) →
      (context ⊢ entriesTy (entryTy ty) (entriesAppendWidth width rest))
  | 0, _, tail => tail
  | width + 1, block, tail =>
      .pair (.projectFirst block) (appendEntries width (.projectSecond block) tail)

variable {environment : FirstOrderContext context} {result : FirstOrder ty}

noncomputable def scaleEntryEvidence {weight : context ⊢ Jet} {entry : context ⊢ entryTy ty}
    (weightEvidence : ValueEvidence environment jetFirstOrder weight)
    (entryEvidence : ValueEvidence environment (entry_firstOrder result) entry) :
    ValueEvidence environment (entry_firstOrder result) (scaleEntry weight entry) :=
  ⟨_, ValueMeasurable.pair
    (ValueMeasurable.fst (leftType := dual_firstOrder result) (rightType := jetFirstOrder)
      entryEvidence.measurable)
    (binaryEvidence (Body.mulEvidence environment) weightEvidence
      ⟨_, ValueMeasurable.snd (leftType := dual_firstOrder result) (rightType := jetFirstOrder)
        entryEvidence.measurable⟩).measurable⟩

noncomputable def scaleEntriesEvidence {weight : context ⊢ Jet}
    (weightEvidence : ValueEvidence environment jetFirstOrder weight) :
    (count : Nat) → {entries : context ⊢ entriesTy (entryTy ty) count} →
    ValueEvidence environment (entries_firstOrder (entry_firstOrder result) count) entries →
    ValueEvidence environment (entries_firstOrder (entry_firstOrder result) count)
      (scaleEntries weight count entries)
  | 0, _, entriesEvidence => entriesEvidence
  | count + 1, _, entriesEvidence =>
      ⟨_, ValueMeasurable.pair
        (scaleEntryEvidence (result := result) weightEvidence
          ⟨_, ValueMeasurable.fst (leftType := entry_firstOrder result)
            (rightType := entries_firstOrder (entry_firstOrder result) count)
            entriesEvidence.measurable⟩).measurable
        (scaleEntriesEvidence weightEvidence count
          ⟨_, ValueMeasurable.snd (leftType := entry_firstOrder result)
            (rightType := entries_firstOrder (entry_firstOrder result) count)
            entriesEvidence.measurable⟩).measurable⟩

noncomputable def scaleOutputEvidence {weight : context ⊢ Jet}
    (weightEvidence : ValueEvidence environment jetFirstOrder weight) :
    (shape : ReadoutShape) → {output : context ⊢ shape.outputTy ty} →
    ValueEvidence environment (shape.output_firstOrder result) output →
    ValueEvidence environment (shape.output_firstOrder result) (scaleOutput weight shape output)
  | .point, _, outputEvidence => scaleEntryEvidence (result := result) weightEvidence outputEvidence
  | .terms count, _, outputEvidence =>
      scaleEntriesEvidence (result := result) weightEvidence count outputEvidence

noncomputable def asEntriesEvidence :
    (shape : ReadoutShape) → {output : context ⊢ shape.outputTy ty} →
    ValueEvidence environment (shape.output_firstOrder result) output →
    ValueEvidence environment (entries_firstOrder (entry_firstOrder result) shape.width)
      (asEntries shape output)
  | .point, _, outputEvidence =>
      ⟨_, ValueMeasurable.pair outputEvidence.measurable (ValueMeasurable.unit environment)⟩
  | .terms _, _, outputEvidence => outputEvidence

noncomputable def appendEntriesEvidence {rest : Nat} {tail : context ⊢ entriesTy (entryTy ty) rest}
    (tailEvidence : ValueEvidence environment (entries_firstOrder (entry_firstOrder result) rest)
      tail) :
    (width : Nat) → {block : context ⊢ entriesTy (entryTy ty) width} →
    ValueEvidence environment (entries_firstOrder (entry_firstOrder result) width) block →
    ValueEvidence environment
      (entries_firstOrder (entry_firstOrder result) (entriesAppendWidth width rest))
      (appendEntries width block tail)
  | 0, _, _ => tailEvidence
  | width + 1, _, blockEvidence =>
      ⟨_, ValueMeasurable.pair
        (ValueMeasurable.fst (leftType := entry_firstOrder result)
          (rightType := entries_firstOrder (entry_firstOrder result) width)
          blockEvidence.measurable)
        (appendEntriesEvidence tailEvidence width
          ⟨_, ValueMeasurable.snd (leftType := entry_firstOrder result)
            (rightType := entries_firstOrder (entry_firstOrder result) width)
            blockEvidence.measurable⟩).measurable⟩

end Entries

/-- The context a row's first entry is laid out in: the rest of the row, the
remaining entries, what the continuation delivered, the entry's dual draw, and
the row's entries. -/
abbrev rowCtx (context : Ctx) (first ty : Ty) (shape : ReadoutShape) (count : Nat) : Ctx :=
  entriesTy (entryTy ty) (entriesBlocksWidth shape.width count) ::
    entriesTy (entryTy first) count :: shape.outputTy ty :: dualTy first ::
    entriesTy (entryTy first) (count + 1) :: dualCtx context

/-- The row a source's first entry lays out: what the continuation delivered
there, scaled by the entry's weight jet, ahead of the rest of the row. -/
def rowValue {context : Ctx} {first ty : Ty} (shape : ReadoutShape) (count : Nat) :
    rowCtx context first ty shape count ⊢
      entriesTy (entryTy ty) (entriesBlocksWidth shape.width (count + 1)) :=
  appendEntries shape.width
    (asEntries shape (scaleOutput
      (.projectSecond (.projectFirst (.var (.tail (.tail (.tail (.tail .head))))))) shape
      (.var (.tail (.tail .head)))))
    (.var .head)

/-- The environment of a row's first entry. -/
abbrev rowEnvironment {context : Ctx} {first ty : Ty} (environment : FirstOrderContext context)
    (firstType : FirstOrder first) (result : FirstOrder ty) (shape : ReadoutShape)
    (count : Nat) : FirstOrderContext (rowCtx context first ty shape count) :=
  FirstOrderContext.cons
    (entries_firstOrder (entry_firstOrder result) (entriesBlocksWidth shape.width count))
    (FirstOrderContext.cons (entries_firstOrder (entry_firstOrder firstType) count)
      (FirstOrderContext.cons (shape.output_firstOrder result)
        (FirstOrderContext.cons (dual_firstOrder firstType)
          (FirstOrderContext.cons (entries_firstOrder (entry_firstOrder firstType) (count + 1))
            (dual_firstOrderContext environment)))))

/-- The row's weight jet: the first entry's. -/
noncomputable def rowWeightEvidence {context : Ctx} {first ty : Ty}
    (environment : FirstOrderContext context) (firstType : FirstOrder first)
    (result : FirstOrder ty) (shape : ReadoutShape) (count : Nat) :
    ValueEvidence (rowEnvironment environment firstType result shape count) jetFirstOrder
      (.projectSecond (.projectFirst (.var (.tail (.tail (.tail (.tail .head))))))) :=
  ⟨_, ValueMeasurable.snd (leftType := dual_firstOrder firstType) (rightType := jetFirstOrder)
    (ValueMeasurable.fst (leftType := entry_firstOrder firstType)
      (rightType := entries_firstOrder (entry_firstOrder firstType) count)
      (ValueMeasurable.var (rowEnvironment environment firstType result shape count)
        (.tail (.tail (.tail (.tail .head))))))⟩

/-- What the continuation delivered at the row's first entry. -/
noncomputable def rowOutputEvidence {context : Ctx} {first ty : Ty}
    (environment : FirstOrderContext context) (firstType : FirstOrder first)
    (result : FirstOrder ty) (shape : ReadoutShape) (count : Nat) :
    ValueEvidence (rowEnvironment environment firstType result shape count)
      (shape.output_firstOrder result) (.var (.tail (.tail .head))) :=
  ⟨_, ValueMeasurable.var (rowEnvironment environment firstType result shape count)
    (.tail (.tail .head))⟩

/-- The rest of the row. -/
noncomputable def rowRestEvidence {context : Ctx} {first ty : Ty}
    (environment : FirstOrderContext context) (firstType : FirstOrder first)
    (result : FirstOrder ty) (shape : ReadoutShape) (count : Nat) :
    ValueEvidence (rowEnvironment environment firstType result shape count)
      (entries_firstOrder (entry_firstOrder result) (entriesBlocksWidth shape.width count))
      (.var .head) :=
  ⟨_, ValueMeasurable.var (rowEnvironment environment firstType result shape count) .head⟩

noncomputable def rowEvidence {context : Ctx} {first ty : Ty}
    (environment : FirstOrderContext context) (firstType : FirstOrder first)
    (result : FirstOrder ty) (shape : ReadoutShape) (count : Nat) :
    ValueEvidence (rowEnvironment environment firstType result shape count)
      (entries_firstOrder (entry_firstOrder result) (entriesBlocksWidth shape.width (count + 1)))
      (rowValue shape count) :=
  appendEntriesEvidence (result := result) (rowRestEvidence environment firstType result shape count)
    shape.width (asEntriesEvidence (result := result) shape (scaleOutputEvidence (result := result)
      (rowWeightEvidence environment firstType result shape count) shape
      (rowOutputEvidence environment firstType result shape count)))


namespace Generated

variable {context : Ctx}

/-- A return draws its value's dual at the unit weight. -/
noncomputable def ret {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} (value : context ⊢ ty)
    (evidence : ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder result)
      (dualValue value)) :
    Generated environment result where
  program := .ret (.pair (dualValue value) unitJet)
  interpretation := Interpretation.ret _
    (ValueMeasurable.pair evidence.measurable (unitJet_measurable _))

/-- A generated return draws its value's dual at the unit weight surely. -/
@[trust_claim] theorem ret_kernel {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} (value : context ⊢ ty)
    (evidence : ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder result)
      (dualValue value)) (input : Env base (dualCtx context)) :
    (Generated.ret (environment := environment) (result := result) value evidence).interpretation.meaning.kernel
        input =
      Measure.dirac (FirstOrder.space (.product (dual_firstOrder result) jetFirstOrder))
        ((dualValue value).eval base evidence.pure input,
          (base.realLiteral 1, base.realLiteral 0)) := rfl

/-- A uniform draw has no tangent to carry: the unit interval is not dualized. -/
noncomputable def uniform (environment : FirstOrderContext context) :
    Generated environment .unitInterval where
  program := .bind (.prim .uniform .argsNil) (.ret (.pair (.var .head) unitJet))
  interpretation := Interpretation.bind (Interpretation.uniform _)
    (Interpretation.ret _ (ValueMeasurable.pair (ValueMeasurable.var _ .head)
      (unitJet_measurable _)))

/-- The tangent of an analytic library call. It reads the call's value at the
head and the operand's jet below it. The constant π has tangent zero. -/
def realFnTangent : RealFunction → ((context, Jet, ℝ) ⊢ ℝ)
  | .exp => .realMul (.var .head) (.snd (.var (.tail .head)))
  | .log => .realDiv (.snd (.var (.tail .head))) (.fst (.var (.tail .head)))
  | .sqrt => .realDiv (.snd (.var (.tail .head))) (.realMul (.real 2) (.var .head))
  | .pi => .real 0

/-- Every library tangent is a closed first-order term, which the build plan
solves. -/
noncomputable def realFnTangentEvidence (environment : FirstOrderContext context) :
    (function : RealFunction) →
      ValueEvidence (FirstOrderContext.cons .real (FirstOrderContext.cons jetFirstOrder environment))
        .real (realFnTangent function)
  | .exp => (ValueEvidence.build? _ _ (realFnTangent .exp)).reconstruct (by repeat constructor)
  | .log => (ValueEvidence.build? _ _ (realFnTangent .log)).reconstruct (by repeat constructor)
  | .sqrt => (ValueEvidence.build? _ _ (realFnTangent .sqrt)).reconstruct (by repeat constructor)
  | .pi => (ValueEvidence.build? _ _ (realFnTangent .pi)).reconstruct (by repeat constructor)

/-- A library call binds its operand's jet, calls the function at the primal,
and pairs the value with the chain rule's tangent, at the unit weight. -/
@[trust_claim] noncomputable def realFn {environment : FirstOrderContext context} (function : RealFunction)
    (argument : context ⊢ ℝ)
    (evidence : ValueEvidence (dual_firstOrderContext environment) jetFirstOrder
      (dualValue argument)) :
    Generated environment .real where
  program := .bind (.ret (dualValue argument))
    (.bind (.realFn function (.fst (.var .head)))
      (.ret (.pair (.pair (.var .head) (realFnTangent function)) unitJet)))
  interpretation := Interpretation.bind (Interpretation.ret _ evidence.measurable)
    (Interpretation.bind
      (Interpretation.realFn function _
        (ValueMeasurable.fst (leftType := .real) (rightType := .real)
          (ValueMeasurable.var _ .head)))
      (Interpretation.ret _ (ValueMeasurable.pair
        (ValueMeasurable.pair
          (ValueMeasurable.var (FirstOrderContext.cons .real
            (FirstOrderContext.cons jetFirstOrder (dual_firstOrderContext environment))) .head)
          (realFnTangentEvidence (dual_firstOrderContext environment) function).measurable)
        (unitJet_measurable _))))

/-- A score returns the unit with its weight's jet as the weight. -/
noncomputable def score {environment : FirstOrderContext context} (weight : context ⊢ ℝ≥0)
    (evidence : ValueEvidence (dual_firstOrderContext environment) jetFirstOrder
      (dualValue weight)) :
    Generated environment .unit where
  program := .ret (.pair .unit (dualValue weight))
  interpretation := Interpretation.ret _
    (ValueMeasurable.pair (ValueMeasurable.unit (dual_firstOrderContext environment))
      evidence.measurable)

/-- A generated score draws the unit surely, weighted by its weight's jet. -/
@[trust_claim] theorem score_kernel {environment : FirstOrderContext context} (weight : context ⊢ ℝ≥0)
    (evidence : ValueEvidence (dual_firstOrderContext environment) jetFirstOrder
      (dualValue weight)) (input : Env base (dualCtx context)) :
    (Generated.score (environment := environment) weight evidence).interpretation.meaning.kernel
        input =
      Measure.dirac (FirstOrder.space (.product .unit jetFirstOrder))
        ((), (dualValue weight).eval base evidence.pure input) := rfl

/-- A case split selects the generated branch by the scrutinee's dual, whose
branch is the source's. -/
@[trust_claim] noncomputable def sumCases {left right ty : Ty} {environment : FirstOrderContext context}
    (leftType : FirstOrder left) (rightType : FirstOrder right) {result : FirstOrder ty}
    (scrutinee : context ⊢ left ⊕ right)
    (evidence : ValueEvidence (dual_firstOrderContext environment)
      (.sum (dual_firstOrder leftType) (dual_firstOrder rightType)) (dualValue scrutinee))
    {shape : ReadoutShape}
    (first : Generated (FirstOrderContext.cons leftType environment) result shape)
    (second : Generated (FirstOrderContext.cons rightType environment) result shape) :
    Generated environment result shape where
  program := .sumCases (dualValue scrutinee) first.program second.program
  interpretation := Interpretation.sumCases (dual_firstOrder leftType) (dual_firstOrder rightType)
    (dualValue scrutinee) evidence.measurable first.interpretation second.interpretation

/-- The renaming that moves a continuation's program beneath the pair its
source drew, which stays bound for its weight. -/
def skipPair {first : Ty} (pair : Ty) :
    Renaming (first :: dualCtx context) (first :: pair :: dualCtx context) :=
  Renaming.lift (Renaming.weaken pair)

/-- A program run at one input bound beneath the dual context, with its
interpretation. A bind whose source delivers entries runs one at the entries
its source drew. -/
structure Fiber {context : Ctx} (environment : FirstOrderContext context) {input output : Ty}
    (inputType : FirstOrder input) (outputType : FirstOrder output) : Type where
  program : (dualCtx context, input) ⊢ Prob output
  interpretation : Interpretation
    (FirstOrderContext.cons inputType (dual_firstOrderContext environment)) outputType program

/-- The renaming that moves the rest of a row's program beneath the entry the
row has just run: its result, its dual draw, and the row's entries. -/
def skipEntry {output drawn entries rest : Ty} :
    Renaming (rest :: dualCtx context) (rest :: output :: drawn :: entries :: dualCtx context) :=
  Renaming.lift (Renaming.skip output (Renaming.skip drawn (Renaming.weaken entries)))

/-- Run a continuation once at each entry a source drew. At the first entry
it binds the entry's dual, runs the continuation there, scales what the
continuation delivers by the entry's weight jet, and lays it out ahead of the
rest of the row, which runs at the remaining entries with fresh draws. -/
@[trust_claim] noncomputable def runEntries {first ty : Ty} {environment : FirstOrderContext context}
    {firstType : FirstOrder first} {result : FirstOrder ty} {shape : ReadoutShape}
    (continuation : Generated (FirstOrderContext.cons firstType environment) result shape) :
    (count : Nat) → Fiber environment (entries_firstOrder (entry_firstOrder firstType) count)
      (entries_firstOrder (entry_firstOrder result) (entriesBlocksWidth shape.width count))
  | 0 => ⟨.ret .unit, Interpretation.ret _ (ValueMeasurable.unit _)⟩
  | count + 1 =>
      let rest := runEntries (environment := environment) (firstType := firstType) continuation count
      let entriesType := entries_firstOrder (entry_firstOrder firstType) (count + 1)
      let atEntries := FirstOrderContext.cons entriesType (dual_firstOrderContext environment)
      let drawn := FirstOrderContext.cons (dual_firstOrder firstType) atEntries
      let ran := FirstOrderContext.cons (shape.output_firstOrder result) drawn
      let tailed := FirstOrderContext.cons (entries_firstOrder (entry_firstOrder firstType) count) ran
      { program := .bind (.ret (.projectFirst (.projectFirst (.var .head))))
          (.bind (continuation.program.rename (skipPair _))
            (.bind (.ret (.projectSecond (.var (.tail (.tail .head)))))
              (.bind (rest.program.rename skipEntry) (.ret (rowValue shape count)))))
        interpretation :=
          Interpretation.bind
            (Interpretation.ret _ (ValueMeasurable.fst (leftType := dual_firstOrder firstType)
              (rightType := jetFirstOrder)
              (ValueMeasurable.fst (leftType := entry_firstOrder firstType)
                (rightType := entries_firstOrder (entry_firstOrder firstType) count)
                (ValueMeasurable.var atEntries .head))))
            (Interpretation.bind (continuation.interpretation.rename drawn (skipPair _))
              (Interpretation.bind
                (Interpretation.ret _ (ValueMeasurable.snd (leftType := entry_firstOrder firstType)
                  (rightType := entries_firstOrder (entry_firstOrder firstType) count)
                  (ValueMeasurable.var ran (.tail (.tail .head)))))
                (Interpretation.bind (rest.interpretation.rename tailed skipEntry)
                  (Interpretation.ret _
                    (rowEvidence environment firstType result shape count).measurable)))) }

/-- A bind draws what its source delivers and runs the continuation's program
at it. At a point it binds the dual result for the continuation's program and
multiplies the continuation's weight jets by the source's, by the product rule.
At entries it runs the continuation once at each entry. -/
@[trust_claim] noncomputable def bind {first ty : Ty} {environment : FirstOrderContext context}
    {firstType : FirstOrder first} {result : FirstOrder ty}
    {sourceShape continuationShape : ReadoutShape}
    (source : Generated environment firstType sourceShape)
    (continuation : Generated (FirstOrderContext.cons firstType environment) result
      continuationShape) :
    Generated environment result (sourceShape.bind continuationShape) :=
  match sourceShape, continuationShape, source, continuation with
  | .point, .point, source, continuation =>
    { program := .bind source.program
        (.bind (.ret (.projectFirst (.var .head)))
          (.bind (continuation.program.rename (skipPair _))
            (.ret (.pair (.projectFirst (.var .head))
              (binary Body.mul (.projectSecond (.var (.tail (.tail .head))))
                (.projectSecond (.var .head)))))))
      interpretation :=
        let drawn := FirstOrderContext.cons (.product (dual_firstOrder firstType) jetFirstOrder)
          (dual_firstOrderContext environment)
        let bound := FirstOrderContext.cons (dual_firstOrder firstType) drawn
        let returned := FirstOrderContext.cons (.product (dual_firstOrder result) jetFirstOrder) bound
        Interpretation.bind source.interpretation
          (Interpretation.bind
            (Interpretation.ret _ (ValueMeasurable.fst (leftType := dual_firstOrder firstType)
              (rightType := jetFirstOrder) (ValueMeasurable.var drawn .head)))
            (Interpretation.bind (continuation.interpretation.rename bound (skipPair _))
              (Interpretation.ret _ (ValueMeasurable.pair
                (ValueMeasurable.fst (leftType := dual_firstOrder result) (rightType := jetFirstOrder)
                  (ValueMeasurable.var returned .head))
                (binaryEvidence (Body.mulEvidence returned)
                  ⟨_, ValueMeasurable.snd (leftType := dual_firstOrder firstType)
                    (rightType := jetFirstOrder) (ValueMeasurable.var returned (.tail (.tail .head)))⟩
                  ⟨_, ValueMeasurable.snd (leftType := dual_firstOrder result)
                    (rightType := jetFirstOrder)
                    (ValueMeasurable.var returned .head)⟩).measurable)))) }
  | .point, .terms count, source, continuation =>
    { program := .bind source.program
        (.bind (.ret (.projectFirst (.var .head)))
          (.bind (continuation.program.rename (skipPair _))
            (.ret (scaleEntries (.projectSecond (.var (.tail (.tail .head)))) count (.var .head)))))
      interpretation :=
        let drawn := FirstOrderContext.cons (entry_firstOrder firstType)
          (dual_firstOrderContext environment)
        let bound := FirstOrderContext.cons (dual_firstOrder firstType) drawn
        let returned := FirstOrderContext.cons
          (entries_firstOrder (entry_firstOrder result) count) bound
        Interpretation.bind source.interpretation
          (Interpretation.bind
            (Interpretation.ret _ (ValueMeasurable.fst (leftType := dual_firstOrder firstType)
              (rightType := jetFirstOrder) (ValueMeasurable.var drawn .head)))
            (Interpretation.bind (continuation.interpretation.rename bound (skipPair _))
              (Interpretation.ret _ (scaleEntriesEvidence (result := result)
                ⟨_, ValueMeasurable.snd (leftType := dual_firstOrder firstType)
                  (rightType := jetFirstOrder) (ValueMeasurable.var returned (.tail (.tail .head)))⟩
                count (ValueEvidence.mk (result := entries_firstOrder (entry_firstOrder result) count)
                  _ (ValueMeasurable.var returned .head))).measurable))) }
  | .terms count, _, source, continuation =>
    { program := .bind source.program
        (runEntries (environment := environment) (firstType := firstType) continuation count).program
      interpretation := Interpretation.bind source.interpretation
        (runEntries (environment := environment) (firstType := firstType) continuation
          count).interpretation }

/-- A normalization draws the source's pair and divides its weight jet by the
supplied jet of the source's mass, by the quotient rule. What the mass jet must
be is the normalization rule's premise. -/
@[trust_claim] noncomputable def normalize {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} (source : Generated environment result)
    (mass : dualCtx context ⊢ Jet)
    (massEvidence : ValueEvidence (dual_firstOrderContext environment) jetFirstOrder mass) :
    Generated environment result where
  program := .bind source.program
    (.ret (.pair (.projectFirst (.var .head))
      (binary Body.div (.projectSecond (.var .head)) (mass.weaken _))))
  interpretation :=
    let drawn := FirstOrderContext.cons (.product (dual_firstOrder result) jetFirstOrder)
      (dual_firstOrderContext environment)
    Interpretation.bind source.interpretation
      (Interpretation.ret _ (ValueMeasurable.pair
        (ValueMeasurable.fst (leftType := dual_firstOrder result) (rightType := jetFirstOrder)
          (ValueMeasurable.var drawn .head))
        (binaryEvidence (Body.divEvidence drawn)
          ⟨_, ValueMeasurable.snd (leftType := dual_firstOrder result) (rightType := jetFirstOrder)
            (ValueMeasurable.var drawn .head)⟩
          ⟨_, ValueMeasurable.rename massEvidence.measurable drawn (Renaming.weaken _)⟩).measurable))

end Generated

end RePPL.Ag.Continuous.ADEV
