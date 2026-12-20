module
import RePPL.Meta.ArmEquations
import RePPL.Ch.Syntax.Type.WalkSimp
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.ADEV.Requests.Directional
public import RePPL.Ch.Carrier.Reduce
public import Probability.Analysis.Real.Calculus
public import Probability.Analysis.Real.Composition
public import Probability.Analysis.Real.Sided
public import Probability.Real.Grind
public import Probability.Analysis.Exponential.Derivative
public import Probability.Analysis.Sqrt
public import Probability.Analysis.Logarithm.Derivative
public import Probability.Analysis.Trigonometric
public import Probability.Analysis.Arctangent.Function
public import Probability.Analysis.Gaussian.Cdf.Logarithm
public import Probability.Analysis.Gaussian.Curve
public import RePPL.Ch.Syntax.Notation
public import RePPL.Ch.Surface
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Dual.Core

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type RePPL.Ch.Syntax RePPL.Ch.Carrier.Space
open RePPL.Ch.Syntax.FirstOrder hiding index tensor

@[reducible] def dualReal (domain : Domain) : Option Domain → Ty
  | some primal => .product (.real primal) (.real .all)
  | none => .real domain

@[reducible] def dualTypeAlgebra :
    TyFold.Algebra (fun _ => Ty) (fun {children} _ => Fields children)
      (fun {ctors} _ => FieldList ctors) where
  unit := .unit
  bool := .bool
  atom := .atom
  nat := .nat
  real := fun domain => dualReal domain domain.dualPrimal
  index := Ty.index
  product := fun _ _ => Ty.product
  sum := fun _ _ => Ty.sum
  arrow := fun _ _ => Ty.arrow
  tensor := fun shape _ => Ty.tensor shape
  thunk := fun grade _ => Ty.thunk grade
  data := fun children _ sort fields => .data children fields sort
  fieldsNil := .nil
  fieldsCons := fun _ _ => Fields.cons
  listNil := .nil
  listCons := fun _ _ => FieldList.cons

@[reducible] def dualTy (ty : Ty) : Ty := TyFold.walk dualTypeAlgebra ty

@[reducible] def dualFields {children : Children} (fields : Fields children) : Fields children :=
  TyFold.walkFields dualTypeAlgebra fields

@[reducible] def dualFieldList {ctors : List (List Nat)} (fields : FieldList ctors) :
    FieldList ctors :=
  TyFold.walkList dualTypeAlgebra fields

run_meta FoldStep.addTyFoldUnfolding ``dualTy ``dualFields ``dualFieldList `RePPL.Ch.Syntax.Type.Fold.TyFold

@[reducible] def dualCtx : Ctx → Ctx
  | [] => []
  | ty :: rest => dualTy ty :: dualCtx rest

def dualVar : {context : Ctx} → {ty : Ty} → Var context ty → Var (dualCtx context) (dualTy ty)
  | _ :: _, _, .head => .head
  | _ :: _, _, .tail boundVar => .tail (dualVar boundVar)

def dualRenaming :
    {source target : Ctx} → Renaming source target → Renaming (dualCtx source) (dualCtx target)
  | [], _, _, _, boundVar => nomatch boundVar
  | _ :: _, _, rename, _, .head => dualVar (rename .head)
  | _ :: _, _, rename, _, .tail boundVar => dualRenaming (fun rest => rename (.tail rest)) boundVar

theorem dualRenaming_dualVar {source target : Ctx} (rename : Renaming source target) {ty : Ty}
    (boundVar : Var source ty) :
    dualRenaming rename (dualVar boundVar) = dualVar (rename boundVar) := by
  induction boundVar with
  | head => rfl
  | tail boundVar ih => exact ih (rename := fun rest => rename (.tail rest))

theorem dualRenaming_tail {source target : Ctx} {bound : Ty} (rename : Renaming source target) :
    @dualRenaming source (bound :: target) (fun boundVar => Var.tail (rename boundVar)) =
      fun {_} boundVar => Var.tail (other := dualTy bound) (dualRenaming rename boundVar) := by
  induction source with
  | nil => funext ty boundVar; exact nomatch boundVar
  | cons head rest ih =>
      funext ty boundVar
      cases boundVar with
      | head => rfl
      | tail boundVar =>
          exact congrFun (congrFun (ih (rename := fun rest => rename (.tail rest))) _) boundVar

theorem dualRenaming_lift {source target : Ctx} {bound : Ty} (rename : Renaming source target) :
    @dualRenaming (bound :: source) (bound :: target) (Renaming.lift rename) =
      @Renaming.lift (dualCtx source) (dualCtx target) (dualTy bound) (dualRenaming rename) := by
  funext ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar => exact congrFun (congrFun (dualRenaming_tail rename) _) boundVar

theorem dualRenaming_id {context : Ctx} :
    @dualRenaming context context Renaming.id = @Renaming.id (dualCtx context) := by
  induction context with
  | nil => funext ty boundVar; exact nomatch boundVar
  | cons head rest ih =>
      funext ty boundVar
      cases boundVar with
      | head => rfl
      | tail boundVar =>
          change dualRenaming (fun rest => Var.tail (other := head) (Renaming.id rest)) boundVar =
            Var.tail boundVar
          rw [dualRenaming_tail (bound := head) (Renaming.id (context := rest)), ih]
          rfl

theorem dualRenaming_weaken {context : Ctx} (bound : Ty) :
    @dualRenaming context (bound :: context) (Renaming.weaken bound) =
      @Renaming.weaken (dualCtx context) (dualTy bound) := by
  change @dualRenaming context (bound :: context) (fun boundVar => Var.tail (Renaming.id boundVar)) = _
  rw [dualRenaming_tail, dualRenaming_id]
  rfl

private def dualTotalAlgebra :
    TyFold.Algebra (fun ty => (dualTy ty).total = ty.total)
      (fun fields => (dualFields fields).total = fields.total)
      (fun fields => (dualFieldList fields).total = fields.total) where
  unit := rfl
  bool := rfl
  atom := rfl
  nat := rfl
  real := by intro domain; cases domain <;> rfl
  index := fun _ => rfl
  product := fun left right first second => by
    change ((dualTy left).total && (dualTy right).total) = (left.total && right.total)
    rw [first, second]
  sum := fun left right first second => by
    change ((dualTy left).total && (dualTy right).total) = (left.total && right.total)
    rw [first, second]
  arrow := fun left right first second => by
    change ((dualTy left).total && (dualTy right).total) = (left.total && right.total)
    rw [first, second]
  tensor := fun _ _ element => element
  thunk := fun _ _ _ => rfl
  data := fun _ _ _ fields => fields
  fieldsNil := rfl
  fieldsCons := fun head tail first second => by
    change ((dualFieldList head).total && (dualFields tail).total) = (head.total && tail.total)
    rw [first, second]
  listNil := rfl
  listCons := fun field tail first second => by
    change ((dualTy field).total && (dualFieldList tail).total) = (field.total && tail.total)
    rw [first, second]

theorem dualTy_total (ty : Ty) : (dualTy ty).total = ty.total := TyFold.walk dualTotalAlgebra ty

theorem dualFields_total {children : Children} (fields : Fields children) :
    (dualFields fields).total = fields.total :=
  TyFold.walkFields dualTotalAlgebra fields

mutual

def dualKey : {ty : Ty} → Key ty → Key (dualTy ty)
  | _, .unit => .unit
  | _, .bool => .bool
  | _, .nat => .nat
  | _, .index shape => .index shape
  | _, .product left right => .product (dualKey left) (dualKey right)
  | _, .sum left right => .sum (dualKey left) (dualKey right)
  | _, .tensor shape element => .tensor shape (dualKey element)
  | _, .data sort fields => .data sort (dualKeyFields fields)

def dualKeyFields :
    {children : Children} →
      {fields : Fields children} →
      KeyFields fields →
      KeyFields (dualFields fields)
  | _, _, .nil => .nil
  | _, _, .cons head tail => .cons (dualKeyFieldList head) (dualKeyFields tail)

def dualKeyFieldList :
    {ctors : List (List Nat)} →
      {fields : FieldList ctors} →
      KeyFieldList fields →
      KeyFieldList (dualFieldList fields)
  | _, _, .nil => .nil
  | _, _, .cons head tail => .cons (dualKey head) (dualKeyFieldList tail)
end

mutual

theorem dual_firstOrder : {ty : Ty} → FirstOrder ty → FirstOrder (dualTy ty)
  | _, .unit => .unit
  | _, .bool => .bool
  | _, .atom => .atom
  | _, .nat => .nat
  | _, .real .all => .product (.real .all) (.real .all)
  | _, .real .nonneg => .product (.real .nonneg) (.real .all)
  | _, .real .positive => .product (.real .positive) (.real .all)
  | _, .real .nonzero => .product (.real .nonzero) (.real .all)
  | _, .real .aboveMinusOne => .product (.real .aboveMinusOne) (.real .all)
  | _, .real .unitInterval => .real .unitInterval
  | _, .index shape => .index shape
  | _, .product left right => .product (dual_firstOrder left) (dual_firstOrder right)
  | _, .sum left right => .sum (dual_firstOrder left) (dual_firstOrder right)
  | _, .tensor shape element => .tensor shape (dual_firstOrder element)
  | _, .memo key result => .memo (dualKey key) (dual_firstOrder result)
  | _, .data sort fields => .data sort (dual_firstOrderFields fields)

theorem dual_firstOrderFields :
    {children : Children} →
      {fields : Fields children} →
      FirstOrderFields fields →
      FirstOrderFields (dualFields fields)
  | _, _, .nil => .nil
  | _, _, .cons head tail => .cons (dual_firstOrderFieldList head) (dual_firstOrderFields tail)

theorem dual_firstOrderFieldList :
    {ctors : List (List Nat)} →
      {fields : FieldList ctors} →
      FirstOrderFieldList fields →
      FirstOrderFieldList (dualFieldList fields)
  | _, _, .nil => .nil
  | _, _, .cons head tail => .cons (dual_firstOrder head) (dual_firstOrderFieldList tail)
end

theorem dual_firstOrderContext :
    {context : Ctx} → FirstOrderContext context → FirstOrderContext (dualCtx context)
  | [], _ => True.intro
  | _ :: _, evidence => ⟨dual_firstOrder evidence.1, dual_firstOrderContext evidence.2⟩

abbrev JetAt (domain : Domain) : Ty := .product (.real domain) (.real .all)

abbrev NNJet : Ty := JetAt .nonneg

abbrev Jet : Ty := ty% ℝ × ℝ

abbrev PJet : Ty := ty% ℝ>0 × ℝ

abbrev NJet : Ty := .product (.real .nonzero) (.real .all)

abbrev AJet : Ty := .product (.real .aboveMinusOne) (.real .all)

abbrev binary {context : Ctx} {left right result : Ty} (body : (context, left × right) ⊢ result)
    (leftValue : context ⊢ left) (rightValue : context ⊢ right) : context ⊢ result :=
  ch% let inputs := (leftValue, rightValue); body

abbrev unary {context : Ctx} {argument result : Ty} (body : (context, argument) ⊢ result)
    (value : context ⊢ argument) : context ⊢ result := ch% let input := value; body

@[reducible] def dualCast {context : Ctx} {ty other : Ty} (same : ty = other)
    (value : context ⊢ ty) : context ⊢ other :=
  same ▸ value

theorem dualCast_admitted {context : Ctx} {ty other : Ty} (same : ty = other)
    (value : context ⊢ ty) : Phrase.admitted (dualCast same value) = Phrase.admitted value := by
  subst same
  rfl

theorem dualTy_real {domain : Domain} (moving : domain.dualPrimal = some domain) :
    dualTy (.real domain) = JetAt domain := by
  change dualReal domain domain.dualPrimal = _
  rw [moving]

theorem value_eval_of_eq (interpretation : Base) {context : Ctx} {ty : Ty}
    {value other : context ⊢ ty} (same : value = other) {pure : Pure value} {otherPure : Pure other}
    (environment : Env interpretation context) :
    value.eval interpretation pure environment =
      other.eval interpretation otherPure environment := by
  cases same
  rfl

@[reducible] def widenValue {context : Ctx} {d e : Domain} (le : d ≤ e)
    (value : context ⊢ (.real d)) : context ⊢ (.real e) :=
  if same : d = e then dualCast (congrArg Ty.real same) value else ch% Val.widen le value

theorem widenValue_admitted {context : Ctx} {d e : Domain} (le : d ≤ e)
    (value : context ⊢ (.real d)) : (widenValue le value).admitted = value.admitted := by
  unfold widenValue
  split
  · exact dualCast_admitted _ value
  · rfl

theorem widenValue_eval_val (interpretation : Base) {context : Ctx} {d e : Domain} (le : d ≤ e)
    (value : context ⊢ (.real d)) (pure : Pure (widenValue le value))
    (environment : Env interpretation context) :
    ((widenValue le value).eval interpretation pure environment).val =
      (value.eval interpretation ((widenValue_admitted le value).symm.trans pure)
        environment).val := by
  let inputPure : Pure value := (widenValue_admitted le value).symm.trans pure
  by_cases same : d = e
  · subst e
    have equal : widenValue le value = value := by simp [widenValue, dualCast]
    exact congrArg Subtype.val
      (value_eval_of_eq interpretation equal (pure := pure) (otherPure := inputPure) environment)
  · have equal : widenValue le value = .widen le value := by simp [widenValue, same]
    have evaluated :=
      value_eval_of_eq interpretation equal (pure := pure) (otherPure := inputPure) environment
    refine (congrArg Subtype.val evaluated).trans ?_
    simp only [phrase_eval, UnaryOp.eval]

namespace Body

variable {context : Ctx}

abbrev leftPrimal : (context, Jet × Jet) ⊢ ℝ := ch% jets ⊢ jets.1.1

abbrev leftTangent : (context, Jet × Jet) ⊢ ℝ := ch% jets ⊢ jets.1.2

abbrev rightPrimal : (context, Jet × Jet) ⊢ ℝ := ch% jets ⊢ jets.2.1

abbrev rightTangent : (context, Jet × Jet) ⊢ ℝ := ch% jets ⊢ jets.2.2

variable {left right : Ty}

abbrev firstPrimal : (context, (left × ℝ) × right × ℝ) ⊢ left := ch% jets ⊢ jets.1.1

abbrev firstTangent : (context, (left × ℝ) × right × ℝ) ⊢ ℝ := ch% jets ⊢ jets.1.2

abbrev secondPrimal : (context, (left × ℝ) × right × ℝ) ⊢ right := ch% jets ⊢ jets.2.1

abbrev secondTangent : (context, (left × ℝ) × right × ℝ) ⊢ ℝ := ch% jets ⊢ jets.2.2

def add {d e r : Domain} (row : d.addRow e = some r) : (context, JetAt d × JetAt e) ⊢ JetAt r :=
  ch% (Val.add row firstPrimal secondPrimal, firstTangent + secondTangent)

def sub : (context, Jet × Jet) ⊢ Jet := ch% (leftPrimal - rightPrimal, leftTangent - rightTangent)

def mul {d e r : Domain} (row : d.mulRow e = some r) : (context, JetAt d × JetAt e) ⊢ JetAt r :=
  ch% (Val.mul row firstPrimal secondPrimal,
    firstTangent * widenValue (Domain.le_all e) secondPrimal +
      widenValue (Domain.le_all d) firstPrimal * secondTangent)

def neg : (context, Jet) ⊢ Jet := ch% jet ⊢ (-jet.1, -jet.2)

def div {d e r : Domain} (row : d.divRow e = some r) : (context, JetAt d × JetAt e) ⊢ JetAt r :=
  ch% (Val.div row firstPrimal secondPrimal,
    Val.div (Domain.divRow_all_left row)
      (ch% firstTangent - widenValue (Domain.le_all r)
        (Val.div row firstPrimal secondPrimal) * secondTangent) secondPrimal)

def divClassified : (context, Jet × Jet) ⊢ Jet :=
  ch% jets ⊢ match toNonzero? rightPrimal with
    | inl _ => (0, 0)
    | inr denominator => binary (fun _operands => div (d := .all) (e := .nonzero) rfl)
        jets.1 (denominator, jets.2.2)

def sqrt {d r : Domain} (row : d.sqrtRow = some r) : (context, JetAt d) ⊢ JetAt r :=
  ch% jet ⊢ (Val.sqrt row jet.1,
    match toPositive? (Val.widen (Domain.le_all d) jet.1) with
    | inl _ => 0
    | inr rootValue => Val.div (d := .all) (e := .positive) rfl jet.2
        ((sqrt rootValue : ℝ>0) + sqrt rootValue))

def expPositive : (context, Jet) ⊢ PJet :=
  ch% jet ⊢ (exp jet.1,
    Val.widen (d := .positive) (e := .all) (by decide) (Val.exp jet.1) * jet.2)

def widen {d e : Domain} (le : d ≤ e) : (context, JetAt d) ⊢ JetAt e :=
  ch% jet ⊢ (Val.widen le jet.1, jet.2)

def clamp : (context, Jet) ⊢ NNJet :=
  ch% jet ⊢ (toNNReal jet.1,
    if 0 < jet.1 then jet.2 else
      if jet.1 < 0 then 0 else if 0 < jet.2 then jet.2 else 0)

def sin : (context, Jet) ⊢ Jet := ch% jet ⊢ (sin jet.1, cos jet.1 * jet.2)

def cos : (context, Jet) ⊢ Jet := ch% jet ⊢ (cos jet.1, -(sin jet.1) * jet.2)

def atan : (context, Jet) ⊢ Jet :=
  ch% jet ⊢ (atan jet.1, Val.div (d := .all) (e := .positive) rfl jet.2
    (Val.add (d := .positive) (e := .nonneg) rfl
      (Val.rat .positive ⟨1, by decide⟩) (toNNReal (jet.1 * jet.1))))

def logNormalCdf : (context, Jet) ⊢ Jet :=
  ch% jet ⊢ (logNormalCdf jet.1,
    Val.widen (d := .positive) (e := .all) (by decide) (Val.exp
      ((-(Val.div (d := .all) (e := .positive) rfl (jet.1 * jet.1)
        (Val.rat .positive ⟨2, by decide⟩)) -
        Val.div (d := .all) (e := .positive) rfl
          (Val.log (Val.mul (d := .positive) (e := .positive) rfl
            (Val.rat .positive ⟨2, by decide⟩) Val.pi))
          (Val.rat .positive ⟨2, by decide⟩)) - logNormalCdf jet.1)) * jet.2)

def tanh : (context, Jet) ⊢ Jet :=
  ch% jet ⊢ (Val.tanh jet.1, (1 - Val.tanh jet.1 * Val.tanh jet.1) * jet.2)

def log1pAboveMinusOne : (context, AJet) ⊢ Jet :=
  ch% jet ⊢ (log1p jet.1,
    match toPositive? (1 + Val.widen (d := .aboveMinusOne) (e := .all) (by decide) jet.1) with
    | inl _ => 0
    | inr denominator => Val.div (d := .all) (e := .positive) rfl jet.2 denominator)

abbrev classifyNonzero : (context, Jet) ⊢ Unit ⊕ NJet :=
  ch% jet ⊢ match toNonzero? jet.1 with
    | inl _ => inl ()
    | inr primal => inr (primal, jet.2)

abbrev classifyAboveMinusOne : (context, Jet) ⊢ Unit ⊕ AJet :=
  ch% jet ⊢ match toAboveMinusOne? jet.1 with
    | inl _ => inl ()
    | inr primal => inr (primal, jet.2)

abbrev classifyNNReal : (context, Jet) ⊢ Unit ⊕ NNJet :=
  ch% jet ⊢ match toNNReal? jet.1 with
    | inl _ => inl ()
    | inr primal => inr (primal, jet.2)

abbrev toPositive : (context, Jet) ⊢ Unit ⊕ PJet :=
  ch% jet ⊢ match toPositive? jet.1 with
    | inl _ => inl ()
    | inr primal => inr (primal, jet.2)

variable {shape : Shape}

abbrev primals {domain : Domain} (tensor : context ⊢ (JetAt domain)^shape) :
    context ⊢ (.tensor shape (.real domain)) :=
  ch% ⟨i ↦ tensor[i].1⟩

abbrev realPrimals {domain : Domain} (tensor : context ⊢ (JetAt domain)^shape) :
    context ⊢ ℝ^shape :=
  ch% ⟨i ↦ widenValue (Domain.le_all domain) tensor[i].1⟩

abbrev tangents {domain : Domain} (tensor : context ⊢ (JetAt domain)^shape) :
    context ⊢ ℝ^shape :=
  ch% ⟨i ↦ tensor[i].2⟩

abbrev entry {domain : Domain} : (context, (JetAt domain)^shape, Fin shape) ⊢ JetAt domain :=
  ch% tensor, index ⊢ tensor[index]

abbrev entryBelow {domain : Domain} {bound : Ty} :
    (context, (JetAt domain)^shape, Fin shape, bound) ⊢ JetAt domain :=
  ch% tensor, index, _ ⊢ tensor[index]

abbrev relativeTangent {domain : Domain} : (context, (JetAt domain)^shape, Fin shape) ⊢ ℝ :=
  ch% match toNonzero? (widenValue (Domain.le_all domain) (Val.fst entry)) with
    | inl _ => 0
    | inr primal => Val.div (d := .all) (e := .nonzero) rfl (Val.snd entryBelow) primal

def reduce {domain : Domain} (row : domain.numericRow = true) :
    Reduction → ((context, (JetAt domain)^shape) ⊢ JetAt domain)
  | .sum =>
      ch% tensor ⊢
          (Val.reduce .sum (.real domain row) (primals tensor), sum (tangents tensor))
  | .prod =>
      ch% tensor ⊢
          (Val.reduce .prod (.real domain row) (primals tensor),
            widenValue (Domain.le_all domain) (Val.reduce .prod (.real domain row) (primals tensor)) *
              sum (Val.tabulate (shape := shape) (fun index => relativeTangent)))
  | .max =>
      ch% tensor ⊢
          (Val.reduce .max (.real domain row) (primals tensor),
            maximum (Val.tabulate (shape := shape) (fun index =>
              if Val.lt domain (Val.fst entry) (Val.reduce .max (.real domain row) (primals tensor))
              then minimum (tangents tensor) else Val.snd entry)))
  | .min =>
      ch% tensor ⊢
          (Val.reduce .min (.real domain row) (primals tensor),
            minimum (Val.tabulate (shape := shape) (fun index =>
              if Val.lt domain (Val.reduce .min (.real domain row) (primals tensor)) (Val.fst entry)
              then maximum (tangents tensor) else Val.snd entry)))

def dotGeneral {lhsShape rhsShape outShape : Shape} {domain : Domain}
    (spec : DotGeneralSpec) (row : domain.numericRow = true)
    (valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape)) :
    (context, (JetAt domain)^lhsShape × (JetAt domain)^rhsShape) ⊢ (JetAt domain)^outShape :=
  ch% inputs ⊢ ⟨k ↦
    ((Val.dotGeneral spec (.real domain row) valid.down
        (primals inputs.1) (primals inputs.2))[k],
      (Val.dotGeneral spec (.real .all rfl) valid.down
        (tangents inputs.1) (realPrimals inputs.2))[k] +
      (Val.dotGeneral spec (.real .all rfl) valid.down
        (realPrimals inputs.1) (tangents inputs.2))[k])⟩

def scatterAdd {targetShape updateShape : Shape} {domain : Domain}
    (row : domain.numericRow = true) :
    (context, (JetAt domain)^targetShape × ((Fin targetShape)^updateShape × (JetAt domain)^updateShape)) ⊢
      (JetAt domain)^targetShape :=
  ch% inputs ⊢ ⟨k ↦
    ((Val.scatterAdd (.real domain row)
        (primals inputs.1) inputs.2.1 (primals inputs.2.2))[k],
     (Val.scatterAdd (.real .all rfl)
        (tangents inputs.1) inputs.2.1 (tangents inputs.2.2))[k])⟩

end Body

abbrev UnaryOp.dual {context : Ctx} :
    {argument result : Ty} →
      UnaryOp argument result →
      (context ⊢ dualTy argument) →
      (context ⊢ dualTy result)
  | _, _, .widen (d := d) (e := e) le => by
      cases d <;> cases e <;> simp_all [LE.le, Domain.leb]
      all_goals first
        | exact id
        | exact unary (Body.widen (by decide))
        | exact fun child => ch% (Val.widen (e := .all) (by decide) child, 0)
        | exact fun child => ch% (Val.widen (e := .nonneg) (by decide) child, 0)
        | exact fun child => ch% (Val.widen (e := .aboveMinusOne) (by decide) child, 0)
  | _, _, .clamp => unary Body.clamp
  | _, _, .classify .all =>
      unary (ch% jet ⊢ match Val.classify .all jet.1 with
            | inl _ => inl ()
            | inr primal => inr (primal, jet.2))
  | _, _, .classify .nonneg => unary Body.classifyNNReal
  | _, _, .classify .positive => unary Body.toPositive
  | _, _, .classify .nonzero => unary Body.classifyNonzero
  | _, _, .classify .aboveMinusOne => unary Body.classifyAboveMinusOne
  | _, _, .classify .unitInterval =>
      unary (ch% jet ⊢ match Val.classify .unitInterval jet.1 with
            | inl _ => inl ()
            | inr primal => inr primal)
  | _, _, .sqrt row =>
      fun child =>
        let moving := Domain.sqrtRow_dual row
        dualCast (dualTy_real moving.2).symm
          (unary (Body.sqrt row) (dualCast (dualTy_real moving.1) child))
  | _, _, .exp => unary Body.expPositive
  | _, _, .log => unary (ch% jet ⊢ (log jet.1, jet.2 / jet.1))
  | _, _, .log1p => unary Body.log1pAboveMinusOne
  | _, _, .natToReal => fun child => ch% (Val.natToReal child, 0)
  | _, _, .natFloor => fun child => ch% natFloor (Val.fst child)
  | _, _, .neg => unary Body.neg
  | _, _, .lgamma => fun child => ch% (Val.lgamma (Val.fst child), 0)
  | _, _, .sin => unary Body.sin
  | _, _, .cos => unary Body.cos
  | _, _, .atan => unary Body.atan
  | _, _, .normalCdf => fun child => ch% normalCdf (Val.fst child)
  | _, _, .logNormalCdf => unary Body.logNormalCdf
  | _, _, .tanh => unary Body.tanh
  | _, _, .logistic => fun child => ch% logistic (Val.fst child)

abbrev BinaryOp.dual {context : Ctx} :
    {left right result : Ty} →
      BinaryOp left right result →
      (context ⊢ dualTy left) →
      (context ⊢ dualTy right) →
      (context ⊢ dualTy result)
  | _, _, _, .add row =>
      fun left right =>
        let moving := Domain.addRow_dual row
        dualCast (dualTy_real moving.2.2).symm
          (binary (Body.add row) (dualCast (dualTy_real moving.1) left)
            (dualCast (dualTy_real moving.2.1) right))
  | _, _, _, .mul row =>
      fun left right =>
        let moving := Domain.mulRow_dual row
        dualCast (dualTy_real moving.2.2).symm
          (binary (Body.mul row) (dualCast (dualTy_real moving.1) left)
            (dualCast (dualTy_real moving.2.1) right))
  | _, _, _, .div row =>
      fun left right =>
        let moving := Domain.divRow_dual row
        dualCast (dualTy_real moving.2.2).symm
          (binary (Body.div row) (dualCast (dualTy_real moving.1) left)
            (dualCast (dualTy_real moving.2.1) right))
  | _, _, _, .sub => binary Body.sub
  | _, _, _, .lt .all => fun left right => ch% Val.lt .all (Val.fst left) (Val.fst right)
  | _, _, _, .lt .nonneg => fun left right => ch% Val.lt .nonneg (Val.fst left) (Val.fst right)
  | _, _, _, .lt .positive => fun left right => ch% Val.lt .positive (Val.fst left) (Val.fst right)
  | _, _, _, .lt .nonzero => fun left right => ch% Val.lt .nonzero (Val.fst left) (Val.fst right)
  | _, _, _, .lt .aboveMinusOne =>
      fun left right => ch% Val.lt .aboveMinusOne (Val.fst left) (Val.fst right)
  | _, _, _, .lt .unitInterval => .lt .unitInterval
  | _, _, _, .natEq => .natEq
  | _, _, _, .natAdd => .natAdd
  | _, _, _, .natSub => .natSub
  | _, _, _, .natMul => .natMul
  | _, _, _, .natDiv => .natDiv
  | _, _, _, .natMod => .natMod
  | _, _, _, .natLt => .natLt

abbrev NullaryOp.dual {context : Ctx} : {result : Ty} → NullaryOp result → (context ⊢ dualTy result)
  | _, .pi => ch% (Val.pi, 0)
  | _, .positions shape => .nullary (.positions shape)

abbrev Numeric.dualReduce {context : Ctx} {shape : Shape} :
    {element : Ty} →
      Numeric element →
      Reduction →
      (context ⊢ dualTy (.tensor shape element)) →
      (context ⊢ dualTy element)
  | _, .real domain row, op =>
      fun tensor =>
        let moving := (Domain.addRow_dual (Domain.numeric_add row)).1
        dualCast (dualTy_real moving).symm
          (unary (Body.reduce row op)
            (dualCast (congrArg (Ty.tensor shape) (dualTy_real moving)) tensor))

abbrev Numeric.dualDotGeneral {context : Ctx} {lhsShape rhsShape outShape : Shape} :
    {element : Ty} →
      (spec : DotGeneralSpec) →
      Numeric element →
      PLift (spec.outputShape? lhsShape rhsShape = some outShape) →
      (context ⊢ dualTy (.tensor lhsShape element)) →
      (context ⊢ dualTy (.tensor rhsShape element)) →
      (context ⊢ dualTy (.tensor outShape element))
  | _, spec, .real domain row, valid =>
      fun lhs rhs =>
        let moving := (Domain.addRow_dual (Domain.numeric_add row)).1
        dualCast (congrArg (Ty.tensor outShape) (dualTy_real moving)).symm
          (binary (Body.dotGeneral spec row valid)
            (dualCast (congrArg (Ty.tensor lhsShape) (dualTy_real moving)) lhs)
            (dualCast (congrArg (Ty.tensor rhsShape) (dualTy_real moving)) rhs))

abbrev Numeric.dualScatterAdd {context : Ctx} {targetShape updateShape : Shape} :
    {element : Ty} →
      Numeric element →
      (context ⊢ dualTy (.tensor targetShape element)) →
      (context ⊢ dualTy (.tensor updateShape (.index targetShape))) →
      (context ⊢ dualTy (.tensor updateShape element)) →
      (context ⊢ dualTy (.tensor targetShape element))
  | _, .real domain row =>
      fun baseTensor indices updates =>
        let moving := (Domain.addRow_dual (Domain.numeric_add row)).1
        dualCast (congrArg (Ty.tensor targetShape) (dualTy_real moving)).symm
          (unary (Body.scatterAdd row)
            (.pair
              (dualCast (congrArg (Ty.tensor targetShape) (dualTy_real moving)) baseTensor)
              (.pair indices
                (dualCast (congrArg (Ty.tensor updateShape) (dualTy_real moving)) updates))))

end RePPL.Inference.ADEV.Dual.Core

namespace RePPL.Ch

open Inference.ADEV.Dual.Core (dualTy)

/-- The dual of a literal form at an entry place, read by recursion on the form.
A top-place form has no entry dual, and the place equation rules it out. -/
def Syntax.Core.LiteralForm.dualAt :
    {place : LiteralPlace} →
      {ty : Type.Ty} →
      LiteralForm place ty →
      place = .entry →
      LiteralForm .entry (dualTy ty)
  | _, _, .bool, _ => .bool
  | _, _, .nat, _ => .nat
  | _, _, .real .all, _ => .product (.real .all) (.real .all)
  | _, _, .real .nonneg, _ => .product (.real .nonneg) (.real .all)
  | _, _, .real .positive, _ => .product (.real .positive) (.real .all)
  | _, _, .real .nonzero, _ => .product (.real .nonzero) (.real .all)
  | _, _, .real .aboveMinusOne, _ => .product (.real .aboveMinusOne) (.real .all)
  | _, _, .real .unitInterval, _ => .real .unitInterval
  | _, _, .index shape, _ => .index shape
  | _, _, .product left right, _ => .product (left.dualAt rfl) (right.dualAt rfl)
  | _, _, .tensor shape element, _ => .tensor shape (element.dualAt rfl)
  | _, _, .atom, entry => nomatch entry
termination_by structural _ _ form => form

def Syntax.Core.LiteralForm.dual {ty : Type.Ty} (form : LiteralForm .entry ty) :
    LiteralForm .entry (dualTy ty) :=
  form.dualAt rfl

/-- The jet of an entry literal's value, read by recursion on the form. -/
def Syntax.Core.LiteralForm.jetAt :
    {place : LiteralPlace} →
      {ty : Type.Ty} →
      (form : LiteralForm place ty) →
      (entry : place = .entry) →
      form.Carrier →
      (form.dualAt entry).Carrier
  | _, _, .bool, _, value => value
  | _, _, .nat, _, value => value
  | _, _, .real .all, _, value => (value, ⟨0, rfl⟩)
  | _, _, .real .nonneg, _, value => (value, ⟨0, rfl⟩)
  | _, _, .real .positive, _, value => (value, ⟨0, rfl⟩)
  | _, _, .real .nonzero, _, value => (value, ⟨0, rfl⟩)
  | _, _, .real .aboveMinusOne, _, value => (value, ⟨0, rfl⟩)
  | _, _, .real .unitInterval, _, value => value
  | _, _, .index _, _, value => value
  | _, _, .product left right, _, value => (left.jetAt rfl value.1, right.jetAt rfl value.2)
  | _, _, .tensor _ element, _, value => Type.Shape.Curried.map (element.jetAt rfl) value
  | _, _, .atom, entry, _ => nomatch entry
termination_by structural _ _ form => form

def Syntax.Core.LiteralForm.jet {ty : Type.Ty} (form : LiteralForm .entry ty)
    (value : form.Carrier) : form.dual.Carrier :=
  form.jetAt rfl value

def Syntax.Core.LiteralForm.dualValue {context : Ctx} :
    {ty : Type.Ty} → (form : LiteralForm .top ty) → form.Carrier → Val context (dualTy ty)
  | _, .bool, value => .bool value
  | _, .nat, value => .nat value
  | _, .atom, value => .atom value
  | _, .real .all, value => ch% (Val.rat .all value, 0)
  | _, .real .nonneg, value => ch% (Val.rat .nonneg value, 0)
  | _, .real .positive, value => ch% (Val.rat .positive value, 0)
  | _, .real .nonzero, value => ch% (Val.rat .nonzero value, 0)
  | _, .real .aboveMinusOne, value => ch% (Val.rat .aboveMinusOne value, 0)
  | _, .real .unitInterval, value => .rat .unitInterval value
  | _, .index shape, value => .literal (.index shape) value
  | _, .tensor shape element, value =>
      .literal (.tensor shape element.dual) (Type.Shape.Curried.map element.jet value)

theorem Syntax.Core.LiteralForm.dualValue_admitted {context : Ctx} {ty : Type.Ty}
    (form : LiteralForm .top ty) (value : form.Carrier) :
    (form.dualValue (context := context) value).admitted = true := by
  cases form with
  | real domain => cases domain <;> rfl
  | _ => rfl

end RePPL.Ch

namespace RePPL.Inference.ADEV.Dual.Core

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type RePPL.Ch.Syntax RePPL.Ch.Carrier.Space
open RePPL.Ch.Syntax.FirstOrder hiding index tensor

variable {side : Side}

def DualMotive (context : Ctx) : Judgment → Type
  | .val ty => dualCtx context ⊢ dualTy ty
  | .code _ _ => PUnit
  | .args _ => PUnit

def zeroLawCode {context : Ctx} {result : Ty} : (grade : Grade) → Code context grade result
  | .sfin => ch% fail
  | .prob => ch% promote fail

theorem dualTy_children (child : Nat → Ty) :
    (head : Nat) →
      (rest : List Nat) →
      dualTy (Ty.children child head rest) = Ty.children (fun sort => dualTy (child sort)) head rest
  | _, [] => rfl
  | head, next :: rest =>
      congrArg (Ty.product (dualTy (child head))) (dualTy_children child next rest)

theorem dualTy_part (child : Nat → Ty) :
    (kids : List Nat) →
      (field : Ty) →
      dualTy (Ty.part child kids field) =
        Ty.part (fun sort => dualTy (child sort)) kids (dualTy field)
  | [], _ => rfl
  | head :: rest, field => congrArg (Ty.product (dualTy field)) (dualTy_children child head rest)

theorem dualTy_sumOf : (types : List Ty) → dualTy (Ty.sumOf types) = Ty.sumOf (types.map dualTy)
  | [] => rfl
  | [_] => rfl
  | ty :: next :: rest => congrArg (Ty.sum (dualTy ty)) (dualTy_sumOf (next :: rest))

theorem dual_parts (child : Nat → Ty) :
    {ctors : List (List Nat)} →
      (list : FieldList ctors) →
      (list.parts child).map dualTy = (dualFieldList list).parts fun sort => dualTy (child sort)
  | _, .nil => rfl
  | kids :: _, .cons field rest =>
      (congr (congrArg List.cons (dualTy_part child kids field)) (dual_parts child rest) : dualTy
            (Ty.part child kids field) :: (FieldList.parts child rest).map dualTy = _)

theorem dualTy_sumOf_parts (child : Nat → Ty) {ctors : List (List Nat)} (list : FieldList ctors) :
    dualTy (Ty.sumOf (list.parts child)) =
      Ty.sumOf ((dualFieldList list).parts fun sort => dualTy (child sort)) :=
  (dualTy_sumOf _).trans (congrArg Ty.sumOf (dual_parts child list))

theorem dualFields_at :
    {children : Children} →
      (fields : Fields children) →
      (sort : Nat) →
      (dualFields fields).at sort = dualFieldList (fields.at sort)
  | _, .nil, _ => rfl
  | _, .cons _ _, 0 => rfl
  | _, .cons _ tail, sort + 1 => dualFields_at tail sort

theorem dualTy_layer (children : Children) (fields : Fields children) (sort : Nat) :
    dualTy (Ty.layer children fields sort) = Ty.layer children (dualFields fields) sort := by
  change dualTy (Ty.sumOf ((fields.at sort).parts (.data children fields))) =
    Ty.sumOf (((dualFields fields).at sort).parts (.data children (dualFields fields)))
  rw [dualFields_at]
  exact dualTy_sumOf_parts (.data children fields) (fields.at sort)

theorem dualTy_algebraOver (child : Nat → Ty) :
    {children : Children} →
      (fields : Fields children) →
      (result : Nat → Ty) →
      dualTy (Fields.algebraOver child fields result) =
        Fields.algebraOver (fun sort => dualTy (child sort)) (dualFields fields) fun sort =>
          dualTy (result sort)
  | _, .nil, _ => rfl
  | _, .cons head .nil, result =>
      congrArg (fun argument => Ty.arrow argument (dualTy (result 0)))
        (dualTy_sumOf_parts child head)
  | _, .cons head (.cons next rest), result =>
      (congr
        (congrArg Ty.product
          (congrArg (fun argument => Ty.arrow argument (dualTy (result 0)))
            (dualTy_sumOf_parts child head)))
        (dualTy_algebraOver child (.cons next rest) fun sort => result (sort + 1)) :
        Ty.product _ _ = _)

theorem dualTy_getD (results : List Ty) (sort : Nat) :
    dualTy (results.getD sort .unit) = (results.map dualTy).getD sort .unit := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases results[sort]? <;> rfl

theorem dualTy_algebra {children : Children} (fields : Fields children) (results : List Ty) :
    dualTy (Ty.algebra fields results) = Ty.algebra (dualFields fields) (results.map dualTy) := by
  change dualTy (Fields.algebraOver _ fields _) = Fields.algebraOver _ (dualFields fields) _
  rw [dualTy_algebraOver]
  simp only [dualTy_getD]

@[trust_claim] def dualPhrase :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → DualMotive context judgment
  | _, _, .var boundVar => .var (dualVar boundVar)
  | _, _, .unit => .unit
  | _, _, .atomEq left right => .atomEq (dualPhrase left) (dualPhrase right)
  | _, _, .indexEq left right => .indexEq (dualPhrase left) (dualPhrase right)
  | _, _, .indexArith op left right => .indexArith op (dualPhrase left) (dualPhrase right)
  | _, _, .nullary op => NullaryOp.dual op
  | _, _, .literal form value => form.dualValue value
  | _, _, .pair left right => .pair (dualPhrase left) (dualPhrase right)
  | _, _, .projectFirst child => .projectFirst (dualPhrase child)
  | _, _, .projectSecond child => .projectSecond (dualPhrase child)
  | _, _, .inl child => .inl (dualPhrase child)
  | _, _, .inr child => .inr (dualPhrase child)
  | _, _, .valueSumCases scrutinee left right =>
      .valueSumCases (dualPhrase scrutinee) (dualPhrase left) (dualPhrase right)
  | _, _, .lam body => .lam (dualPhrase body)
  | _, _, .app function argument => .app (dualPhrase function) (dualPhrase argument)
  | _, _, .ite condition left right =>
      .ite (dualPhrase condition) (dualPhrase left) (dualPhrase right)
  | _, _, .unary op child => UnaryOp.dual op (dualPhrase child)
  | _, _, .binary op left right => BinaryOp.dual op (dualPhrase left) (dualPhrase right)
  | _, _, .reduce op numeric tensor => Numeric.dualReduce numeric op (dualPhrase tensor)
  | _, _, .tabulate body => .tabulate (dualPhrase body)
  | _, _, .tensorIndex tensor index => .tensorIndex (dualPhrase tensor) (dualPhrase index)
  | _, _, .dotGeneral spec numeric valid lhs rhs =>
      Numeric.dualDotGeneral spec numeric valid (dualPhrase lhs) (dualPhrase rhs)
  | _, _, .scatterAdd numeric baseTensor indices updates =>
      Numeric.dualScatterAdd numeric (dualPhrase baseTensor) (dualPhrase indices) (dualPhrase updates)
  | _, _, .roll (children := children) (fields := fields) (sort := sort) child =>
      .roll (dualCast (dualTy_layer children fields sort) (dualPhrase child))
  | _, _, .unroll (children := children) (fields := fields) (sort := sort) child same =>
      .unroll (dualPhrase child)
        ⟨(dualTy_layer children fields sort).symm.trans (congrArg dualTy same.down)⟩
  | _, _, .fold (fields := fields) (results := results) (sort := sort) algebra tree same =>
      .fold (results := results.map dualTy)
        (dualCast (dualTy_algebra fields results) (dualPhrase algebra)) (dualPhrase tree)
        ⟨(dualTy_getD results sort).symm.trans (congrArg dualTy same.down)⟩
  | _, _, .thunk (grade := grade) _ => .thunk (zeroLawCode grade)
  | _, _, .argsNil => ⟨⟩
  | _, _, .argsCons _ _ => ⟨⟩
  | _, _, .ret _ => ⟨⟩
  | _, _, .prim _ _ => ⟨⟩
  | _, _, .lift _ => ⟨⟩
  | _, _, .bind _ _ => ⟨⟩
  | _, _, .score _ => ⟨⟩
  | _, _, .sumCases _ _ _ => ⟨⟩
  | _, _, .superpose _ _ => ⟨⟩
  | _, _, .mem _ _ => ⟨⟩
  | _, _, .memRec _ _ _ _ => ⟨⟩
  | _, _, .vmap _ _ => ⟨⟩
  | _, _, .force _ => ⟨⟩
  | _, _, .promote _ => ⟨⟩
  | _, _, .fail => ⟨⟩
  | _, _, .fix _ _ => ⟨⟩
  | _, _, .rankFix _ _ _ _ => ⟨⟩
  | _, _, .foldM _ _ _ => ⟨⟩
  | _, _, .normalizeTotal _ => ⟨⟩
termination_by structural _ _ phrase => phrase

arm_equations dualPhrase

abbrev dualValue {context : Ctx} {ty : Ty} (value : context ⊢ ty) : dualCtx context ⊢ dualTy ty :=
  dualPhrase value

theorem dualCast_rename {source target : Ctx} {ty other : Ty} (same : ty = other)
    (value : source ⊢ ty) (rename : Renaming source target) :
    (dualCast same value).rename rename = dualCast same (value.rename rename) := by
  subst same
  rfl

private theorem widenValue_rename {source target : Ctx} {d e : Domain} (le : d ≤ e)
    (value : source ⊢ (.real d)) (rename : Renaming source target) :
    (widenValue le value).rename rename = widenValue le (value.rename rename) := by
  unfold widenValue
  split
  · exact dualCast_rename _ value rename
  · rfl

private theorem Body.mul_rename {source target : Ctx} {d e r : Domain} (row : d.mulRow e = some r)
    (rename : Renaming source target) :
    (Body.mul (context := source) row).rename (Renaming.lift rename) =
      Body.mul (context := target) row := by
  unfold Body.mul
  simp only [phrase_walk, widenValue_rename]
  rfl

private theorem Body.div_rename {source target : Ctx} {d e r : Domain} (row : d.divRow e = some r)
    (rename : Renaming source target) :
    (Body.div (context := source) row).rename (Renaming.lift rename) =
      Body.div (context := target) row := by
  unfold Body.div
  simp only [phrase_walk, widenValue_rename]
  rfl

private theorem Body.reduce_rename {source target : Ctx} {shape : Shape} {domain : Domain}
    (row : domain.numericRow = true) (op : Reduction) (rename : Renaming source target) :
    (Body.reduce (context := source) (shape := shape) row op).rename (Renaming.lift rename) =
      Body.reduce (context := target) (shape := shape) row op := by
  cases op with
  | prod =>
      unfold Body.reduce
      simp only [phrase_walk, widenValue_rename]
      rfl
  | sum | max | min => rfl

private theorem Body.dotGeneral_rename {source target : Ctx} {lhsShape rhsShape outShape : Shape}
    {domain : Domain} (spec : DotGeneralSpec) (row : domain.numericRow = true)
    (valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape))
    (rename : Renaming source target) :
    (Body.dotGeneral (context := source) spec row valid).rename (Renaming.lift rename) =
      Body.dotGeneral (context := target) spec row valid := by
  unfold Body.dotGeneral
  simp only [phrase_walk, widenValue_rename]
  rfl

private theorem Body.scatterAdd_rename {source target : Ctx} {targetShape updateShape : Shape}
    {domain : Domain} (row : domain.numericRow = true) (rename : Renaming source target) :
    (Body.scatterAdd (context := source) (targetShape := targetShape) (updateShape := updateShape)
      row).rename (Renaming.lift rename) =
      Body.scatterAdd (context := target) row :=
  rfl

theorem UnaryOp.dual_rename {source target : Ctx} {argument result : Ty}
    (op : UnaryOp argument result) (child : source ⊢ dualTy argument)
    (rename : Renaming source target) :
    (UnaryOp.dual op child).rename rename = UnaryOp.dual op (child.rename rename) := by
  cases op with
  | @widen d e le => cases d <;> cases e <;> cases le <;> rfl
  | @sqrt d r row =>
      rw [UnaryOp.dual, dualCast_rename]
      simp only [phrase_walk, dualCast_rename]
      rfl
  | classify d => cases d <;> rfl
  | _ => rfl

theorem BinaryOp.dual_rename {source target : Ctx} {left right result : Ty}
    (op : BinaryOp left right result) (leftValue : source ⊢ dualTy left)
    (rightValue : source ⊢ dualTy right) (rename : Renaming source target) :
    (BinaryOp.dual op leftValue rightValue).rename rename =
      BinaryOp.dual op (leftValue.rename rename) (rightValue.rename rename) := by
  cases op with
  | @add d e r row =>
      rw [BinaryOp.dual, dualCast_rename]
      simp only [phrase_walk, dualCast_rename]
      rfl
  | @mul d e r row =>
      rw [BinaryOp.dual, dualCast_rename]
      simp only [phrase_walk, dualCast_rename, Body.mul_rename]
  | @div d e r row =>
      rw [BinaryOp.dual, dualCast_rename]
      simp only [phrase_walk, dualCast_rename, Body.div_rename]
  | lt d => cases d <;> rfl
  | _ => rfl

theorem Numeric.dualReduce_rename {source target : Ctx} {shape : Shape} {element : Ty}
    (numeric : Numeric element) (op : Reduction) (tensor : source ⊢ dualTy (.tensor shape element))
    (rename : Renaming source target) :
    (Numeric.dualReduce numeric op tensor).rename rename =
      Numeric.dualReduce numeric op (tensor.rename rename) := by
  cases numeric with
  | real domain row =>
      rw [Numeric.dualReduce, dualCast_rename]
      simp only [phrase_walk, dualCast_rename, Body.reduce_rename]

theorem Numeric.dualDotGeneral_rename {source target : Ctx} {lhsShape rhsShape outShape : Shape}
    {element : Ty} (spec : DotGeneralSpec) (numeric : Numeric element)
    (valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape))
    (lhs : source ⊢ dualTy (.tensor lhsShape element))
    (rhs : source ⊢ dualTy (.tensor rhsShape element))
    (rename : Renaming source target) :
    (Numeric.dualDotGeneral spec numeric valid lhs rhs).rename rename =
      Numeric.dualDotGeneral spec numeric valid (lhs.rename rename) (rhs.rename rename) := by
  cases numeric with
  | real domain row =>
      rw [Numeric.dualDotGeneral, dualCast_rename]
      simp only [phrase_walk, dualCast_rename, Body.dotGeneral_rename]

theorem Numeric.dualScatterAdd_rename {source target : Ctx} {targetShape updateShape : Shape}
    {element : Ty} (numeric : Numeric element)
    (baseTensor : source ⊢ dualTy (.tensor targetShape element))
    (indices : source ⊢ dualTy (.tensor updateShape (.index targetShape)))
    (updates : source ⊢ dualTy (.tensor updateShape element))
    (rename : Renaming source target) :
    (Numeric.dualScatterAdd numeric baseTensor indices updates).rename rename =
      Numeric.dualScatterAdd numeric (baseTensor.rename rename) (indices.rename rename)
        (updates.rename rename) := by
  cases numeric with
  | real domain row =>
      rw [Numeric.dualScatterAdd, dualCast_rename]
      simp only [phrase_walk, dualCast_rename, Body.scatterAdd_rename]

theorem NullaryOp.dual_rename {source target : Ctx} {result : Ty} (op : NullaryOp result)
    (rename : Renaming source target) : (NullaryOp.dual op).rename rename = NullaryOp.dual op := by
  cases op <;> rfl

theorem literalDualValue_rename {source target : Ctx} {ty : Ty} (form : LiteralForm .top ty)
    (value : form.Carrier) (rename : Renaming source target) :
    (form.dualValue value).rename rename = form.dualValue value := by
  cases form with
  | real domain => cases domain <;> rfl
  | _ => rfl

theorem zeroLawCode_rename {source target : Ctx} {result : Ty} (grade : Grade)
    (rename : Renaming source target) :
    (zeroLawCode (context := source) (result := result) grade).rename rename =
      zeroLawCode grade := by
  cases grade <;> rfl

def DualMotive.rename {source target : Ctx} {judgment : Judgment}
    (value : DualMotive source judgment) (rename : Renaming source target) :
    DualMotive target judgment :=
  match judgment with
  | .val _ => Phrase.rename value (dualRenaming rename)
  | .code _ _ => ⟨⟩
  | .args _ => ⟨⟩

theorem dualPhrase_rename {source target : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) (rename : Renaming source target) :
    dualPhrase (phrase.rename rename) = (dualPhrase phrase).rename rename := by
  induction phrase generalizing target with
  | var x =>
      change Phrase.var (dualVar (rename x)) = Phrase.var (dualRenaming rename (dualVar x))
      rw [dualRenaming_dualVar]
  | unit => rfl
  | atomEq _ _ ih0 ih1 =>
      change Phrase.atomEq _ _ = Phrase.atomEq _ _
      rw [ih0, ih1]; rfl
  | indexEq _ _ ih0 ih1 =>
      change Phrase.indexEq _ _ = Phrase.indexEq _ _
      rw [ih0, ih1]; rfl
  | indexArith _ _ _ ih0 ih1 =>
      change Phrase.indexArith _ _ _ = Phrase.indexArith _ _ _
      rw [ih0, ih1]; rfl
  | nullary op => exact (NullaryOp.dual_rename op _).symm
  | literal form value => exact (literalDualValue_rename form value _).symm
  | pair _ _ ih0 ih1 =>
      change Phrase.pair _ _ = Phrase.pair _ _
      rw [ih0, ih1]; rfl
  | projectFirst _ ih0 =>
      change Phrase.projectFirst _ = Phrase.projectFirst _
      rw [ih0]; rfl
  | projectSecond _ ih0 =>
      change Phrase.projectSecond _ = Phrase.projectSecond _
      rw [ih0]; rfl
  | inl _ ih0 =>
      change Phrase.inl _ = Phrase.inl _
      rw [ih0]; rfl
  | inr _ ih0 =>
      change Phrase.inr _ = Phrase.inr _
      rw [ih0]; rfl
  | valueSumCases _ _ _ ih0 ih1 ih2 =>
      change Phrase.valueSumCases _ _ _ = Phrase.valueSumCases _ _ _
      rw [ih0, ih1, ih2]
      simp only [DualMotive.rename, dualRenaming_lift]
  | lam _ ih0 =>
      change Phrase.lam _ = Phrase.lam _
      rw [ih0]
      simp only [DualMotive.rename, dualRenaming_lift]
  | app _ _ ih0 ih1 =>
      change Phrase.app _ _ = Phrase.app _ _
      rw [ih0, ih1]; rfl
  | ite _ _ _ ih0 ih1 ih2 =>
      change Phrase.ite _ _ _ = Phrase.ite _ _ _
      rw [ih0, ih1, ih2]; rfl
  | unary op _ ih0 =>
      change UnaryOp.dual op _ = _
      rw [ih0]
      exact (UnaryOp.dual_rename op _ _).symm
  | binary op _ _ ih0 ih1 =>
      change BinaryOp.dual op _ _ = _
      rw [ih0, ih1]
      exact (BinaryOp.dual_rename op _ _ _).symm
  | reduce op numeric _ ih0 =>
      change Numeric.dualReduce numeric op _ = _
      rw [ih0]
      exact (Numeric.dualReduce_rename numeric op _ _).symm
  | tabulate _ ih0 =>
      change Phrase.tabulate _ = Phrase.tabulate _
      rw [ih0]
      simp only [DualMotive.rename, dualRenaming_lift]
  | tensorIndex _ _ ih0 ih1 =>
      change Phrase.tensorIndex _ _ = Phrase.tensorIndex _ _
      rw [ih0, ih1]; rfl
  | dotGeneral spec numeric valid _ _ ih0 ih1 =>
      change Numeric.dualDotGeneral spec numeric valid _ _ = _
      rw [ih0, ih1]
      exact (Numeric.dualDotGeneral_rename spec numeric valid _ _ _).symm
  | scatterAdd numeric _ _ _ ih0 ih1 ih2 =>
      change Numeric.dualScatterAdd numeric _ _ _ = _
      rw [ih0, ih1, ih2]
      exact (Numeric.dualScatterAdd_rename numeric _ _ _ _).symm
  | roll _ ih0 =>
      change Phrase.roll _ = Phrase.roll _
      rw [ih0]
      exact congrArg Phrase.roll (dualCast_rename _ _ _).symm
  | unroll _ _ ih0 =>
      change Phrase.unroll _ _ = Phrase.unroll _ _
      rw [ih0]; rfl
  | fold _ _ _ ih0 ih1 =>
      change Phrase.fold _ _ _ = Phrase.fold _ _ _
      rw [ih0, ih1]
      exact congrArg (fun x => Phrase.fold x _ _) (dualCast_rename _ _ _).symm
  | thunk _ _ =>
      change Phrase.thunk _ = Phrase.thunk _
      rw [zeroLawCode_rename]
  | argsNil => rfl
  | argsCons _ _ _ _ => rfl
  | ret _ _ => rfl
  | prim _ _ _ => rfl
  | lift _ _ => rfl
  | bind _ _ _ _ => rfl
  | score _ _ => rfl
  | sumCases _ _ _ _ _ _ => rfl
  | superpose _ _ _ => rfl
  | mem _ _ _ => rfl
  | vmap _ _ _ _ => rfl
  | force _ _ => rfl
  | promote _ _ => rfl
  | fail => rfl
  | fix _ _ _ _ => rfl
  | foldM _ _ _ _ _ _ => rfl
  | normalizeTotal _ _ => rfl
  | memRec _ _ _ _ _ _ => rfl
  | rankFix _ _ _ _ _ _ _ => rfl

theorem dualValue_rename {source target : Ctx} {ty : Ty} (value : source ⊢ ty)
    (rename : Renaming source target) :
    dualValue (value.rename rename) = (dualValue value).rename (dualRenaming rename) :=
  dualPhrase_rename value rename

theorem dualValue_weaken {context : Ctx} {ty : Ty} (value : context ⊢ ty) (bound : Ty) :
    dualValue (value.weaken bound) = (dualValue value).weaken (dualTy bound) := by
  simp only [Phrase.weaken, dualValue_rename, dualRenaming_weaken]

private theorem unary_admitted {context : Ctx} {argument result : Ty}
    (body : (context, argument) ⊢ result) (value : context ⊢ argument)
    (argTotal : argument.total = true) (resTotal : result.total = true)
    (bodyAdm : body.admitted = true) :
    (unary body value).admitted = value.admitted := by
  change ((argument.total && (result.total && body.admitted)) && value.admitted) = value.admitted
  rw [argTotal, resTotal, bodyAdm]
  rfl

private theorem binary_admitted {context : Ctx} {left right result : Ty}
    (body : (context, left × right) ⊢ result) (l : context ⊢ left) (r : context ⊢ right)
    (lTotal : left.total = true) (rTotal : right.total = true) (resTotal : result.total = true)
    (bodyAdm : body.admitted = true) :
    (binary body l r).admitted = (l.admitted && r.admitted) := by
  change (((left.total && right.total) && (result.total && body.admitted)) &&
    (l.admitted && r.admitted)) = (l.admitted && r.admitted)
  rw [lTotal, rTotal, resTotal, bodyAdm]
  rfl

private theorem Body.mul_admitted {context : Ctx} {d e r : Domain} (row : d.mulRow e = some r) :
    (Body.mul (context := context) row).admitted = true := by
  unfold Body.mul
  simp only [Phrase.admitted, widenValue_admitted, Ty.total, Bool.and_true]

private theorem Body.div_admitted {context : Ctx} {d e r : Domain} (row : d.divRow e = some r) :
    (Body.div (context := context) row).admitted = true := by
  unfold Body.div
  simp only [Phrase.admitted, widenValue_admitted, Ty.total, Bool.and_true]

private theorem Body.reduce_admitted {context : Ctx} {shape : Shape} {domain : Domain}
    (row : domain.numericRow = true) (op : Reduction) :
    (Body.reduce (context := context) (shape := shape) row op).admitted = true := by
  cases op <;>
    simp only [Body.reduce, Phrase.weaken, Phrase.admitted_rename, Phrase.admitted,
      widenValue_admitted, Ty.total, Bool.and_true]

private theorem Numeric.dualReduce_admitted {context : Ctx} {shape : Shape} {element : Ty}
    (numeric : Numeric element) (op : Reduction)
    (tensor : context ⊢ dualTy (.tensor shape element)) :
    (Numeric.dualReduce numeric op tensor).admitted = tensor.admitted := by
  cases numeric with
  | real domain row =>
      rw [Numeric.dualReduce, dualCast_admitted]
      exact (unary_admitted _ _ rfl rfl (Body.reduce_admitted row op)).trans
        (dualCast_admitted _ tensor)

private theorem Body.dotGeneral_admitted {context : Ctx} {lhsShape rhsShape outShape : Shape}
    {domain : Domain} (spec : DotGeneralSpec) (row : domain.numericRow = true)
    (valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape)) :
    (Body.dotGeneral (context := context) spec row valid).admitted = true := by
  unfold Body.dotGeneral
  simp only [Phrase.weaken, Phrase.admitted_rename, Phrase.admitted,
    widenValue_admitted, Ty.total, Bool.and_true]

private theorem Body.scatterAdd_admitted {context : Ctx} {targetShape updateShape : Shape}
    {domain : Domain} (row : domain.numericRow = true) :
    (Body.scatterAdd (context := context) (targetShape := targetShape)
      (updateShape := updateShape) row).admitted = true :=
  rfl

private theorem Numeric.dualDotGeneral_admitted {context : Ctx} {lhsShape rhsShape outShape : Shape}
    {element : Ty} (spec : DotGeneralSpec) (numeric : Numeric element)
    (valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape))
    (lhs : context ⊢ dualTy (.tensor lhsShape element))
    (rhs : context ⊢ dualTy (.tensor rhsShape element)) :
    (Numeric.dualDotGeneral spec numeric valid lhs rhs).admitted =
      (lhs.admitted && rhs.admitted) := by
  cases numeric with
  | real domain row =>
      rw [Numeric.dualDotGeneral, dualCast_admitted]
      exact (binary_admitted _ _ _ rfl rfl rfl (Body.dotGeneral_admitted spec row valid)).trans
        (by rw [dualCast_admitted, dualCast_admitted])

private theorem Numeric.dualScatterAdd_admitted {context : Ctx} {targetShape updateShape : Shape}
    {element : Ty} (numeric : Numeric element)
    (baseTensor : context ⊢ dualTy (.tensor targetShape element))
    (indices : context ⊢ dualTy (.tensor updateShape (.index targetShape)))
    (updates : context ⊢ dualTy (.tensor updateShape element)) :
    (Numeric.dualScatterAdd numeric baseTensor indices updates).admitted =
      (baseTensor.admitted && (indices.admitted && updates.admitted)) := by
  cases numeric with
  | real domain row =>
      rw [Numeric.dualScatterAdd, dualCast_admitted]
      exact (unary_admitted _ _ rfl rfl (Body.scatterAdd_admitted row)).trans
        (by simp only [Phrase.admitted, dualCast_admitted])

theorem UnaryOp.dual_admitted {context : Ctx} {argument result : Ty} (op : UnaryOp argument result)
    (child : context ⊢ dualTy argument) : (UnaryOp.dual op child).admitted = child.admitted := by
  cases op with
  | @widen d e le =>
      cases d <;> cases e <;> cases le <;>
        simp only [id, UnaryOp.dual, Body.widen, Phrase.admitted, Ty.total, Bool.true_and,
          Bool.and_true]
  | @sqrt d r row =>
      rw [UnaryOp.dual, dualCast_admitted]
      exact (unary_admitted _ _ rfl rfl rfl).trans (dualCast_admitted _ child)
  | classify d => cases d <;> exact unary_admitted _ _ rfl rfl rfl
  | clamp => exact unary_admitted _ _ rfl rfl rfl
  | exp => exact unary_admitted _ _ rfl rfl rfl
  | log => exact unary_admitted _ _ rfl rfl rfl
  | log1p => exact unary_admitted _ _ rfl rfl rfl
  | natToReal =>
      change (child.admitted && true) = child.admitted
      exact Bool.and_true _
  | natFloor =>
      change (true && (true && child.admitted)) = child.admitted
      rfl
  | neg => exact unary_admitted _ _ rfl rfl rfl
  | lgamma =>
      change ((true && (true && child.admitted)) && true) = child.admitted
      exact Bool.and_true _
  | sin => exact unary_admitted _ _ rfl rfl rfl
  | cos => exact unary_admitted _ _ rfl rfl rfl
  | atan => exact unary_admitted _ _ rfl rfl rfl
  | normalCdf => rfl
  | logNormalCdf => exact unary_admitted _ _ rfl rfl rfl
  | tanh => exact unary_admitted _ _ rfl rfl rfl
  | logistic => rfl

theorem BinaryOp.dual_admitted {context : Ctx} {left right result : Ty}
    (op : BinaryOp left right result) (leftDual : context ⊢ dualTy left)
    (rightDual : context ⊢ dualTy right) :
    (BinaryOp.dual op leftDual rightDual).admitted = (leftDual.admitted && rightDual.admitted) := by
  cases op with
  | @add d e r row =>
      rw [BinaryOp.dual, dualCast_admitted]
      exact (binary_admitted _ _ _ rfl rfl rfl rfl).trans
        (by rw [dualCast_admitted, dualCast_admitted])
  | @mul d e r row =>
      rw [BinaryOp.dual, dualCast_admitted]
      exact (binary_admitted _ _ _ rfl rfl rfl (Body.mul_admitted row)).trans
        (by rw [dualCast_admitted, dualCast_admitted])
  | @div d e r row =>
      rw [BinaryOp.dual, dualCast_admitted]
      exact (binary_admitted _ _ _ rfl rfl rfl (Body.div_admitted row)).trans
        (by rw [dualCast_admitted, dualCast_admitted])
  | sub => exact binary_admitted _ _ _ rfl rfl rfl rfl
  | lt d => cases d <;> rfl
  | _ => rfl

def AdmittedMotive {context : Ctx} : {judgment : Judgment} → Phrase context judgment → Prop
  | .val _, phrase => Phrase.admitted (dualPhrase phrase : dualCtx context ⊢ _) = phrase.admitted
  | .code _ _, _ => True
  | .args _, _ => True

theorem dual_phrase_admitted :
    {context : Ctx} →
      {judgment : Judgment} →
      (phrase : Phrase context judgment) →
      AdmittedMotive phrase
  | _, _, .var (ty := ty) _ => dualTy_total ty
  | _, _, .unit => rfl
  | _, _, .atomEq left right =>
      congr (congrArg (· && ·) (dual_phrase_admitted left)) (dual_phrase_admitted right)
  | _, _, .indexEq left right =>
      congr (congrArg (· && ·) (dual_phrase_admitted left)) (dual_phrase_admitted right)
  | _, _, .indexArith _ left right =>
      congr (congrArg (· && ·) (dual_phrase_admitted left)) (dual_phrase_admitted right)
  | _, _, .nullary .pi => rfl
  | _, _, .nullary (.positions _) => rfl
  | _, _, .literal form value => LiteralForm.dualValue_admitted form value
  | _, _, .pair left right =>
      congr (congrArg (· && ·) (dual_phrase_admitted left)) (dual_phrase_admitted right)
  | _, _, .projectFirst (left := left) (right := right) child => by
      change ((dualTy left).total && ((dualTy right).total && (dualPhrase child).admitted)) =
        (left.total && (right.total && child.admitted))
      rw [dualTy_total, dualTy_total, dual_phrase_admitted child]
  | _, _, .projectSecond (left := left) (right := right) child => by
      change ((dualTy left).total && ((dualTy right).total && (dualPhrase child).admitted)) =
        (left.total && (right.total && child.admitted))
      rw [dualTy_total, dualTy_total, dual_phrase_admitted child]
  | _, _, .inl (left := left) (right := right) child => by
      change ((dualTy left).total && ((dualTy right).total && (dualPhrase child).admitted)) =
        (left.total && (right.total && child.admitted))
      rw [dualTy_total, dualTy_total, dual_phrase_admitted child]
  | _, _, .inr (left := left) (right := right) child => by
      change ((dualTy left).total && ((dualTy right).total && (dualPhrase child).admitted)) =
        (left.total && (right.total && child.admitted))
      rw [dualTy_total, dualTy_total, dual_phrase_admitted child]
  | _, _, .valueSumCases scrutinee left right =>
      congr (congrArg (· && ·) (dual_phrase_admitted scrutinee))
        (congr (congrArg (· && ·) (dual_phrase_admitted left)) (dual_phrase_admitted right))
  | _, _, .lam (argument := argument) (result := result) body => by
      change ((dualTy argument).total && ((dualTy result).total && (dualPhrase body).admitted)) =
        (argument.total && (result.total && body.admitted))
      rw [dualTy_total, dualTy_total, dual_phrase_admitted body]
  | _, _, .app function argument =>
      congr (congrArg (· && ·) (dual_phrase_admitted function)) (dual_phrase_admitted argument)
  | _, _, .ite condition left right =>
      congr (congrArg (· && ·) (dual_phrase_admitted condition))
        (congr (congrArg (· && ·) (dual_phrase_admitted left)) (dual_phrase_admitted right))
  | _, _, .unary op child =>
      (UnaryOp.dual_admitted op (dualValue child)).trans (dual_phrase_admitted child)
  | _, _, .binary op left right =>
      (BinaryOp.dual_admitted op (dualValue left) (dualValue right)).trans
        (congr (congrArg (· && ·) (dual_phrase_admitted left)) (dual_phrase_admitted right))
  | _, _, .reduce op numeric tensor =>
      (Numeric.dualReduce_admitted numeric op (dualValue tensor)).trans
        (dual_phrase_admitted tensor)
  | _, _, .tabulate body => dual_phrase_admitted body
  | _, _, .tensorIndex tensor index =>
      congr (congrArg (· && ·) (dual_phrase_admitted tensor)) (dual_phrase_admitted index)
  | _, _, .dotGeneral spec numeric valid lhs rhs =>
      (Numeric.dualDotGeneral_admitted spec numeric valid (dualValue lhs) (dualValue rhs)).trans
        (congr (congrArg (· && ·) (dual_phrase_admitted lhs)) (dual_phrase_admitted rhs))
  | _, _, .scatterAdd numeric baseTensor indices updates =>
      (Numeric.dualScatterAdd_admitted numeric (dualValue baseTensor) (dualValue indices)
        (dualValue updates)).trans
        (congr (congrArg (· && ·) (dual_phrase_admitted baseTensor))
          (congr (congrArg (· && ·) (dual_phrase_admitted indices))
            (dual_phrase_admitted updates)))
  | _, _, .roll (fields := fields) child =>
      congr (congrArg (· && ·) (dualFields_total fields))
        ((dualCast_admitted _ (dualValue child)).trans (dual_phrase_admitted child))
  | _, _, .unroll (layer := layer) child _ =>
      congr (congrArg (· && ·) (dualTy_total layer)) (dual_phrase_admitted child)
  | _, _, .fold (result := result) algebra tree _ =>
      congr (congrArg (· && ·) (dualTy_total result))
        (congr (congrArg (· && ·) ((dualCast_admitted _ (dualValue algebra)).trans
          (dual_phrase_admitted algebra))) (dual_phrase_admitted tree))
  | _, _, .thunk _ => rfl
  | _, _, .argsNil => True.intro
  | _, _, .argsCons _ _ => True.intro
  | _, _, .ret _ => True.intro
  | _, _, .prim _ _ => True.intro
  | _, _, .lift _ => True.intro
  | _, _, .bind _ _ => True.intro
  | _, _, .score _ => True.intro
  | _, _, .sumCases _ _ _ => True.intro
  | _, _, .superpose _ _ => True.intro
  | _, _, .mem _ _ => True.intro
  | _, _, .memRec _ _ _ _ => True.intro
  | _, _, .vmap _ _ => True.intro
  | _, _, .force _ => True.intro
  | _, _, .promote _ => True.intro
  | _, _, .fail => True.intro
  | _, _, .fix _ _ => True.intro
  | _, _, .rankFix _ _ _ _ => True.intro
  | _, _, .foldM _ _ _ => True.intro
  | _, _, .normalizeTotal _ => True.intro
termination_by structural _ _ phrase => phrase

@[trust_claim] theorem dualValue_admitted {context : Ctx} {ty : Ty} (value : context ⊢ ty) :
    (dualValue value).admitted = value.admitted :=
  dual_phrase_admitted value

theorem dualValue_pure {context : Ctx} {ty : Ty} {value : context ⊢ ty} (pure : Pure value) :
    Pure (dualValue value) :=
  (dualValue_admitted value).trans pure

end RePPL.Inference.ADEV.Dual.Core

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
