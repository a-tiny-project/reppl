import RePPL.Ag.Continuous.Differentiation
import RePPL.Ch.Semantics.Reduction
import Problib.Analysis.Real.Calculus
import Problib.Analysis.Real.Composition
import Problib.Analysis.Real.Sided
import Problib.Real.Grind
import Problib.Analysis.Exponential.Derivative
import Problib.Analysis.Sqrt
import Problib.Analysis.Logarithm.Derivative
import Problib.Analysis.Trigonometric
import Problib.Analysis.Arctangent.Function
import Problib.Analysis.Gaussian.Cdf.Logarithm
import Problib.Analysis.Gaussian.Curve
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! Dual numbers for the continuous ADEV fold.

Forward-mode differentiation carries every real with its tangent. `dualTy`
sends `.real` and `.nnreal` to the pair type of a primal and a tangent, and
leaves every carrier that no Church value makes depend on the parameter as it
is: the discrete types and the unit interval, whose only sources are literals,
variables, and `uniform` draws. Products, sums, arrows, tensors, and lists are
structural. The nonnegative carrier reads as a real in the dual world, so a
weight's jet needs no nonnegative-to-real value form, which Church lacks.

`dualValue` is the forward-mode transform of a pure value. It is syntax to
syntax and total. Each real operation binds its operand jets once with a
beta-redex `app (lam body) (pair left right)` and computes the result jet in
`body`, so the dual is linear in the source (`dualValue_size`), where the
duplicating transform would be exponential in the nesting depth. The redex
stays pure, and its evaluation is the body at the operand jets by `rfl`.

The logical relation `Related side` reads a curve of source values against one
dual value, at a `Side`: on steps both ways from zero, or to the right only. A
real curve is related to its value and derivative at step zero, a nonnegative
curve through its real embedding, and a curve in a discrete type or the unit
interval to its constant value when it is locally constant. A sum stays in one
branch near zero. An arrow maps related curves to related curves. Every "near
zero" and every derivative is read at the side.

`dualValue_related` is the value lemma: a related environment gives related
values, under `Admissible side`, which names the four sites where the
transform needs a fact at the base environment. A division needs a nonzero
denominator and a real comparison distinct operands, or else the operand or
the comparison `Steady`: constant along every related curve through the base
environment. A denominator that is constant there and zero leaves the
totalized quotient zero nearby, and its jet reads zero too. The clamp
`toNNReal` has a kink at a tie, where only its right derivative exists. Its
dual compares the tangent with zero there, which is that right derivative, so
the right-sided relation needs no fact at the clamp. The two-sided relation
needs the clamp's argument nonzero or `Steady`, as a `KinkFree` fact. A
reduction needs the fact of its operation: a product nonzero entries, and a
maximum or a minimum a unique entry attaining it. Everywhere else the rule is
exact.

A tensor reduction's dual binds its tensor of jets once. A sum adds the
tangents. A product scales the sum of the relative tangents by the product,
because Church has no index equality to write the leave-one-out products.
A maximum reads the tangent of its attaining entry: each entry below the
maximum reads the smallest tangent, so the maximum of the readings selects the
attaining entry without counting it.

The value lemma is one structural recursion whose branching cases are their own
lemmas, stated on `Phrase.eval` of the constructor. `Phrase.eval` unfolds only
through its equations there, because its branch on a stuck scrutinee blocks
definitional unfolding, and each case spends its own elaboration budget.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous.ADEV

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Analysis.Real
open RePPL.Ch RePPL.Ch.Semantics

/-! ### Dual types -/

/-- The dual of a type: every real carrier becomes a primal and tangent pair.
A positive primal stays positive, and its tangent is an unrestricted real,
because a line through a positive point may move toward zero. It is reducible, so a constructor that fixes a child's type, such as
`atomEq` at `.atom`, and the dual of that child meet at reducible
transparency, where `simp` and `omega` match. -/
@[reducible] def dualTy : Ty → Ty
  | .unit => .unit
  | .bool => .bool
  | .atom => .atom
  | .nat => .nat
  | .real => .product .real .real
  | .nnreal => .product .real .real
  | .positive => .product .positive .real
  | .unitInterval => .unitInterval
  | .index shape => .index shape
  | .product left right => .product (dualTy left) (dualTy right)
  | .sum left right => .sum (dualTy left) (dualTy right)
  | .arrow argument result => .arrow (dualTy argument) (dualTy result)
  | .tensor shape element => .tensor shape (dualTy element)
  | .list element => .list (dualTy element)
  | .thunk grade result => .thunk grade (dualTy result)

/-- The dual of a context, one dual type per binder. It is its own reducible
recursion rather than `List.map`, so a dual binder unfolds at reducible
transparency as `dualTy` does. -/
@[reducible] def dualCtx : Ctx → Ctx
  | [] => []
  | ty :: rest => dualTy ty :: dualCtx rest

/-- A variable of the source context names its dual in the dual context. -/
def dualVar : {context : Ctx} → {ty : Ty} → Var context ty → Var (dualCtx context) (dualTy ty)
  | _ :: _, _, .head => .head
  | _ :: _, _, .tail boundVar => .tail (dualVar boundVar)

/-- Dualizing keeps totality, so a dual variable, projection, or abstraction is
admitted exactly when its source is. -/
theorem dualTy_total : (ty : Ty) → (dualTy ty).total = ty.total
  | .unit => rfl
  | .bool => rfl
  | .atom => rfl
  | .nat => rfl
  | .real => rfl
  | .nnreal => rfl
  | .positive => rfl
  | .unitInterval => rfl
  | .index _ => rfl
  | .product left right => by
      simp only [Ty.total, dualTy_total left, dualTy_total right]
  | .sum left right => by
      simp only [Ty.total, dualTy_total left, dualTy_total right]
  | .arrow argument result => by
      simp only [Ty.total, dualTy_total argument, dualTy_total result]
  | .tensor _ element => by
      simp only [Ty.total, dualTy_total element]
  | .list element => by
      simp only [Ty.total, dualTy_total element]
  | .thunk _ _ => rfl

/-- A memo key has no real inside, and its dual is a key again. -/
def dualKey : {ty : Ty} → Key ty → Key (dualTy ty)
  | _, .unit => .unit
  | _, .bool => .bool
  | _, .nat => .nat
  | _, .index shape => .index shape
  | _, .product left right => .product (dualKey left) (dualKey right)
  | _, .sum left right => .sum (dualKey left) (dualKey right)
  | _, .tensor shape element => .tensor shape (dualKey element)

/-- The dual of a first-order carrier is first order. -/
theorem dual_firstOrder : {ty : Ty} → FirstOrder ty → FirstOrder (dualTy ty)
  | _, .unit => .unit
  | _, .bool => .bool
  | _, .atom => .atom
  | _, .nat => .nat
  | _, .real => .product .real .real
  | _, .nnreal => .product .real .real
  | _, .positive => .product .positive .real
  | _, .unitInterval => .unitInterval
  | _, .index shape => .index shape
  | _, .product left right => .product (dual_firstOrder left) (dual_firstOrder right)
  | _, .sum left right => .sum (dual_firstOrder left) (dual_firstOrder right)
  | _, .tensor shape element => .tensor shape (dual_firstOrder element)
  | _, .list element => .list (dual_firstOrder element)
  | _, .memo key result => .memo (dualKey key) (dual_firstOrder result)

/-- The dual of a first-order context is first order. -/
theorem dual_firstOrderContext : {context : Ctx} → FirstOrderContext context →
    FirstOrderContext (dualCtx context)
  | [], _ => True.intro
  | _ :: _, evidence => ⟨dual_firstOrder evidence.1, dual_firstOrderContext evidence.2⟩

/-! ### Jet arithmetic

Each real operation's dual is one abstraction applied to its operand jets. The
bodies below read the jets through the bound variable only, so they are the
same closed terms in every context. -/

/-- The primal and tangent of one real. -/
abbrev Jet : Ty := ty% ℝ × ℝ

/-- The positive primal and real tangent of one positive. -/
abbrev PJet : Ty := ty% ℝ>0 × ℝ

/-- Bind a pair of operand jets once and read them in `body`. -/
abbrev binary {context : Ctx} {left right result : Ty}
    (body : (context, left × right) ⊢ result)
    (leftValue : context ⊢ left) (rightValue : context ⊢ right) : context ⊢ result :=
  .app (.lam body) (.pair leftValue rightValue)

/-- Bind one operand jet once and read it in `body`. -/
abbrev unary {context : Ctx} {argument result : Ty}
    (body : (context, argument) ⊢ result) (value : context ⊢ argument) :
    context ⊢ result :=
  .app (.lam body) value

namespace Body

variable {context : Ctx}

/-- The left operand's primal. -/
abbrev leftPrimal : (context, Jet × Jet) ⊢ ℝ := .fst (.fst (.var .head))
/-- The left operand's tangent. -/
abbrev leftTangent : (context, Jet × Jet) ⊢ ℝ := .snd (.fst (.var .head))
/-- The right operand's primal. -/
abbrev rightPrimal : (context, Jet × Jet) ⊢ ℝ := .fst (.snd (.var .head))
/-- The right operand's tangent. -/
abbrev rightTangent : (context, Jet × Jet) ⊢ ℝ := .snd (.snd (.var .head))

variable {left right : Ty}

/-- The first operand's primal, at any primal types. -/
abbrev firstPrimal : (context, (left × ℝ) × right × ℝ) ⊢ left :=
  .fst (.fst (.var .head))
/-- The first operand's tangent, at any primal types. -/
abbrev firstTangent :
    (context, (left × ℝ) × right × ℝ) ⊢ ℝ :=
  .snd (.fst (.var .head))
/-- The second operand's primal, at any primal types. -/
abbrev secondPrimal :
    (context, (left × ℝ) × right × ℝ) ⊢ right :=
  .fst (.snd (.var .head))
/-- The second operand's tangent, at any primal types. -/
abbrev secondTangent :
    (context, (left × ℝ) × right × ℝ) ⊢ ℝ :=
  .snd (.snd (.var .head))

/-- Sums add their tangents. -/
def add : (context, Jet × Jet) ⊢ Jet :=
  .pair (.realAdd leftPrimal rightPrimal) (.realAdd leftTangent rightTangent)

/-- Differences subtract their tangents. -/
def sub : (context, Jet × Jet) ⊢ Jet :=
  .pair (.realSub leftPrimal rightPrimal) (.realSub leftTangent rightTangent)

/-- The product rule. -/
def mul : (context, Jet × Jet) ⊢ Jet :=
  .pair (.realMul leftPrimal rightPrimal)
    (.realAdd (.realMul leftTangent rightPrimal) (.realMul leftPrimal rightTangent))

/-- The quotient rule, in the form `hasDerivativeOn_div` states. -/
def div : (context, Jet × Jet) ⊢ Jet :=
  .pair (.realDiv leftPrimal rightPrimal)
    (.realDiv (.realSub (.realMul leftTangent rightPrimal) (.realMul leftPrimal rightTangent))
      (.realMul rightPrimal rightPrimal))

/-- Negation negates the tangent. -/
def neg : (context, Jet) ⊢ Jet :=
  .pair (.realNeg (.fst (.var .head))) (.realNeg (.snd (.var .head)))

/-- Positive sums add their tangents. -/
def positiveAdd : (context, PJet × PJet) ⊢ PJet :=
  .pair (.positiveAdd firstPrimal secondPrimal) (.realAdd firstTangent secondTangent)

/-- A positive plus a nonnegative adds the tangents. The nonnegative operand's
jet carries a real primal, which the clamp reads back as the operand. -/
def positiveAddNNReal : (context, PJet × Jet) ⊢ PJet :=
  .pair (.positiveAddNNReal firstPrimal (.toNNReal secondPrimal))
    (.realAdd firstTangent secondTangent)

/-- The product rule on positive primals. -/
def positiveMul : (context, PJet × PJet) ⊢ PJet :=
  .pair (.positiveMul firstPrimal secondPrimal)
    (.realAdd (.realMul firstTangent (.positiveToReal secondPrimal))
      (.realMul (.positiveToReal firstPrimal) secondTangent))

/-- The quotient rule divided through once by the denominator, so the tangent
reuses the quotient: `(l' - (l / r) r') / r`. The denominator is positive, so
the rule is exact. -/
def positiveDiv : (context, PJet × PJet) ⊢ PJet :=
  .pair (.positiveDiv firstPrimal secondPrimal)
    (.realDivPositive
      (.realSub firstTangent
        (.realMul (.positiveToReal (.positiveDiv firstPrimal secondPrimal)) secondTangent))
      secondPrimal)

/-- The quotient rule of a real by a positive, in the form of `positiveDiv`. -/
def realDivPositive : (context, Jet × PJet) ⊢ Jet :=
  .pair (.realDivPositive firstPrimal secondPrimal)
    (.realDivPositive
      (.realSub firstTangent (.realMul (.realDivPositive firstPrimal secondPrimal) secondTangent))
      secondPrimal)

/-- The positive square root: the tangent over twice the root. -/
def positiveSqrt : (context, PJet) ⊢ PJet :=
  .pair (.positiveSqrt (.fst (.var .head)))
    (.realDivPositive (.snd (.var .head))
      (.positiveAdd (.positiveSqrt (.fst (.var .head))) (.positiveSqrt (.fst (.var .head)))))

/-- The exponential read as a positive: the tangent times the value. -/
def expPositive : (context, Jet) ⊢ PJet :=
  .pair (.expPositive (.fst (.var .head)))
    (.realMul (.positiveToReal (.expPositive (.fst (.var .head)))) (.snd (.var .head)))

/-- A positive primal read as a real, with its tangent unchanged. Both positive
inclusions keep the value, so both have this jet. -/
def includePositive : (context, ℝ>0 × ℝ) ⊢ Jet :=
  .pair (.positiveToReal (.fst (.var .head))) (.snd (.var .head))

/-- The clamp at zero, read as a real: the jet itself above zero and the zero
jet below. At a tie the clamp has a kink, where only its right derivative
exists: the tangent where the tangent is positive, and zero elsewhere. The
dual compares the tangent with zero there. -/
def clamp : (context, Jet) ⊢ Jet :=
  .ite (.realLt (.real 0) (.fst (.var .head))) (.var .head)
    (.ite (.realLt (.fst (.var .head)) (.real 0)) (.pair (.real 0) (.real 0))
      (.ite (.realLt (.real 0) (.snd (.var .head))) (.var .head) (.pair (.real 0) (.real 0))))

/-- `log (1 + x)`: the logarithm's chain rule where `1 + x` is positive, and
the zero tangent elsewhere, where the row is zero near a negative `1 + x` and
needs `1 + x` steady at a tie. -/
def log1p : (context, Jet) ⊢ Jet :=
  .pair (.log1p (.fst (.var .head)))
    (.ite (.realLt (.real 0) (.realAdd (.real 1) (.fst (.var .head))))
      (.realDiv (.snd (.var .head)) (.realAdd (.real 1) (.fst (.var .head))))
      (.real 0))

/-- The sine: the tangent times the cosine. -/
def sin : (context, Jet) ⊢ Jet :=
  .pair (.sin (.fst (.var .head))) (.realMul (.cos (.fst (.var .head))) (.snd (.var .head)))

/-- The cosine: the tangent times the negated sine. -/
def cos : (context, Jet) ⊢ Jet :=
  .pair (.cos (.fst (.var .head)))
    (.realMul (.realNeg (.sin (.fst (.var .head)))) (.snd (.var .head)))

/-- The arctangent: the tangent over `1 + x²`, which is at least one. -/
def atan : (context, Jet) ⊢ Jet :=
  .pair (.atan (.fst (.var .head)))
    (.realDiv (.snd (.var .head))
      (.realAdd (.real 1) (.realMul (.fst (.var .head)) (.fst (.var .head)))))

/-- `log Φ`: the tangent times `φ(x) / Φ(x)`, written `exp (log φ(x) - log Φ(x))`
so that it stays finite where Φ underflows. -/
def logNormalCdf : (context, Jet) ⊢ Jet :=
  .pair (.logNormalCdf (.fst (.var .head)))
    (.realMul
      (.positiveToReal (.expPositive
        (.realSub
          (.realSub (.realNeg (.realDiv (.realMul (.fst (.var .head)) (.fst (.var .head))) (.real 2)))
            (.realDiv (.logPositive (.positiveMul (.positive ⟨2, by decide⟩) .positivePi)) (.real 2)))
          (.logNormalCdf (.fst (.var .head))))))
      (.snd (.var .head)))

/-- The guard's jet. A positive primal keeps its jet, read as a positive value
and its tangent, and any other primal reads the unit branch. -/
abbrev toPositive : (context, Jet) ⊢ Unit ⊕ PJet :=
  .valueSumCases (.toPositive (.projectFirst (.var .head))) (.inl .unit)
    (.inr (.pair (.var .head) (.projectSecond (.var (.tail .head)))))

variable {shape : Shape}

/-- The primals of a tensor of jets named by a variable. -/
abbrev primals (tensor : Var context (ty% Jet^shape)) : context ⊢ ℝ^shape :=
  .tabulate (.fst (.tensorIndex (.var (.tail tensor)) (.var .head)))

/-- The tangents of a tensor of jets named by a variable. -/
abbrev tangents (tensor : Var context (ty% Jet^shape)) : context ⊢ ℝ^shape :=
  .tabulate (.snd (.tensorIndex (.var (.tail tensor)) (.var .head)))

/-- The entry at a tabulated index of the bound tensor. -/
abbrev entry : (context, Jet^shape, Fin shape) ⊢ Jet :=
  .tensorIndex (.var (.tail .head)) (.var .head)

/-- The jet of a reduction over the bound tensor of jets. A sum adds the
tangents. A product scales the sum of the relative tangents by the product,
which is the product rule wherever no entry vanishes. At a zero entry the rule
needs the leave-one-out products, and Church has no index equality to write them.
A maximum carries the tangent of the entry that attains it: every entry below
the maximum reads the smallest tangent instead, so the maximum of the readings
is the attaining entry's tangent when that entry is unique. A minimum is the
mirror image. -/
def reduce : Reduction → ((context, Jet^shape) ⊢ Jet)
  | .sum => .pair (.reduce .sum .real (primals .head)) (.reduce .sum .real (tangents .head))
  | .prod =>
      .pair (.reduce .prod .real (primals .head))
        (.realMul (.reduce .prod .real (primals .head))
          (.reduce .sum .real (.tabulate (.realDiv (.snd entry) (.fst entry)))))
  | .max =>
      .pair (.reduce .max .real (primals .head))
        (.reduce .max .real (.tabulate
          (.ite (.realLt (.fst entry) (.reduce .max .real (primals (.tail .head))))
            (.reduce .min .real (tangents (.tail .head))) (.snd entry))))
  | .min =>
      .pair (.reduce .min .real (primals .head))
        (.reduce .min .real (.tabulate
          (.ite (.realLt (.reduce .min .real (primals (.tail .head))) (.fst entry))
            (.reduce .max .real (tangents (.tail .head))) (.snd entry))))

end Body

/-! ### The operation tables -/

/-- The dual of a unary scalar operation, applied to its operand's dual. An
interval reading has the zero tangent, a nonnegative real reads as the
operand's own jet, and a positive real reads its primal as a real and keeps its
tangent. -/
abbrev UnaryOp.dual {context : Ctx} : {argument result : Ty} → UnaryOp argument result →
    (context ⊢ dualTy argument) → (context ⊢ dualTy result)
  | _, _, .natToReal => fun child => .pair (.natToReal child) (.real 0)
  | _, _, .natFloor => fun child => .natFloor (.projectFirst child)
  | _, _, .intervalToReal => fun child => .pair (.intervalToReal child) (.real 0)
  | _, _, .toNNReal => unary Body.clamp
  | _, _, .nnrealToReal => fun child => child
  | _, _, .positiveToReal => unary Body.includePositive
  | _, _, .positiveToNNReal => unary Body.includePositive
  | _, _, .intervalToNNReal => fun child => .pair (.intervalToReal child) (.real 0)
  | _, _, .realNeg => unary Body.neg
  | _, _, .positiveSqrt => unary Body.positiveSqrt
  | _, _, .expPositive => unary Body.expPositive
  | _, _, .logPositive => unary (.pair (.logPositive (.fst (.var .head)))
      (.realDivPositive (.snd (.var .head)) (.fst (.var .head))))
  | _, _, .lgamma => fun child => .pair (.lgamma (.projectFirst child)) (.real 0)
  | _, _, .log1p => unary Body.log1p
  | _, _, .sin => unary Body.sin
  | _, _, .cos => unary Body.cos
  | _, _, .atan => unary Body.atan
  | _, _, .normalCdf => fun child => .normalCdf (.projectFirst child)
  | _, _, .logNormalCdf => unary Body.logNormalCdf
  | _, _, .toPositive => unary Body.toPositive

/-- The dual of a binary scalar operation, applied to its operands' duals. A
comparison compares the primals. -/
abbrev BinaryOp.dual {context : Ctx} : {left right result : Ty} → BinaryOp left right result →
    (context ⊢ dualTy left) → (context ⊢ dualTy right) → (context ⊢ dualTy result)
  | _, _, _, .intervalLt => .intervalLt
  | _, _, _, .realAdd => binary Body.add
  | _, _, _, .realMul => binary Body.mul
  | _, _, _, .realSub => binary Body.sub
  | _, _, _, .realDiv => binary Body.div
  | _, _, _, .realLt => fun left right => .realLt (.projectFirst left) (.projectFirst right)
  | _, _, _, .nnrealAdd => binary Body.add
  | _, _, _, .nnrealMul => binary Body.mul
  | _, _, _, .positiveAdd => binary Body.positiveAdd
  | _, _, _, .positiveAddNNReal => binary Body.positiveAddNNReal
  | _, _, _, .positiveMul => binary Body.positiveMul
  | _, _, _, .positiveDiv => binary Body.positiveDiv
  | _, _, _, .realDivPositive => binary Body.realDivPositive
  | _, _, _, .natEq => .natEq
  | _, _, _, .natAdd => .natAdd
  | _, _, _, .natSub => .natSub
  | _, _, _, .natLt => .natLt

end RePPL.Ag.Continuous.ADEV

namespace RePPL.Ch

open RePPL.Ag.Continuous.ADEV (dualTy)

/-- The dual of a literal type: each real entry becomes its jet, as `dualTy`
says. -/
def LiteralType.dual : {ty : Ty} → LiteralType ty → LiteralType (dualTy ty)
  | _, .bool => .bool
  | _, .nat => .nat
  | _, .real => .product .real .real
  | _, .nnreal => .product .real .real
  | _, .positive => .product .positive .real
  | _, .unitInterval => .unitInterval
  | _, .index shape => .index shape
  | _, .product left right => .product (LiteralType.dual left) (LiteralType.dual right)
  | _, .tensor shape element => .tensor shape (LiteralType.dual element)

/-- A literal entry's jet: the entry with the zero tangent. -/
def LiteralType.jet : {ty : Ty} → (kind : LiteralType ty) → kind.Carrier →
    kind.dual.Carrier
  | _, .bool, value => value
  | _, .nat, value => value
  | _, .real, value => (value, 0)
  | _, .nnreal, value => (value.val, 0)
  | _, .positive, value => (value, 0)
  | _, .unitInterval, value => value
  | _, .index _, value => value
  | _, .product left right, value => (LiteralType.jet left value.1, LiteralType.jet right value.2)
  | _, .tensor _ element, value => Shape.Curried.map (LiteralType.jet element) value

/-- The dual of a literal's form. -/
def LiteralForm.dual : {ty : Ty} → LiteralForm ty → LiteralForm (dualTy ty)
  | _, .index shape => .index shape
  | _, .tensor shape element => .tensor shape element.dual

/-- A literal's jet, entry by entry. -/
def LiteralForm.jet : {ty : Ty} → (form : LiteralForm ty) →
    form.kind.Carrier → form.dual.kind.Carrier
  | _, .index _, value => value
  | _, .tensor _ element, value => Shape.Curried.map element.jet value

end RePPL.Ch

namespace RePPL.Ag.Continuous.ADEV

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Analysis.Real
open RePPL.Ch RePPL.Ch.Semantics

variable {side : Side}

/-! ### The value transform -/

/-- What the transform returns at each judgment. Only values have duals here.
The code transform is the fold's, and argument tuples carry no reals. -/
def DualMotive (context : Ctx) : Judgment → Type
  | .val ty => dualCtx context ⊢ dualTy ty
  | .code _ _ => PUnit
  | .args _ => PUnit

/-- The forward-mode transform, one structural recursion over `Phrase`. A thunk
is never pure, so its dual is the canonical divergent thunk of the dual type,
a placeholder no evaluation reaches. -/
@[trust_claim] def dualPhrase : {context : Ctx} → {judgment : Judgment} →
    Phrase context judgment → DualMotive context judgment
  | _, _, .var boundVar => .var (dualVar boundVar)
  | _, _, .unit => .unit
  | _, _, .bool value => .bool value
  | _, _, .atom value => .atom value
  | _, _, .atomEq left right => .atomEq (dualPhrase left) (dualPhrase right)
  | _, _, .indexEq left right => .indexEq (dualPhrase left) (dualPhrase right)
  | _, _, .indexArith op left right => .indexArith op (dualPhrase left) (dualPhrase right)
  | _, _, .nat value => .nat value
  | _, _, .real value => .pair (.real value) (.real 0)
  | _, _, .nnrat value => .pair (.real value.val) (.real 0)
  | _, _, .positive value => .pair (.positive value) (.real 0)
  | _, _, .nullary .positivePi => .pair .positivePi (.real 0)
  | _, _, .interval value => .interval value
  | _, _, .literal form value => .literal form.dual (form.jet value)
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
  | _, _, .reduce op .real tensor => unary (Body.reduce op) (dualPhrase tensor)
  | _, _, .reduce op .nnreal tensor => unary (Body.reduce op) (dualPhrase tensor)
  | _, _, .tabulate body => .tabulate (dualPhrase body)
  | _, _, .tensorIndex tensor index => .tensorIndex (dualPhrase tensor) (dualPhrase index)
  | _, _, .listNil => .listNil
  | _, _, .listCons head tail => .listCons (dualPhrase head) (dualPhrase tail)
  | _, _, .listView child => .listView (dualPhrase child)
  | _, _, .listFold step initial values =>
      .listFold (dualPhrase step) (dualPhrase initial) (dualPhrase values)
  | _, _, .thunk _ => .thunk (.recur (.force (.var .head)))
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

/-- The dual of a value. -/
abbrev dualValue {context : Ctx} {ty : Ty} (value : context ⊢ ty) :
    dualCtx context ⊢ dualTy ty :=
  dualPhrase value

/-! ### Purity and size -/

/-- A unary row's dual is admitted exactly when its operand's dual is. The jet
bodies are closed and pure. -/
theorem UnaryOp.dual_admitted {context : Ctx} {argument result : Ty}
    (op : UnaryOp argument result) (child : context ⊢ dualTy argument) :
    (UnaryOp.dual op child).admitted = child.admitted := by
  cases op <;>
    simp only [UnaryOp.dual, Body.clamp, Body.includePositive, Body.neg,
      Body.positiveSqrt, Body.expPositive, Body.log1p, Body.sin, Body.cos, Body.atan,
      Body.logNormalCdf, Body.toPositive, Phrase.admitted,
      Ty.total, Bool.true_and, Bool.and_true]

/-- A binary row's dual is admitted exactly when both operands' duals are. -/
theorem BinaryOp.dual_admitted {context : Ctx} {left right result : Ty}
    (op : BinaryOp left right result) (leftDual : context ⊢ dualTy left)
    (rightDual : context ⊢ dualTy right) :
    (BinaryOp.dual op leftDual rightDual).admitted = (leftDual.admitted && rightDual.admitted) := by
  cases op <;>
    simp only [Body.add, Body.mul, Body.sub, Body.div, Body.positiveAdd,
      Body.positiveAddNNReal, Body.positiveMul,
      Body.positiveDiv, Body.realDivPositive, Phrase.admitted, Ty.total,
      Bool.true_and, Bool.and_true]

/-- A unary row's dual adds at most 34 nodes to its operand's dual. -/
theorem UnaryOp.dual_size {context : Ctx} {argument result : Ty}
    (op : UnaryOp argument result) (child : context ⊢ dualTy argument) :
    (UnaryOp.dual op child).size ≤ child.size + 34 := by
  cases op <;>
    simp only [UnaryOp.dual, Body.clamp, Body.includePositive, Body.neg, Body.positiveSqrt,
      Body.expPositive, Body.log1p, Body.sin, Body.cos, Body.atan, Body.logNormalCdf,
      Body.toPositive, Phrase.size] <;> omega

/-- A binary row's dual adds at most 34 nodes to its operands' duals. The
quotient rule's body is the largest. -/
theorem BinaryOp.dual_size {context : Ctx} {left right result : Ty}
    (op : BinaryOp left right result) (leftDual : context ⊢ dualTy left)
    (rightDual : context ⊢ dualTy right) :
    (BinaryOp.dual op leftDual rightDual).size ≤ leftDual.size + rightDual.size + 34 := by
  cases op <;>
    simp only [Body.add, Body.mul, Body.sub, Body.div, Body.positiveAdd,
      Body.positiveAddNNReal, Body.positiveMul,
      Body.positiveDiv, Body.realDivPositive, Phrase.size] <;> omega

/-- What `dual_phrase_admitted` proves at each judgment. -/
def AdmittedMotive {context : Ctx} : {judgment : Judgment} → Phrase context judgment → Prop
  | .val _, phrase => Phrase.admitted (dualPhrase phrase : dualCtx context ⊢ _) =
      phrase.admitted
  | .code _ _, _ => True
  | .args _, _ => True

/-- The dual is admitted exactly when its source is. The jet bodies are closed
and pure, and dualizing keeps the totality of every type the source's
admission reads. -/
theorem dual_phrase_admitted : {context : Ctx} → {judgment : Judgment} →
    (phrase : Phrase context judgment) → AdmittedMotive phrase
  | _, _, .var (ty := ty) _ => dualTy_total ty
  | _, _, .unit => rfl
  | _, _, .bool _ => rfl
  | _, _, .atom _ => rfl
  | _, _, .atomEq left right => by
      have l : Phrase.admitted (dualPhrase left) = left.admitted := dual_phrase_admitted left
      have r : Phrase.admitted (dualPhrase right) = right.admitted := dual_phrase_admitted right
      simp only [AdmittedMotive, dualPhrase, Phrase.admitted, l, r]
  | _, _, .indexEq left right => by
      have l : Phrase.admitted (dualPhrase left) = left.admitted := dual_phrase_admitted left
      have r : Phrase.admitted (dualPhrase right) = right.admitted := dual_phrase_admitted right
      simp only [AdmittedMotive, dualPhrase, Phrase.admitted, l, r]
  | _, _, .indexArith op left right => by
      have l : Phrase.admitted (dualPhrase left) = left.admitted := dual_phrase_admitted left
      have r : Phrase.admitted (dualPhrase right) = right.admitted := dual_phrase_admitted right
      simp only [AdmittedMotive, dualPhrase, Phrase.admitted, l, r]
  | _, _, .nat _ => rfl
  | _, _, .real _ => rfl
  | _, _, .nnrat _ => rfl
  | _, _, .positive _ => rfl
  | _, _, .nullary .positivePi => rfl
  | _, _, .interval _ => rfl
  | _, _, .literal _ _ => rfl
  | _, _, .pair left right => by
      have l : Phrase.admitted (dualPhrase left) = left.admitted := dual_phrase_admitted left
      have r : Phrase.admitted (dualPhrase right) = right.admitted := dual_phrase_admitted right
      simp only [AdmittedMotive, dualPhrase, Phrase.admitted, l, r]
  | _, _, .projectFirst (left := left) (right := right) child => by
      have c : Phrase.admitted (dualPhrase child) = child.admitted := dual_phrase_admitted child
      simp only [AdmittedMotive, dualPhrase, Phrase.admitted, c, dualTy_total]
  | _, _, .projectSecond (left := left) (right := right) child => by
      have c : Phrase.admitted (dualPhrase child) = child.admitted := dual_phrase_admitted child
      simp only [AdmittedMotive, dualPhrase, Phrase.admitted, c, dualTy_total]
  | _, _, .inl (left := left) (right := right) child => by
      have c : Phrase.admitted (dualPhrase child) = child.admitted := dual_phrase_admitted child
      simp only [AdmittedMotive, dualPhrase, Phrase.admitted, c, dualTy_total]
  | _, _, .inr (left := left) (right := right) child => by
      have c : Phrase.admitted (dualPhrase child) = child.admitted := dual_phrase_admitted child
      simp only [AdmittedMotive, dualPhrase, Phrase.admitted, c, dualTy_total]
  | _, _, .valueSumCases scrutinee left right => by
      have s : Phrase.admitted (dualPhrase scrutinee) = scrutinee.admitted :=
        dual_phrase_admitted scrutinee
      have l : Phrase.admitted (dualPhrase left) = left.admitted := dual_phrase_admitted left
      have r : Phrase.admitted (dualPhrase right) = right.admitted := dual_phrase_admitted right
      simp only [AdmittedMotive, dualPhrase, Phrase.admitted, s, l, r]
  | _, _, .lam (argument := argument) (result := result) body => by
      have b : Phrase.admitted (dualPhrase body) = body.admitted := dual_phrase_admitted body
      simp only [AdmittedMotive, dualPhrase, Phrase.admitted, b, dualTy_total]
  | _, _, .app function argument => by
      have f : Phrase.admitted (dualPhrase function) = function.admitted :=
        dual_phrase_admitted function
      have a : Phrase.admitted (dualPhrase argument) = argument.admitted :=
        dual_phrase_admitted argument
      simp only [AdmittedMotive, dualPhrase, Phrase.admitted, f, a]
  | _, _, .ite condition left right => by
      have c : Phrase.admitted (dualPhrase condition) = condition.admitted :=
        dual_phrase_admitted condition
      have l : Phrase.admitted (dualPhrase left) = left.admitted := dual_phrase_admitted left
      have r : Phrase.admitted (dualPhrase right) = right.admitted := dual_phrase_admitted right
      simp only [AdmittedMotive, dualPhrase, Phrase.admitted, c, l, r]
  | _, _, .unary op child =>
      (UnaryOp.dual_admitted op (dualValue child)).trans (dual_phrase_admitted child)
  | _, _, .binary op left right =>
      (BinaryOp.dual_admitted op (dualValue left) (dualValue right)).trans
        (congr (congrArg (· && ·) (dual_phrase_admitted left)) (dual_phrase_admitted right))
  | _, _, .reduce op .real tensor => by
      have t : Phrase.admitted (dualPhrase tensor) = tensor.admitted :=
        dual_phrase_admitted tensor
      cases op <;>
        simp only [AdmittedMotive, dualPhrase, unary, Body.reduce, Phrase.admitted, Ty.total,
          Bool.true_and, Bool.and_true, t]
  | _, _, .reduce op .nnreal tensor => by
      have t : Phrase.admitted (dualPhrase tensor) = tensor.admitted :=
        dual_phrase_admitted tensor
      cases op <;>
        simp only [AdmittedMotive, dualPhrase, unary, Body.reduce, Phrase.admitted, Ty.total,
          Bool.true_and, Bool.and_true, t]
  | _, _, .tabulate body => by
      have b : Phrase.admitted (dualPhrase body) = body.admitted := dual_phrase_admitted body
      simp only [AdmittedMotive, dualPhrase, Phrase.admitted, b]
  | _, _, .tensorIndex tensor index => by
      have t : Phrase.admitted (dualPhrase tensor) = tensor.admitted := dual_phrase_admitted tensor
      have i : Phrase.admitted (dualPhrase index) = index.admitted := dual_phrase_admitted index
      simp only [AdmittedMotive, dualPhrase, Phrase.admitted, t, i]
  | _, _, .listNil (element := element) => by
      simp only [AdmittedMotive, dualPhrase, Phrase.admitted, dualTy_total]
  | _, _, .listCons head tail => by
      have h : Phrase.admitted (dualPhrase head) = head.admitted := dual_phrase_admitted head
      have t : Phrase.admitted (dualPhrase tail) = tail.admitted := dual_phrase_admitted tail
      simp only [AdmittedMotive, dualPhrase, Phrase.admitted, h, t]
  | _, _, .listView child => by
      have c : Phrase.admitted (dualPhrase child) = child.admitted := dual_phrase_admitted child
      simp only [AdmittedMotive, dualPhrase, Phrase.admitted, c]
  | _, _, .listFold step initial values => by
      have s : Phrase.admitted (dualPhrase step) = step.admitted := dual_phrase_admitted step
      have i : Phrase.admitted (dualPhrase initial) = initial.admitted :=
        dual_phrase_admitted initial
      have v : Phrase.admitted (dualPhrase values) = values.admitted :=
        dual_phrase_admitted values
      simp only [AdmittedMotive, dualPhrase, Phrase.admitted, s, i, v]
  | _, _, .thunk _ => rfl
  | _, _, .argsNil => True.intro
  | _, _, .argsCons _ _ => True.intro
  | _, _, .ret _ => True.intro
  | _, _, .realFn _ _ => True.intro
  | _, _, .prim _ _ => True.intro
  | _, _, .lift _ => True.intro
  | _, _, .bind _ _ => True.intro
  | _, _, .score _ => True.intro
  | _, _, .normalize _ => True.intro
  | _, _, .sumCases _ _ _ => True.intro
  | _, _, .superpose _ _ => True.intro
  | _, _, .mem _ _ => True.intro
  | _, _, .vmap _ _ => True.intro
  | _, _, .force _ => True.intro
  | _, _, .recur _ => True.intro
termination_by structural _ _ phrase => phrase

/-- The dual of a value is admitted exactly when the value is. -/
@[trust_claim] theorem dualValue_admitted {context : Ctx} {ty : Ty} (value : context ⊢ ty) :
    (dualValue value).admitted = value.admitted :=
  dual_phrase_admitted value

/-- The dual of a pure value is pure. -/
theorem dualValue_pure {context : Ctx} {ty : Ty} {value : context ⊢ ty}
    (pure : Pure value) : Pure (dualValue value) :=
  (dualValue_admitted value).trans pure

/-- What `dualPhrase_size` proves at each judgment. -/
def SizeMotive {context : Ctx} : {judgment : Judgment} → Phrase context judgment → Prop
  | .val _, phrase => Phrase.size (dualPhrase phrase : dualCtx context ⊢ _) ≤
      34 * phrase.size
  | .code _ _, _ => True
  | .args _, _ => True

/-- The dual is at most 34 times the size of its source. The quotient rule's
body is the largest node. -/
theorem dualPhrase_size : {context : Ctx} → {judgment : Judgment} →
    (phrase : Phrase context judgment) → SizeMotive phrase
  | _, _, .var _ => by simp only [SizeMotive, dualPhrase, Phrase.size]; omega
  | _, _, .unit => by simp only [SizeMotive, dualPhrase, Phrase.size]; omega
  | _, _, .bool _ => by simp only [SizeMotive, dualPhrase, Phrase.size]; omega
  | _, _, .atom _ => by simp only [SizeMotive, dualPhrase, Phrase.size]; omega
  | _, _, .atomEq left right => by
      have l : Phrase.size (dualPhrase left) ≤ 34 * left.size := dualPhrase_size left
      have r : Phrase.size (dualPhrase right) ≤ 34 * right.size := dualPhrase_size right
      simp only [SizeMotive, dualPhrase, Phrase.size] at l r ⊢; omega
  | _, _, .indexEq left right => by
      have l : Phrase.size (dualPhrase left) ≤ 34 * left.size := dualPhrase_size left
      have r : Phrase.size (dualPhrase right) ≤ 34 * right.size := dualPhrase_size right
      simp only [SizeMotive, dualPhrase, Phrase.size] at l r ⊢; omega
  | _, _, .indexArith op left right => by
      have l : Phrase.size (dualPhrase left) ≤ 34 * left.size := dualPhrase_size left
      have r : Phrase.size (dualPhrase right) ≤ 34 * right.size := dualPhrase_size right
      simp only [SizeMotive, dualPhrase, Phrase.size] at l r ⊢; omega
  | _, _, .nat _ => by simp only [SizeMotive, dualPhrase, Phrase.size]; omega
  | _, _, .real _ => by simp only [SizeMotive, dualPhrase, Phrase.size]; omega
  | _, _, .nnrat _ => by simp only [SizeMotive, dualPhrase, Phrase.size]; omega
  | _, _, .positive _ => by simp only [SizeMotive, dualPhrase, Phrase.size]; omega
  | _, _, .nullary .positivePi => by simp only [SizeMotive, dualPhrase, Phrase.size]; omega
  | _, _, .interval _ => by simp only [SizeMotive, dualPhrase, Phrase.size]; omega
  | _, _, .literal _ _ => by simp only [SizeMotive, dualPhrase, Phrase.size]; omega
  | _, _, .pair left right => by
      have l : Phrase.size (dualPhrase left) ≤ 34 * left.size := dualPhrase_size left
      have r : Phrase.size (dualPhrase right) ≤ 34 * right.size := dualPhrase_size right
      simp only [SizeMotive, dualPhrase, Phrase.size] at l r ⊢; omega
  | _, _, .projectFirst child => by
      have c : Phrase.size (dualPhrase child) ≤ 34 * child.size := dualPhrase_size child
      simp only [SizeMotive, dualPhrase, Phrase.size] at c ⊢; omega
  | _, _, .projectSecond child => by
      have c : Phrase.size (dualPhrase child) ≤ 34 * child.size := dualPhrase_size child
      simp only [SizeMotive, dualPhrase, Phrase.size] at c ⊢; omega
  | _, _, .inl child => by
      have c : Phrase.size (dualPhrase child) ≤ 34 * child.size := dualPhrase_size child
      simp only [SizeMotive, dualPhrase, Phrase.size] at c ⊢; omega
  | _, _, .inr child => by
      have c : Phrase.size (dualPhrase child) ≤ 34 * child.size := dualPhrase_size child
      simp only [SizeMotive, dualPhrase, Phrase.size] at c ⊢; omega
  | _, _, .valueSumCases scrutinee left right => by
      have s : Phrase.size (dualPhrase scrutinee) ≤ 34 * scrutinee.size :=
        dualPhrase_size scrutinee
      have l : Phrase.size (dualPhrase left) ≤ 34 * left.size := dualPhrase_size left
      have r : Phrase.size (dualPhrase right) ≤ 34 * right.size := dualPhrase_size right
      simp only [SizeMotive, dualPhrase, Phrase.size] at s l r ⊢; omega
  | _, _, .lam body => by
      have b : Phrase.size (dualPhrase body) ≤ 34 * body.size := dualPhrase_size body
      simp only [SizeMotive, dualPhrase, Phrase.size] at b ⊢; omega
  | _, _, .app function argument => by
      have f : Phrase.size (dualPhrase function) ≤ 34 * function.size :=
        dualPhrase_size function
      have a : Phrase.size (dualPhrase argument) ≤ 34 * argument.size :=
        dualPhrase_size argument
      simp only [SizeMotive, dualPhrase, Phrase.size] at f a ⊢; omega
  | _, _, .ite condition left right => by
      have c : Phrase.size (dualPhrase condition) ≤ 34 * condition.size :=
        dualPhrase_size condition
      have l : Phrase.size (dualPhrase left) ≤ 34 * left.size := dualPhrase_size left
      have r : Phrase.size (dualPhrase right) ≤ 34 * right.size := dualPhrase_size right
      simp only [SizeMotive, dualPhrase, Phrase.size] at c l r ⊢; omega
  | _, _, .unary op child => by
      have c : (dualValue child).size ≤ 34 * child.size := dualPhrase_size child
      have o := UnaryOp.dual_size op (dualValue child)
      show (UnaryOp.dual op (dualValue child)).size ≤ 34 * (child.size + 1)
      omega
  | _, _, .binary op left right => by
      have l : (dualValue left).size ≤ 34 * left.size := dualPhrase_size left
      have r : (dualValue right).size ≤ 34 * right.size := dualPhrase_size right
      have o := BinaryOp.dual_size op (dualValue left) (dualValue right)
      show (BinaryOp.dual op (dualValue left) (dualValue right)).size ≤
        34 * (left.size + right.size + 1)
      omega
  | _, _, .reduce op .real tensor => by
      have t : Phrase.size (dualPhrase tensor) ≤ 34 * tensor.size := dualPhrase_size tensor
      cases op <;>
        simp only [SizeMotive, dualPhrase, unary, Body.reduce, Phrase.size] at t ⊢ <;> omega
  | _, _, .reduce op .nnreal tensor => by
      have t : Phrase.size (dualPhrase tensor) ≤ 34 * tensor.size := dualPhrase_size tensor
      cases op <;>
        simp only [SizeMotive, dualPhrase, unary, Body.reduce, Phrase.size] at t ⊢ <;> omega
  | _, _, .tabulate body => by
      have b : Phrase.size (dualPhrase body) ≤ 34 * body.size := dualPhrase_size body
      simp only [SizeMotive, dualPhrase, Phrase.size] at b ⊢; omega
  | _, _, .tensorIndex tensor index => by
      have t : Phrase.size (dualPhrase tensor) ≤ 34 * tensor.size := dualPhrase_size tensor
      have i : Phrase.size (dualPhrase index) ≤ 34 * index.size := dualPhrase_size index
      simp only [SizeMotive, dualPhrase, Phrase.size] at t i ⊢; omega
  | _, _, .listNil => by simp only [SizeMotive, dualPhrase, Phrase.size]; omega
  | _, _, .listCons head tail => by
      have h : Phrase.size (dualPhrase head) ≤ 34 * head.size := dualPhrase_size head
      have t : Phrase.size (dualPhrase tail) ≤ 34 * tail.size := dualPhrase_size tail
      simp only [SizeMotive, dualPhrase, Phrase.size] at h t ⊢; omega
  | _, _, .listView child => by
      have c : Phrase.size (dualPhrase child) ≤ 34 * child.size := dualPhrase_size child
      simp only [SizeMotive, dualPhrase, Phrase.size] at c ⊢; omega
  | _, _, .listFold step initial values => by
      have s : Phrase.size (dualPhrase step) ≤ 34 * step.size := dualPhrase_size step
      have i : Phrase.size (dualPhrase initial) ≤ 34 * initial.size := dualPhrase_size initial
      have v : Phrase.size (dualPhrase values) ≤ 34 * values.size := dualPhrase_size values
      simp only [SizeMotive, dualPhrase, Phrase.size] at s i v ⊢; omega
  | _, _, .thunk _ => by simp only [SizeMotive, dualPhrase, Phrase.size]; omega
  | _, _, .argsNil => True.intro
  | _, _, .argsCons _ _ => True.intro
  | _, _, .ret _ => True.intro
  | _, _, .realFn _ _ => True.intro
  | _, _, .prim _ _ => True.intro
  | _, _, .lift _ => True.intro
  | _, _, .bind _ _ => True.intro
  | _, _, .score _ => True.intro
  | _, _, .normalize _ => True.intro
  | _, _, .sumCases _ _ _ => True.intro
  | _, _, .superpose _ _ => True.intro
  | _, _, .mem _ _ => True.intro
  | _, _, .vmap _ _ => True.intro
  | _, _, .force _ => True.intro
  | _, _, .recur _ => True.intro
termination_by structural _ _ phrase => phrase

/-- The dual of a value is linear in its size. -/
@[trust_claim] theorem dualValue_size {context : Ctx} {ty : Ty} (value : context ⊢ ty) :
    (dualValue value).size ≤ 34 * value.size :=
  dualPhrase_size value


/-! ### Curves near zero

A derivative at step zero reads a curve only on a ball around zero, so the
relation compares curves there and nowhere else. At the side `right` it reads
only the steps at or above zero, and every comparison below does the same. -/

/-- Two curves agree on the steps near zero at a side. -/
def AgreeNear (side : Side) {α : Type} (first second : selection.Carrier → α) : Prop :=
  NearZeroOn side fun step => first step = second step

/-- A curve is constant on the steps near zero at a side. -/
abbrev LocallyConstant (side : Side) {α : Type} (curve : selection.Carrier → α) : Prop :=
  AgreeNear side curve (fun _ => curve zero)

namespace LocallyConstant

variable {α β γ : Type}

/-- A constant curve is locally constant. -/
theorem const (value : α) : LocallyConstant side (fun _ : selection.Carrier => value) :=
  NearZeroOn.of_forall fun _ => rfl

/-- Local constancy moves across agreement near zero. -/
theorem congr {curve other : selection.Carrier → α} (constant : LocallyConstant side curve)
    (agree : AgreeNear side curve other) : LocallyConstant side other := by
  have atZero : curve zero = other zero := agree.at_zero
  show AgreeNear side other (fun _ => other zero)
  rw [← atZero]
  exact (agree.and constant).mono fun _ equal => equal.1.symm.trans equal.2

/-- Locally constant curves combine to a locally constant curve. -/
theorem combine {first : selection.Carrier → α} {second : selection.Carrier → β}
    (function : α → β → γ) (left : LocallyConstant side first)
    (right : LocallyConstant side second) :
    LocallyConstant side (fun step => function (first step) (second step)) :=
  (left.and right).mono fun _ equal => _root_.congr (congrArg function equal.1) equal.2

end LocallyConstant

/-- A curve that is positive at zero and has a derivative at a side stays
positive on the steps near zero at that side. -/
theorem positive_near {curve : selection.Carrier → selection.Carrier}
    {slope : selection.Carrier} (differentiable : HasDerivativeOn side curve zero slope)
    (positive : lt zero (curve zero)) : NearZeroOn side fun step => lt zero (curve step) := by
  classical
  obtain ⟨radius, radiusPositive, close⟩ := differentiable.continuous _ positive
  refine ⟨radius, radiusPositive, fun step small => ?_⟩
  show lt zero (curve (side.along step))
  by_cases atZero : step = zero
  · rw [atZero, side.along_zero]
    exact positive
  · have near : lt (neg (curve zero)) (sub (curve (add zero (side.along step))) (curve zero)) :=
      (abs_lt.mp (close step atZero small)).1
    have shifted := add_lt_add_right (curve zero) near
    rwa [add_comm (neg (curve zero)) (curve zero), add_neg, sub_add_cancel, zero_add]
      at shifted

/-- A constant curve has slope zero, written as the dual literal. -/
theorem const_slope (value : selection.Carrier) :
    HasDerivativeOn side (fun _ => value) zero (selection.ofRat 0) := by
  rw [ofRat_zero]
  exact hasDerivativeOn_const value zero

/-- The continuous comparison is true on a strict inequality. -/
theorem realLt_true {left right : selection.Carrier} (less : lt left right) :
    base.realLt left right = true :=
  @decide_eq_true _ (Classical.propDecidable _) less

/-- The continuous comparison is false without a strict inequality. -/
theorem realLt_false {left right : selection.Carrier} (notLess : ¬lt left right) :
    base.realLt left right = false :=
  @decide_eq_false _ (Classical.propDecidable _) notLess

/-- The continuous guard answers its positive branch on a positive operand. -/
theorem toPositive_inr {value : selection.Carrier} (positive : lt zero value) :
    base.toPositive value = .inr ⟨value, positive⟩ :=
  Semantics.toPositive_of_positive positive

/-- The continuous guard answers its unit branch on any other operand. -/
theorem toPositive_inl {value : selection.Carrier} (notPositive : ¬lt zero value) :
    base.toPositive value = .inl () :=
  Semantics.toPositive_of_not_positive notPositive

/-- The guard's jet as `Body.toPositive` computes it. -/
noncomputable def guardJet (jet : selection.Carrier × selection.Carrier) :
    (dualTy (ty% Unit ⊕ ℝ>0)).denote base :=
  match base.toPositive jet.1 with
  | .inl _ => .inl ()
  | .inr value => .inr (value, jet.2)

/-! ### The jet relation -/

/-- A curve of lists against one dual list. Near zero the curve has the dual's
length, and each position is related. -/
def RelatedList (side : Side) {α β : Type} (related : (selection.Carrier → α) → β → Prop) :
    (selection.Carrier → List α) → List β → Prop
  | curve, [] => AgreeNear side curve (fun _ => [])
  | curve, dual :: rest =>
      ∃ (head : selection.Carrier → α) (tail : selection.Carrier → List α),
        AgreeNear side curve (fun step => head step :: tail step) ∧
          related head dual ∧ RelatedList side related tail rest

/-- A curve of source values against one dual value, the logical relation of
the transform, read at a side. A real curve is related to its value and derivative at zero, a
nonnegative curve through its real embedding, a positive curve to its positive
value and the derivative of its real value, and a curve in a type without
reals to its value at zero when it is constant near zero. A sum curve stays in
the dual's branch near zero. An arrow sends related curves to related curves.
Every derivative and every "near zero" is read at the side. -/
def Related (side : Side) : (ty : Ty) → (selection.Carrier → ty.denote base) →
    (dualTy ty).denote base → Prop
  | .unit, curve, dual => LocallyConstant side curve ∧ curve zero = dual
  | .bool, curve, dual => LocallyConstant side curve ∧ curve zero = dual
  | .atom, curve, dual => LocallyConstant side curve ∧ curve zero = dual
  | .nat, curve, dual => LocallyConstant side curve ∧ curve zero = dual
  | .real, curve, dual => curve zero = dual.1 ∧ HasDerivativeOn side curve zero dual.2
  | .nnreal, curve, dual =>
      NNReal.toReal (curve zero) = dual.1 ∧
        HasDerivativeOn side (fun step => NNReal.toReal (curve step)) zero dual.2
  | .positive, curve, dual =>
      curve zero = dual.1 ∧ HasDerivativeOn side (fun step => (curve step).val) zero dual.2
  | .unitInterval, curve, dual => LocallyConstant side curve ∧ curve zero = dual
  | .index _, curve, dual => LocallyConstant side curve ∧ curve zero = dual
  | .product left right, curve, dual =>
      Related side left (fun step => (curve step).1) dual.1 ∧
        Related side right (fun step => (curve step).2) dual.2
  | .sum left _, curve, Sum.inl dual =>
      ∃ branch : selection.Carrier → left.denote base,
        AgreeNear side curve (fun step => Sum.inl (branch step)) ∧ Related side left branch dual
  | .sum _ right, curve, Sum.inr dual =>
      ∃ branch : selection.Carrier → right.denote base,
        AgreeNear side curve (fun step => Sum.inr (branch step)) ∧ Related side right branch dual
  | .arrow argument result, curve, dual =>
      ∀ (input : selection.Carrier → argument.denote base)
        (dualInput : (dualTy argument).denote base),
        Related side argument input dualInput →
          Related side result (fun step => curve step (input step)) (dual dualInput)
  | .tensor shape element, curve, dual =>
      ∀ index : Shape.Index shape,
        Related side element (fun step => curve step index) (dual index)
  | .list element, curve, dual => RelatedList side (Related side element) curve dual
  | .thunk _ _, _, _ => True

/-- A literal is constant, so its curve is related to its jet: each real entry
has slope zero, and every other entry is constant. -/
@[trust_claim] theorem literal_related : {ty : Ty} → (kind : LiteralType ty) → (value : kind.Carrier) →
    Related side ty (fun _ => kind.denote base value) (kind.dual.denote base (kind.jet value))
  | _, .bool, value => ⟨LocallyConstant.const value, rfl⟩
  | _, .nat, value => ⟨LocallyConstant.const value, rfl⟩
  | _, .real, value => ⟨rfl, const_slope (selection.ofRat value)⟩
  | _, .nnreal, value => ⟨rfl, const_slope (selection.ofRat value.val)⟩
  | _, .positive, value => ⟨rfl, const_slope (selection.ofRat value.val)⟩
  | _, .unitInterval, value => ⟨LocallyConstant.const (base.intervalLiteral value), rfl⟩
  | _, .index _, value => ⟨LocallyConstant.const value, rfl⟩
  | _, .product left right, value =>
      ⟨literal_related left value.1, literal_related right value.2⟩
  | _, .tensor _ element, value => fun index => by
      show Related side _ _ (element.dual.denote base
        ((Shape.Curried.map element.jet value).apply index))
      rw [Shape.Curried.apply_map]
      exact literal_related element (value.apply index)

/-- A literal form's curve is related to its jet. -/
@[trust_claim] theorem literalForm_related : {ty : Ty} → (form : LiteralForm ty) → (value : form.kind.Carrier) →
    Related side ty (fun _ => form.kind.denote base value)
      (form.dual.kind.denote base (form.jet value))
  | _, .index _, value => literal_related (.index _) value
  | _, .tensor _ element, value => literal_related (.tensor _ element) value

/-- A curve of environments against one dual environment, binder by binder. -/
def EnvRelated (side : Side) : (context : Ctx) → (selection.Carrier → Env base context) →
    Env base (dualCtx context) → Prop
  | [], _, _ => True
  | ty :: rest, curve, dual =>
      Related side ty (fun step => (curve step).1) dual.1 ∧
        EnvRelated side rest (fun step => (curve step).2) dual.2

/-- A related environment relates every variable to its dual. -/
theorem EnvRelated.get : {context : Ctx} → {ty : Ty} → (boundVar : Var context ty) →
    {curve : selection.Carrier → Env base context} → {dual : Env base (dualCtx context)} →
    EnvRelated side context curve dual →
      Related side ty (fun step => boundVar.get base (curve step))
        ((dualVar boundVar).get base dual)
  | _ :: _, _, .head, _, _, related => related.1
  | _ :: _, _, .tail boundVar, _, _, related => EnvRelated.get boundVar related.2

/-- The list relation reads its curve only near zero. -/
theorem RelatedList.congr_near {α β : Type} {related : (selection.Carrier → α) → β → Prop} :
    {curve other : selection.Carrier → List α} → {dual : List β} →
    AgreeNear side curve other → RelatedList side related curve dual →
      RelatedList side related other dual
  | _, _, [], agree, near =>
      (agree.and (show AgreeNear side _ fun _ => [] from near)).mono fun _ equal =>
        equal.1.symm.trans equal.2
  | _, _, _ :: _, agree, ⟨head, tail, near, headRelated, tailRelated⟩ =>
      ⟨head, tail, (agree.and near).mono fun _ equal => equal.1.symm.trans equal.2,
        headRelated, tailRelated⟩

/-- A reading of environments that is constant near zero along every curve
related to a dual environment and starting at `environment`. It is the relaxed
premise of a site whose operation is locally constant where its pointwise fact
fails. -/
def Steady (side : Side) {context : Ctx} {α : Type} (reading : Env base context → α)
    (environment : Env base context) : Prop :=
  ∀ (curve : selection.Carrier → Env base context) (dual : Env base (dualCtx context)),
    EnvRelated side context curve dual → curve zero = environment →
      LocallyConstant side fun step => reading (curve step)

/-- A reading that is the same at every environment is steady. A comparison
of values that read no variable is one, as a comparison of two literals is. -/
@[trust_claim] theorem Steady.of_constant {context : Ctx} {α : Type} {reading : Env base context → α}
    (constant : ∀ first second, reading first = reading second)
    (environment : Env base context) : Steady side reading environment :=
  fun curve _ _ _ => NearZeroOn.of_forall fun step => constant (curve step) (curve zero)

/-- The relation reads its curve only near zero. -/
@[trust_claim] theorem Related.congr_near : (ty : Ty) → {curve other : selection.Carrier → ty.denote base} →
    {dual : (dualTy ty).denote base} → AgreeNear side curve other → Related side ty curve dual →
      Related side ty other dual
  | .unit, _, _, _, agree, related =>
      ⟨LocallyConstant.congr related.1 agree, agree.at_zero.symm.trans related.2⟩
  | .bool, _, _, _, agree, related =>
      ⟨LocallyConstant.congr related.1 agree, agree.at_zero.symm.trans related.2⟩
  | .atom, _, _, _, agree, related =>
      ⟨LocallyConstant.congr related.1 agree, agree.at_zero.symm.trans related.2⟩
  | .nat, _, _, _, agree, related =>
      ⟨LocallyConstant.congr related.1 agree, agree.at_zero.symm.trans related.2⟩
  | .real, _, _, _, agree, related =>
      ⟨agree.at_zero.symm.trans related.1, related.2.congr_near_zero agree⟩
  | .nnreal, _, _, _, agree, related =>
      ⟨(congrArg NNReal.toReal agree.at_zero).symm.trans related.1,
        related.2.congr_near_zero (agree.mono fun _ equal => congrArg NNReal.toReal equal)⟩
  | .positive, _, _, _, agree, related =>
      ⟨agree.at_zero.symm.trans related.1,
        related.2.congr_near_zero (agree.mono fun _ equal => congrArg Subtype.val equal)⟩
  | .unitInterval, _, _, _, agree, related =>
      ⟨LocallyConstant.congr related.1 agree, agree.at_zero.symm.trans related.2⟩
  | .index _, _, _, _, agree, related =>
      ⟨LocallyConstant.congr related.1 agree, agree.at_zero.symm.trans related.2⟩
  | .product left right, _, _, _, agree, related =>
      ⟨Related.congr_near left (agree.mono fun _ equal => congrArg Prod.fst equal) related.1,
        Related.congr_near right (agree.mono fun _ equal => congrArg Prod.snd equal) related.2⟩
  | .sum _ _, _, _, Sum.inl _, agree, ⟨branch, near, related⟩ =>
      ⟨branch, (agree.and near).mono fun _ equal => equal.1.symm.trans equal.2, related⟩
  | .sum _ _, _, _, Sum.inr _, agree, ⟨branch, near, related⟩ =>
      ⟨branch, (agree.and near).mono fun _ equal => equal.1.symm.trans equal.2, related⟩
  | .arrow _ result, _, _, _, agree, related => fun input dualInput inputRelated =>
      Related.congr_near result
        (agree.mono fun step equal => congrArg (fun function => function (input step)) equal)
        (related input dualInput inputRelated)
  | .tensor _ element, _, _, _, agree, related => fun index =>
      Related.congr_near element
        (agree.mono fun _ equal => congrArg (fun tensor => tensor index) equal) (related index)
  | .list _, _, _, _, agree, related => RelatedList.congr_near agree related
  | .thunk _ _, _, _, _, _, _ => True.intro


/-- `log (1 + x)`'s jet as `Body.log1p` computes it: the logarithm's chain rule
where `1 + x` is positive, and the zero tangent elsewhere. -/
noncomputable def log1pJet (jet : selection.Carrier × selection.Carrier) :
    selection.Carrier × selection.Carrier :=
  (base.log1p jet.1,
    match base.realLt (selection.ofRat 0) (add (selection.ofRat 1) jet.1) with
    | true => div jet.2 (add (selection.ofRat 1) jet.1)
    | false => selection.ofRat 0)

/-! ### The rules

One lemma per operation, stated on semantic curves. Each conclusion is the
source operation along the curve against the value its dual computes, so the
value lemma closes every case by definitional unfolding. -/

namespace Related

variable {first second : selection.Carrier → selection.Carrier}
variable {firstJet secondJet : selection.Carrier × selection.Carrier}

theorem real_add (firstRelated : Related side (ty% ℝ) first firstJet)
    (secondRelated : Related side (ty% ℝ) second secondJet) :
    Related side (ty% ℝ) (fun step => add (first step) (second step))
      (add firstJet.1 secondJet.1, add firstJet.2 secondJet.2) :=
  ⟨congr (congrArg add firstRelated.1) secondRelated.1,
    hasDerivativeOn_add firstRelated.2 secondRelated.2⟩

theorem real_sub (firstRelated : Related side (ty% ℝ) first firstJet)
    (secondRelated : Related side (ty% ℝ) second secondJet) :
    Related side (ty% ℝ) (fun step => sub (first step) (second step))
      (sub firstJet.1 secondJet.1, sub firstJet.2 secondJet.2) :=
  ⟨congr (congrArg sub firstRelated.1) secondRelated.1,
    hasDerivativeOn_sub firstRelated.2 secondRelated.2⟩

theorem real_mul (firstRelated : Related side (ty% ℝ) first firstJet)
    (secondRelated : Related side (ty% ℝ) second secondJet) :
    Related side (ty% ℝ) (fun step => mul (first step) (second step))
      (mul firstJet.1 secondJet.1,
        add (mul firstJet.2 secondJet.1) (mul firstJet.1 secondJet.2)) := by
  refine ⟨congr (congrArg mul firstRelated.1) secondRelated.1, ?_⟩
  have slope := hasDerivativeOn_mul firstRelated.2 secondRelated.2
  rw [firstRelated.1, secondRelated.1] at slope
  exact slope

/-- The quotient rule needs a denominator that is nonzero at zero. -/
theorem real_div (firstRelated : Related side (ty% ℝ) first firstJet)
    (secondRelated : Related side (ty% ℝ) second secondJet) (nonzero : second zero ≠ zero) :
    Related side (ty% ℝ) (fun step => div (first step) (second step))
      (div firstJet.1 secondJet.1,
        div (sub (mul firstJet.2 secondJet.1) (mul firstJet.1 secondJet.2))
          (mul secondJet.1 secondJet.1)) := by
  refine ⟨congr (congrArg div firstRelated.1) secondRelated.1, ?_⟩
  have slope := hasDerivativeOn_div firstRelated.2 secondRelated.2 nonzero
  rw [firstRelated.1, secondRelated.1] at slope
  exact slope

/-- A denominator that is zero near zero makes the totalized quotient zero near
zero, and the quotient rule's jet divides by zero too, so it reads zero. -/
@[trust_claim] theorem real_div_vanishing (secondRelated : Related side (ty% ℝ) second secondJet)
    (constant : LocallyConstant side second)
    (vanishes : second zero = zero) :
    Related side (ty% ℝ) (fun step => div (first step) (second step))
      (div firstJet.1 secondJet.1,
        div (sub (mul firstJet.2 secondJet.1) (mul firstJet.1 secondJet.2))
          (mul secondJet.1 secondJet.1)) := by
  have denominator : secondJet.1 = zero := secondRelated.1.symm.trans vanishes
  have quotient : AgreeNear side (fun _ => zero) (fun step => div (first step) (second step)) :=
    constant.mono fun step equal => by
      show zero = div (first step) (second step)
      rw [equal, vanishes, div_zero]
  rw [denominator, mul_zero, mul_zero, div_zero, div_zero]
  exact ⟨quotient.at_zero.symm, (hasDerivativeOn_const zero zero).congr_near_zero quotient⟩

theorem real_neg (related : Related side (ty% ℝ) first firstJet) :
    Related side (ty% ℝ) (fun step => neg (first step)) (neg firstJet.1, neg firstJet.2) :=
  ⟨congrArg neg related.1, hasDerivativeOn_neg related.2⟩

/-- A comparison is constant near zero when its operands differ at zero. -/
theorem realLt (firstRelated : Related side (ty% ℝ) first firstJet)
    (secondRelated : Related side (ty% ℝ) second secondJet) (distinct : first zero ≠ second zero) :
    Related side (ty% 𝔹) (fun step => base.realLt (first step) (second step))
      (base.realLt firstJet.1 secondJet.1) := by
  refine ⟨?_, congr (congrArg base.realLt firstRelated.1) secondRelated.1⟩
  rcases lt_or_lt_of_ne distinct with below | above
  · refine (positive_near (hasDerivativeOn_sub secondRelated.2 firstRelated.2)
      (sub_positive_iff.mpr below)).mono fun step stays => ?_
    show base.realLt (first step) (second step) = base.realLt (first zero) (second zero)
    rw [realLt_true (sub_positive_iff.mp stays), realLt_true below]
  · refine (positive_near (hasDerivativeOn_sub firstRelated.2 secondRelated.2)
      (sub_positive_iff.mpr above)).mono fun step stays => ?_
    show base.realLt (first step) (second step) = base.realLt (first zero) (second zero)
    rw [realLt_false (fun less => lt_irrefl _ (lt_trans less (sub_positive_iff.mp stays))),
      realLt_false (fun less => lt_irrefl _ (lt_trans less above))]

/-- The guard keeps its branch near zero when its operand is nonzero at zero or
constant near zero. On the positive branch the payload's curve is the operand's,
so it carries the operand's tangent. -/
theorem toPositive {first : selection.Carrier → selection.Carrier}
    {jet : selection.Carrier × selection.Carrier} (related : Related side (ty% ℝ) first jet)
    (site : first zero ≠ zero ∨ LocallyConstant side first) :
    Related side (ty% Unit ⊕ ℝ>0) (fun step => base.toPositive (first step)) (guardJet jet) := by
  classical
  obtain ⟨atZero, slope⟩ := related
  by_cases positive : lt zero (first zero)
  · have jetPositive : lt zero jet.1 := by rw [← atZero]; exact positive
    have near := positive_near slope positive
    unfold guardJet
    rw [toPositive_inr jetPositive]
    refine ⟨fun step => if stays : lt zero (first step) then ⟨first step, stays⟩
      else ⟨jet.1, jetPositive⟩, near.mono fun step stays => ?_, ?_, ?_⟩
    · dsimp only
      rw [toPositive_inr stays, dite_eq_left_of_eq_true (eq_true stays)]
    · exact Subtype.ext (by dsimp only; split <;> first | exact atZero | rfl)
    · refine slope.congr_near_zero (near.mono fun step stays => ?_)
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true stays)]
  · have jetNotPositive : ¬lt zero jet.1 := by rw [← atZero]; exact positive
    unfold guardJet
    rw [toPositive_inl jetNotPositive]
    have stays : NearZeroOn side fun step => ¬lt zero (first step) := by
      rcases site with nonzero | constant
      · have negative : lt (first zero) zero := (lt_or_lt_of_ne nonzero).resolve_right positive
        exact (positive_near (hasDerivativeOn_neg slope) (neg_positive_iff.mpr negative)).mono
          fun _ below above => lt_irrefl _ (lt_trans above (neg_positive_iff.mp below))
      · exact constant.mono fun _ equal above => positive (by rwa [equal] at above)
    exact ⟨fun _ => (), stays.mono fun _ notPositive => toPositive_inl notPositive,
      LocallyConstant.const (), rfl⟩

/-- The floor keeps its value near zero when its operand is no positive natural
at zero. The operand then lies strictly below the successor of its floor and,
at a positive floor, strictly above the floor itself, and stays there. -/
theorem natFloor {first : selection.Carrier → selection.Carrier}
    {jet : selection.Carrier × selection.Carrier} (related : Related side (ty% ℝ) first jet)
    (offGrid : ∀ n : Nat, first zero ≠ base.natToReal (n + 1)) :
    Related side (ty% ℕ) (fun step => base.natFloor (first step)) (base.natFloor jet.1) := by
  obtain ⟨atZero, slope⟩ := related
  refine ⟨?_, congrArg base.natFloor atZero⟩
  obtain ⟨below, least⟩ :=
    (Semantics.natFloor_eq_iff (first zero) (Semantics.natFloor (first zero))).mp rfl
  have under : NearZeroOn side fun step =>
      Semantics.BelowSucc (first step) (Semantics.natFloor (first zero)) :=
    (positive_near (hasDerivativeOn_sub (hasDerivativeOn_const _ zero) slope)
      (sub_positive_iff.mpr below)).mono fun _ stays => sub_positive_iff.mp stays
  show NearZeroOn side fun step =>
    Semantics.natFloor (first step) = Semantics.natFloor (first zero)
  cases floor : Semantics.natFloor (first zero) with
  | zero =>
      rw [floor] at under
      exact under.mono fun _ stays => (Semantics.natFloor_eq_iff _ 0).mpr
        ⟨stays, fun _ less => absurd less (Nat.not_lt_zero _)⟩
  | succ k =>
      rw [floor] at under least
      have reached : le (base.natToReal (k + 1)) (first zero) := by
        rcases le_total (first zero) (base.natToReal (k + 1)) with atMost | atLeast
        · exact Classical.byContradiction fun failed =>
            least k (Nat.lt_succ_self k) ⟨atMost, failed⟩
        · exact atLeast
      have above : lt (base.natToReal (k + 1)) (first zero) :=
        (lt_or_lt_of_ne (offGrid k)).resolve_left fun less => not_le_of_lt less reached
      have over : NearZeroOn side fun step => lt (base.natToReal (k + 1)) (first step) :=
        (positive_near (hasDerivativeOn_sub slope (hasDerivativeOn_const _ zero))
          (sub_positive_iff.mpr above)).mono fun _ stays => sub_positive_iff.mp stays
      refine (under.and over).mono fun step bounds => (Semantics.natFloor_eq_iff _ (k + 1)).mpr
        ⟨bounds.1, fun m less fallen => ?_⟩
      have atMost : le (selection.ofRat ((m + 1 : Nat) : Rat)) (base.natToReal (k + 1)) :=
        (ofRat_le_iff _ _).mpr (Rat.natCast_le_natCast.mpr (by omega))
      exact lt_irrefl _ (lt_trans (lt_of_lt_of_le fallen atMost) bounds.2)

end Related

/-- The clamp's jet as `Body.clamp` computes it: the jet itself above zero,
the zero jet below, and at a tie the jet where its tangent is positive and the
zero jet elsewhere. -/
noncomputable def clampJet (jet : selection.Carrier × selection.Carrier) :
    selection.Carrier × selection.Carrier :=
  match base.realLt (selection.ofRat 0) jet.1 with
  | true => jet
  | false =>
      match base.realLt jet.1 (selection.ofRat 0) with
      | true => (selection.ofRat 0, selection.ofRat 0)
      | false =>
          match base.realLt (selection.ofRat 0) jet.2 with
          | true => jet
          | false => (selection.ofRat 0, selection.ofRat 0)

@[trust_claim] theorem clampJet_positive {jet : selection.Carrier × selection.Carrier}
    (positive : lt zero jet.1) : clampJet jet = jet := by
  unfold clampJet
  rw [ofRat_zero, realLt_true positive]

@[trust_claim] theorem clampJet_negative {jet : selection.Carrier × selection.Carrier}
    (negative : lt jet.1 zero) : clampJet jet = (selection.ofRat 0, selection.ofRat 0) := by
  unfold clampJet
  rw [ofRat_zero, realLt_false (fun less => lt_irrefl _ (lt_trans less negative)),
    realLt_true negative]

@[trust_claim] theorem clampJet_rising {jet : selection.Carrier × selection.Carrier} (tie : jet.1 = zero)
    (rising : lt zero jet.2) : clampJet jet = jet := by
  unfold clampJet
  rw [ofRat_zero, tie, realLt_false (lt_irrefl zero), realLt_true rising]

@[trust_claim] theorem clampJet_flat {jet : selection.Carrier × selection.Carrier} (tie : jet.1 = zero)
    (flat : ¬lt zero jet.2) : clampJet jet = (selection.ofRat 0, selection.ofRat 0) := by
  unfold clampJet
  rw [ofRat_zero, tie, realLt_false (lt_irrefl zero), realLt_false flat]

/-- A curve that vanishes at zero with a positive right slope is nonnegative
at the steps near zero to the right. -/
@[trust_claim] theorem rising_near {curve : selection.Carrier → selection.Carrier}
    {slope : selection.Carrier} (differentiable : HasDerivativeOn .right curve zero slope)
    (vanishes : curve zero = zero) (rising : lt zero slope) :
    NearZeroOn .right fun step => le zero (curve step) := by
  classical
  obtain ⟨radius, radiusPositive, close⟩ := differentiable slope rising
  refine ⟨radius, radiusPositive, fun step small => ?_⟩
  show le zero (curve (abs step))
  by_cases atZero : step = zero
  · rw [atZero, abs_zero, vanishes]
    exact le_refl zero
  · have near : lt (neg slope) (sub (secant curve zero (abs step)) slope) :=
      (abs_lt.mp (close step atZero small)).1
    have secantPositive : lt zero (secant curve zero (abs step)) := by real_grind
    have reached : abs step ≠ zero := Side.right.along_nonzero atZero
    have scaled : mul (abs step) (secant curve zero (abs step)) = curve (abs step) := by
      rw [secant, mul_div_cancel _ reached, vanishes, sub_zero, zero_add]
    rw [← scaled]
    exact mul_nonnegative (abs_nonnegative step) (le_of_lt secantPositive)

/-- A curve that vanishes at zero with a right slope at most zero clamps to a
curve whose right slope is zero. -/
@[trust_claim] theorem clamp_flat {curve : selection.Carrier → selection.Carrier}
    {slope : selection.Carrier} (differentiable : HasDerivativeOn .right curve zero slope)
    (vanishes : curve zero = zero) (flat : ¬lt zero slope) :
    HasDerivativeOn .right (fun step => NNReal.toReal (NNReal.ofReal (curve step))) zero
      zero := by
  classical
  intro epsilon positive
  obtain ⟨radius, radiusPositive, close⟩ := differentiable epsilon positive
  refine ⟨radius, radiusPositive, fun step nonzero small => ?_⟩
  have distance : lt (abs (sub (div (sub (curve (add zero (abs step))) (curve zero)) (abs step))
      slope)) epsilon := close step nonzero small
  have atZero : NNReal.toReal (NNReal.ofReal (curve zero)) = zero := by
    rw [vanishes, NNReal.toReal_ofReal (le_refl zero)]
  show lt (abs (sub (div (sub (NNReal.toReal (NNReal.ofReal (curve (add zero (abs step)))))
    (NNReal.toReal (NNReal.ofReal (curve zero)))) (abs step)) zero)) epsilon
  rw [atZero, sub_zero, sub_zero, zero_add]
  rw [vanishes, sub_zero, zero_add] at distance
  have nonpositive : le slope zero := by
    rcases lt_trichotomy slope zero with below | equal | above
    · exact le_of_lt below
    · rw [equal]
      exact le_refl zero
    · exact absurd above flat
  by_cases nonnegative : le zero (curve (abs step))
  · rw [NNReal.toReal_ofReal nonnegative]
    have quotient : le zero (div (curve (abs step)) (abs step)) :=
      div_nonnegative nonnegative (abs_nonnegative step)
    rw [abs_of_nonnegative quotient]
    have below := (abs_lt.mp distance).2
    real_grind
  · rw [NNReal.ofReal_of_not_nonnegative nonnegative, NNReal.toReal_zero, zero_div, abs_zero]
    exact positive

/-- `φ(x) / Φ(x)`, the slope of `log Φ` at `x`, as `log Φ`'s dual computes it:
the exponential of the standard log density less `log Φ(x)`. -/
noncomputable def logNormalCdfSlope (x : selection.Carrier) : selection.Carrier :=
  Problib.Analysis.exp
    (sub (sub (neg (div (mul x x) (selection.ofRat 2)))
        (div (Problib.Analysis.Logarithm.logIntegral (mul (selection.ofRat 2) Problib.Analysis.pi))
          (selection.ofRat 2)))
      (Problib.Analysis.Gaussian.logCdf x))

/-- The slope is the standard density over Φ. -/
theorem logNormalCdfSlope_eq (x : selection.Carrier) :
    logNormalCdfSlope x =
      div (Problib.Analysis.Gaussian.density zero one x).toReal (Problib.Analysis.Gaussian.cdf x) := by
  have quotient : ∀ first second : selection.Carrier,
      div (Problib.Analysis.exp first) (Problib.Analysis.exp second) =
        Problib.Analysis.exp (sub first second) := fun first second => by
    rw [sub_eq_add_neg, Problib.Analysis.exp_add, Problib.Analysis.exp_neg, div_eq_mul_inverse]
  rw [Problib.Analysis.Gaussian.density_exp zero one x one_positive,
    show Problib.Analysis.Gaussian.cdf x = Problib.Analysis.exp (Problib.Analysis.Gaussian.logCdf x)
      from (Problib.Analysis.exp_log _ (Problib.Analysis.Gaussian.cdf_positive x)).symm,
    quotient]
  unfold logNormalCdfSlope Problib.Analysis.Gaussian.logDensity
  rw [sub_zero, mul_one, mul_one, one_add_one]

namespace Related

theorem nnreal_add {first second : selection.Carrier → NNReal}
    {firstJet secondJet : selection.Carrier × selection.Carrier}
    (firstRelated : Related side (ty% ℝ≥0) first firstJet)
    (secondRelated : Related side (ty% ℝ≥0) second secondJet) :
    Related side (ty% ℝ≥0) (fun step => NNReal.add (first step) (second step))
      (add firstJet.1 secondJet.1, add firstJet.2 secondJet.2) :=
  real_add (first := fun step => NNReal.toReal (first step))
    (second := fun step => NNReal.toReal (second step)) firstRelated secondRelated

theorem nnreal_mul {first second : selection.Carrier → NNReal}
    {firstJet secondJet : selection.Carrier × selection.Carrier}
    (firstRelated : Related side (ty% ℝ≥0) first firstJet)
    (secondRelated : Related side (ty% ℝ≥0) second secondJet) :
    Related side (ty% ℝ≥0) (fun step => NNReal.mul (first step) (second step))
      (mul firstJet.1 secondJet.1,
        add (mul firstJet.2 secondJet.1) (mul firstJet.1 secondJet.2)) :=
  real_mul (first := fun step => NNReal.toReal (first step))
    (second := fun step => NNReal.toReal (second step)) firstRelated secondRelated

/-- The clamp is the identity near a positive value and zero near a negative
one, at either side. -/
theorem to_nnreal {curve : selection.Carrier → selection.Carrier}
    {jet : selection.Carrier × selection.Carrier} (related : Related side (ty% ℝ) curve jet)
    (nonzero : curve zero ≠ zero) :
    Related side (ty% ℝ≥0) (fun step => NNReal.ofReal (curve step)) (clampJet jet) := by
  obtain ⟨atZero, slope⟩ := related
  rcases lt_or_lt_of_ne nonzero with negative | positive
  · rw [clampJet_negative (by rw [← atZero]; exact negative), ofRat_zero]
    have vanishes : AgreeNear side (fun _ => zero)
        (fun step => NNReal.toReal (NNReal.ofReal (curve step))) :=
      (positive_near (hasDerivativeOn_neg slope) (neg_positive_iff.mpr negative)).mono
        fun _ below => ((congrArg NNReal.toReal (NNReal.ofReal_of_not_nonnegative
          (not_le_of_lt (neg_positive_iff.mp below)))).trans NNReal.toReal_zero).symm
    exact ⟨vanishes.at_zero.symm, (hasDerivativeOn_const zero zero).congr_near_zero vanishes⟩
  · rw [clampJet_positive (by rw [← atZero]; exact positive)]
    have keeps : AgreeNear side curve (fun step => NNReal.toReal (NNReal.ofReal (curve step))) :=
      (positive_near slope positive).mono fun _ above =>
        (NNReal.toReal_ofReal (le_of_lt above)).symm
    exact ⟨keeps.at_zero.symm.trans atZero, slope.congr_near_zero keeps⟩

/-- An argument that is zero near zero clamps to zero near zero. Its tangent
is zero, so the clamp's jet is the zero jet. -/
@[trust_claim] theorem to_nnreal_vanishing {curve : selection.Carrier → selection.Carrier}
    {jet : selection.Carrier × selection.Carrier} (related : Related side (ty% ℝ) curve jet)
    (constant : LocallyConstant side curve) (vanishes : curve zero = zero) :
    Related side (ty% ℝ≥0) (fun step => NNReal.ofReal (curve step)) (clampJet jet) := by
  have still : HasDerivativeOn side curve zero zero :=
    (hasDerivativeOn_const (curve zero) zero).congr_near_zero
      (constant.mono fun _ equal => equal.symm)
  have flat : jet.2 = zero := approaches_unique related.2 still
  rw [clampJet_flat (related.1.symm.trans vanishes) (by rw [flat]; exact lt_irrefl zero),
    ofRat_zero]
  have clamped : AgreeNear side (fun _ => zero)
      (fun step => NNReal.toReal (NNReal.ofReal (curve step))) :=
    constant.mono fun step equal => by
      show zero = NNReal.toReal (NNReal.ofReal (curve step))
      rw [equal, vanishes, NNReal.toReal_ofReal (le_refl zero)]
  exact ⟨clamped.at_zero.symm, (hasDerivativeOn_const zero zero).congr_near_zero clamped⟩

/-- At a tie the clamp has a kink, and only its right derivative exists: the
tangent where the tangent is positive, and zero elsewhere. That is the jet the
dual computes by comparing the tangent with zero. -/
@[trust_claim] theorem to_nnreal_tie {curve : selection.Carrier → selection.Carrier}
    {jet : selection.Carrier × selection.Carrier} (related : Related .right (ty% ℝ) curve jet)
    (tie : curve zero = zero) :
    Related .right (ty% ℝ≥0) (fun step => NNReal.ofReal (curve step)) (clampJet jet) := by
  obtain ⟨atZero, slope⟩ := related
  have primal : jet.1 = zero := atZero.symm.trans tie
  have clampedZero : NNReal.toReal (NNReal.ofReal (curve zero)) = zero := by
    rw [tie, NNReal.toReal_ofReal (le_refl zero)]
  by_cases rising : lt zero jet.2
  · rw [clampJet_rising primal rising]
    have keeps : AgreeNear .right curve
        (fun step => NNReal.toReal (NNReal.ofReal (curve step))) :=
      (rising_near slope tie rising).mono fun _ nonnegative =>
        (NNReal.toReal_ofReal nonnegative).symm
    exact ⟨clampedZero.trans primal.symm, slope.congr_near_zero keeps⟩
  · rw [clampJet_flat primal rising, ofRat_zero]
    exact ⟨clampedZero, clamp_flat slope tie rising⟩

/-- A nonnegative curve is related through its real embedding, which is the
inclusion's curve, so the inclusion relates the same jet. -/
theorem nnreal_to_real {curve : selection.Carrier → NNReal} {dual : Jet.denote base}
    (related : Related side (ty% ℝ≥0) curve dual) :
    Related side (ty% ℝ) (fun step => NNReal.toReal (curve step)) dual :=
  related

/-- A positive curve read as a real keeps its value and its tangent. -/
@[trust_claim] theorem positiveToReal_eval {curve : selection.Carrier → (ty% ℝ>0).denote base}
    {dual : (dualTy .positive).denote base} (related : Related side (ty% ℝ>0) curve dual) :
    Related side (ty% ℝ) (fun step => base.positiveToReal (curve step))
      (base.positiveToReal dual.1, dual.2) :=
  ⟨congrArg Subtype.val related.1, related.2⟩

/-- A positive curve read as a weight keeps its value and its tangent. -/
@[trust_claim] theorem positiveToNNReal_eval {curve : selection.Carrier → (ty% ℝ>0).denote base}
    {dual : (dualTy .positive).denote base} (related : Related side (ty% ℝ>0) curve dual) :
    Related side (ty% ℝ≥0) (fun step => base.positiveToNNReal (curve step))
      (base.positiveToReal dual.1, dual.2) :=
  ⟨congrArg Subtype.val related.1, related.2⟩

/-- A positive value is not zero. -/
@[trust_claim] theorem positive_ne_zero {value : selection.Carrier} (positive : lt zero value) :
    value ≠ zero :=
  fun vanished => lt_irrefl zero (vanished ▸ positive)

/-- The quotient rule's slope, divided through once by the denominator. -/
@[trust_claim] theorem quotient_slope (first firstSlope secondSlope : selection.Carrier)
    {second : selection.Carrier} (nonzero : second ≠ zero) :
    div (sub (mul firstSlope second) (mul first secondSlope)) (mul second second) =
      div (sub firstSlope (mul (div first second) secondSlope)) second := by
  have square : mul second second ≠ zero := fun vanished =>
    nonzero ((mul_eq_zero_iff.mp vanished).elim id id)
  apply mul_right_cancel_of_nonzero square
  rw [div_mul_cancel _ square, ← mul_assoc (div _ second), div_mul_cancel _ nonzero, sub_mul,
    mul_assoc (div first second), mul_comm secondSlope second,
    ← mul_assoc (div first second), div_mul_cancel _ nonzero]

variable {first second : selection.Carrier → (ty% ℝ>0).denote base}
variable {firstJet secondJet : (dualTy .positive).denote base}

@[trust_claim] theorem positiveAdd (firstRelated : Related side (ty% ℝ>0) first firstJet)
    (secondRelated : Related side (ty% ℝ>0) second secondJet) :
    Related side (ty% ℝ>0) (fun step => base.positiveAdd (first step) (second step))
      (base.positiveAdd firstJet.1 secondJet.1, add firstJet.2 secondJet.2) :=
  ⟨congr (congrArg base.positiveAdd firstRelated.1) secondRelated.1,
    hasDerivativeOn_add firstRelated.2 secondRelated.2⟩

/-- A positive curve plus a nonnegative one is related to the sum of their
jets. The clamp returns the nonnegative operand from its real primal. -/
@[trust_claim] theorem positiveAddNNReal {weight : selection.Carrier → (ty% ℝ≥0).denote base}
    {weightJet : (dualTy .nnreal).denote base}
    (firstRelated : Related side (ty% ℝ>0) first firstJet)
    (weightRelated : Related side (ty% ℝ≥0) weight weightJet) :
    Related side (ty% ℝ>0) (fun step => base.positiveAddNNReal (first step) (weight step))
      (base.positiveAddNNReal firstJet.1 (base.toNNReal weightJet.1),
        add firstJet.2 weightJet.2) := by
  refine ⟨?_, hasDerivativeOn_add firstRelated.2 weightRelated.2⟩
  rw [← firstRelated.1, ← weightRelated.1]
  show _ = base.positiveAddNNReal (first zero) (NNReal.ofReal (NNReal.toReal (weight zero)))
  rw [NNReal.ofReal_toReal]

@[trust_claim] theorem positiveMul (firstRelated : Related side (ty% ℝ>0) first firstJet)
    (secondRelated : Related side (ty% ℝ>0) second secondJet) :
    Related side (ty% ℝ>0) (fun step => base.positiveMul (first step) (second step))
      (base.positiveMul firstJet.1 secondJet.1,
        add (mul firstJet.2 secondJet.1.val) (mul firstJet.1.val secondJet.2)) := by
  refine ⟨congr (congrArg base.positiveMul firstRelated.1) secondRelated.1, ?_⟩
  have slope : HasDerivativeOn side (fun step => mul (first step).val (second step).val) zero
      (add (mul firstJet.2 (second zero).val) (mul (first zero).val secondJet.2)) :=
    hasDerivativeOn_mul firstRelated.2 secondRelated.2
  rw [firstRelated.1, secondRelated.1] at slope
  exact slope

/-- A positive denominator never vanishes, so the quotient rule needs no
premise. -/
@[trust_claim] theorem positiveDiv (firstRelated : Related side (ty% ℝ>0) first firstJet)
    (secondRelated : Related side (ty% ℝ>0) second secondJet) :
    Related side (ty% ℝ>0) (fun step => base.positiveDiv (first step) (second step))
      (base.positiveDiv firstJet.1 secondJet.1,
        div (sub firstJet.2 (mul (div firstJet.1.val secondJet.1.val) secondJet.2))
          secondJet.1.val) := by
  refine ⟨congr (congrArg base.positiveDiv firstRelated.1) secondRelated.1, ?_⟩
  have slope : HasDerivativeOn side (fun step => div (first step).val (second step).val) zero
      (div (sub (mul firstJet.2 (second zero).val) (mul (first zero).val secondJet.2))
        (mul (second zero).val (second zero).val)) :=
    hasDerivativeOn_div firstRelated.2 secondRelated.2 (positive_ne_zero (second zero).property)
  rw [firstRelated.1, secondRelated.1,
    quotient_slope _ _ _ (positive_ne_zero secondJet.1.property)] at slope
  exact slope

@[trust_claim] theorem realDivPositive {numerator : selection.Carrier → selection.Carrier}
    {numeratorJet : selection.Carrier × selection.Carrier}
    (numeratorRelated : Related side (ty% ℝ) numerator numeratorJet)
    (secondRelated : Related side (ty% ℝ>0) second secondJet) :
    Related side (ty% ℝ) (fun step => div (numerator step) (second step).val)
      (div numeratorJet.1 secondJet.1.val,
        div (sub numeratorJet.2 (mul (div numeratorJet.1 secondJet.1.val) secondJet.2))
          secondJet.1.val) := by
  refine ⟨congr (congrArg div numeratorRelated.1) (congrArg Subtype.val secondRelated.1), ?_⟩
  have slope : HasDerivativeOn side (fun step => div (numerator step) (second step).val) zero
      (div (sub (mul numeratorJet.2 (second zero).val) (mul (numerator zero) secondJet.2))
        (mul (second zero).val (second zero).val)) :=
    hasDerivativeOn_div numeratorRelated.2 secondRelated.2
      (positive_ne_zero (second zero).property)
  rw [numeratorRelated.1, secondRelated.1,
    quotient_slope _ _ _ (positive_ne_zero secondJet.1.property)] at slope
  exact slope

/-- The positive square root, by the chain rule through the real root. -/
@[trust_claim] theorem positiveSqrt (related : Related side (ty% ℝ>0) first firstJet) :
    Related side (ty% ℝ>0) (fun step => base.positiveSqrt (first step))
      (base.positiveSqrt firstJet.1,
        div firstJet.2
          (add (base.positiveSqrt firstJet.1).val (base.positiveSqrt firstJet.1).val)) := by
  refine ⟨congrArg base.positiveSqrt related.1, ?_⟩
  have slope : HasDerivativeOn side
      (fun step => (Problib.Analysis.sqrt (NNReal.ofReal (first step).val)).val) zero
      (mul (inverse (mul (add one one)
        (Problib.Analysis.sqrt (NNReal.ofReal (first zero).val)).val)) firstJet.2) :=
    hasDerivativeOn_comp (outer := fun value => (Problib.Analysis.sqrt (NNReal.ofReal value)).val)
      (inner := fun step => (first step).val)
      (Problib.Analysis.sqrt_hasDerivative _ (first zero).property) related.2
  rw [related.1, add_mul, one_mul, mul_comm (inverse _) firstJet.2, ← div_eq_mul_inverse]
    at slope
  exact slope

/-- The exponential read as a positive, by the chain rule. -/
@[trust_claim] theorem expPositive {curve : selection.Carrier → selection.Carrier}
    {jet : selection.Carrier × selection.Carrier} (related : Related side (ty% ℝ) curve jet) :
    Related side (ty% ℝ>0) (fun step => base.expPositive (curve step))
      (base.expPositive jet.1, mul (Problib.Analysis.exp jet.1) jet.2) := by
  refine ⟨congrArg base.expPositive related.1, ?_⟩
  have slope : HasDerivativeOn side (fun step => Problib.Analysis.exp (curve step)) zero
      (mul (Problib.Analysis.exp (curve zero)) jet.2) :=
    hasDerivativeOn_comp (Problib.Analysis.hasDerivative_exp _) related.2
  rw [related.1] at slope
  exact slope

/-- The logarithm of a positive, by the chain rule: its slope is the operand's
slope divided by the operand. -/
@[trust_claim] theorem logPositive (related : Related side (ty% ℝ>0) first firstJet) :
    Related side (ty% ℝ) (fun step => base.logPositive (first step))
      (base.logPositive firstJet.1, div firstJet.2 firstJet.1.val) := by
  refine ⟨congrArg base.logPositive related.1, ?_⟩
  have slope : HasDerivativeOn side
      (fun step => Problib.Analysis.Logarithm.logIntegral (first step).val) zero
      (mul (inverse (first zero).val) firstJet.2) :=
    hasDerivativeOn_comp (outer := Problib.Analysis.Logarithm.logIntegral)
      (inner := fun step => (first step).val)
      (Problib.Analysis.Logarithm.hasDerivative_log (first zero).property) related.2
  rw [related.1, mul_comm, ← div_eq_mul_inverse] at slope
  exact slope

/-- `log (1 + x)`, by the chain rule where `1 + x` is positive at zero. Where it
is negative at zero, or zero and held constant, the row is zero near zero, and
the jet reads the zero tangent. -/
@[trust_claim] theorem log1p {operand : selection.Carrier → selection.Carrier}
    {jet : selection.Carrier × selection.Carrier}
    (related : Related side (ty% ℝ) operand jet)
    (site : add (selection.ofRat 1) (operand zero) ≠ zero ∨
      LocallyConstant side fun step => add (selection.ofRat 1) (operand step)) :
    Related side (ty% ℝ) (fun step => base.log1p (operand step)) (log1pJet jet) := by
  obtain ⟨atZero, slope⟩ := related
  have shifted : HasDerivativeOn side (fun step => add (selection.ofRat 1) (operand step)) zero
      (add zero jet.2) :=
    hasDerivativeOn_add (hasDerivativeOn_const _ zero) slope
  rw [zero_add] at shifted
  unfold log1pJet
  refine ⟨congrArg base.log1p atZero, ?_⟩
  by_cases positive : lt zero (add (selection.ofRat 1) (operand zero))
  · have test : base.realLt (selection.ofRat 0) (add (selection.ofRat 1) jet.1) = true := by
      rw [ofRat_zero, ← atZero]
      exact realLt_true positive
    rw [test]
    have chain := hasDerivativeOn_comp (outer := Problib.Analysis.Logarithm.logIntegral)
      (inner := fun step => add (selection.ofRat 1) (operand step))
      (Problib.Analysis.Logarithm.hasDerivative_log positive) shifted
    rw [atZero, mul_comm, ← div_eq_mul_inverse] at chain
    exact chain
  · have test : base.realLt (selection.ofRat 0) (add (selection.ofRat 1) jet.1) = false := by
      rw [ofRat_zero, ← atZero]
      exact realLt_false positive
    rw [test]
    have stays : NearZeroOn side fun step => ¬lt zero (add (selection.ofRat 1) (operand step)) := by
      rcases site with nonzero | constant
      · have negative : lt (add (selection.ofRat 1) (operand zero)) zero :=
          (lt_or_lt_of_ne nonzero).resolve_right positive
        exact (positive_near (hasDerivativeOn_neg shifted) (neg_positive_iff.mpr negative)).mono
          fun _ below above => lt_irrefl _ (lt_trans above (neg_positive_iff.mp below))
      · refine constant.mono fun step equal above => positive ?_
        have same : add (selection.ofRat 1) (operand step) =
            add (selection.ofRat 1) (operand zero) := equal
        rwa [same] at above
    have vanishes : AgreeNear side (fun _ => zero) (fun step => base.log1p (operand step)) :=
      stays.mono fun _ notPositive =>
        (Problib.Analysis.Logarithm.log_of_nonpositive _ (not_lt_iff_le.mp notPositive)).symm
    exact (const_slope zero).congr_near_zero vanishes

/-- The sine, by the chain rule: its slope is the operand's times the cosine. -/
@[trust_claim] theorem sin {curve : selection.Carrier → selection.Carrier}
    {jet : selection.Carrier × selection.Carrier} (related : Related side (ty% ℝ) curve jet) :
    Related side (ty% ℝ) (fun step => base.sin (curve step))
      (base.sin jet.1, mul (Problib.Analysis.cos jet.1) jet.2) := by
  refine ⟨congrArg base.sin related.1, ?_⟩
  have slope : HasDerivativeOn side (fun step => Problib.Analysis.sin (curve step)) zero
      (mul (Problib.Analysis.cos (curve zero)) jet.2) :=
    hasDerivativeOn_comp (Problib.Analysis.hasDerivative_sin _) related.2
  rw [related.1] at slope
  exact slope

/-- The cosine, by the chain rule: its slope is the operand's times the negated
sine. -/
@[trust_claim] theorem cos {curve : selection.Carrier → selection.Carrier}
    {jet : selection.Carrier × selection.Carrier} (related : Related side (ty% ℝ) curve jet) :
    Related side (ty% ℝ) (fun step => base.cos (curve step))
      (base.cos jet.1, mul (neg (Problib.Analysis.sin jet.1)) jet.2) := by
  refine ⟨congrArg base.cos related.1, ?_⟩
  have slope : HasDerivativeOn side (fun step => Problib.Analysis.cos (curve step)) zero
      (mul (neg (Problib.Analysis.sin (curve zero))) jet.2) :=
    hasDerivativeOn_comp (Problib.Analysis.hasDerivative_cos _) related.2
  rw [related.1] at slope
  exact slope

/-- The arctangent, by the chain rule: its slope is the operand's over
`1 + x²`. -/
@[trust_claim] theorem atan {curve : selection.Carrier → selection.Carrier}
    {jet : selection.Carrier × selection.Carrier} (related : Related side (ty% ℝ) curve jet) :
    Related side (ty% ℝ) (fun step => base.atan (curve step))
      (base.atan jet.1, div jet.2 (add (selection.ofRat 1) (mul jet.1 jet.1))) := by
  refine ⟨congrArg base.atan related.1, ?_⟩
  have slope : HasDerivativeOn side (fun step => Problib.Analysis.atan (curve step)) zero
      (mul (inverse (add one (mul (curve zero) (curve zero)))) jet.2) :=
    hasDerivativeOn_comp (Problib.Analysis.hasDerivative_atan _) related.2
  rw [related.1, mul_comm, ← div_eq_mul_inverse, ← ofRat_one] at slope
  exact slope

/-- `log Φ`, by the chain rule: its slope is the operand's times `φ(x) / Φ(x)`,
read as `logNormalCdfSlope`. -/
@[trust_claim] theorem logNormalCdf {curve : selection.Carrier → selection.Carrier}
    {jet : selection.Carrier × selection.Carrier} (related : Related side (ty% ℝ) curve jet) :
    Related side (ty% ℝ) (fun step => base.logNormalCdf (curve step))
      (base.logNormalCdf jet.1, mul (logNormalCdfSlope jet.1) jet.2) := by
  refine ⟨congrArg base.logNormalCdf related.1, ?_⟩
  have slope : HasDerivativeOn side (fun step => Problib.Analysis.Gaussian.logCdf (curve step)) zero
      (mul (div (Problib.Analysis.Gaussian.density zero one (curve zero)).toReal
        (Problib.Analysis.Gaussian.cdf (curve zero))) jet.2) :=
    hasDerivativeOn_comp (Problib.Analysis.Gaussian.hasDerivative_logCdf _) related.2
  rw [related.1, ← logNormalCdfSlope_eq] at slope
  exact slope

/-- A unit-interval value is constant near zero, so its real has slope zero. -/
theorem interval_to_real {interval : selection.Carrier → UnitInterval} {dual : UnitInterval}
    (related : Related side (ty% 𝕀) interval dual) :
    Related side (ty% ℝ) (fun step => (interval step).val) (dual.val, selection.ofRat 0) :=
  ⟨congrArg Subtype.val related.2,
    (const_slope (interval zero).val).congr_near_zero
      (related.1.mono fun _ equal => (congrArg Subtype.val equal).symm)⟩

/-- A unit-interval value read as a weight is its real reading: constant near
zero, with slope zero. -/
@[trust_claim] theorem interval_to_nnreal {interval : selection.Carrier → UnitInterval} {dual : UnitInterval}
    (related : Related side (ty% 𝕀) interval dual) :
    Related side (ty% ℝ≥0) (fun step => base.intervalToNNReal (interval step))
      (dual.val, selection.ofRat 0) :=
  interval_to_real related

/-- An index constant near zero reads one entry near zero. -/
theorem tensor_index {shape : Shape} {element : Ty}
    {tensor : selection.Carrier → (ty% element^shape).denote base}
    {dualTensor : (dualTy (.tensor shape element)).denote base}
    {index : selection.Carrier → Shape.Index shape} {dualIndex : Shape.Index shape}
    (tensorRelated : Related side (ty% element^shape) tensor dualTensor)
    (indexRelated : Related side (ty% Fin shape) index dualIndex) :
    Related side element (fun step => tensor step (index step)) (dualTensor dualIndex) := by
  obtain ⟨constant, atZero⟩ := indexRelated
  subst atZero
  exact Related.congr_near element
    (constant.mono fun step equal => (congrArg (tensor step) equal).symm)
    (tensorRelated (index zero))

/-- A related step, initial value, and list fold to related values. -/
theorem foldr {element result : Ty}
    {combine : selection.Carrier → (ty% element → result → result).denote base}
    {dualCombine : (dualTy (.arrow element (.arrow result result))).denote base}
    {initial : selection.Carrier → result.denote base}
    {dualInitial : (dualTy result).denote base}
    (combineRelated : Related side (ty% element → result → result) combine dualCombine)
    (initialRelated : Related side result initial dualInitial) :
    {values : selection.Carrier → (ty% List element).denote base} →
    {dualValues : (dualTy (.list element)).denote base} →
    Related side (ty% List element) values dualValues →
      Related side result (fun step => List.foldr (combine step) (initial step) (values step))
        (List.foldr dualCombine dualInitial dualValues)
  | values, [], near =>
      Related.congr_near result
        ((show AgreeNear side values fun _ => [] from near).mono
          fun step (atStep : values step = []) => by
            show _ = List.foldr (combine step) (initial step) (values step)
            rw [atStep, List.foldr_nil])
        initialRelated
  | values, dualHead :: _, ⟨head, tail, near, headRelated, tailRelated⟩ =>
      Related.congr_near result
        (near.mono fun step (atStep : values step = head step :: tail step) => by
          show _ = List.foldr (combine step) (initial step) (values step)
          rw [atStep, List.foldr_cons])
        (combineRelated head dualHead headRelated _ _
          (foldr combineRelated initialRelated tailRelated))

end Related

/-! ### Reductions

A reduction's jet is computed on the real carrier. The nonnegative carrier
reads as a real in the dual world, its reductions are the real ones read
through the embedding (`toReal_nnrealReduce`), and its relation is the real
relation of the embedded curve by definition. A sum and a product fold their
entries with the rules for addition and multiplication. A maximum or a minimum
selects one entry near zero when a unique entry attains it at zero. -/

/-- A numeric value read as a real. -/
def realOf : {element : Ty} → Numeric element → element.denote base → selection.Carrier
  | _, .real, value => value
  | _, .nnreal, value => NNReal.toReal value

/-- The nonnegative comparison is the real comparison of the embedded values. -/
theorem nnrealLt_toReal (first second : NNReal) :
    base.nnrealLt first second = base.realLt (NNReal.toReal first) (NNReal.toReal second) :=
  Bool.eq_iff_iff.mpr ((nnreal_order.spec first second).trans (real_order.spec _ _).symm)

/-- A fold commutes with a map that carries one step to the other. -/
theorem foldr_map_step {ι α β : Type} (embed : α → β) {step : α → α → α}
    {other : β → β → β} (commutes : ∀ first second,
      embed (step first second) = other (embed first) (embed second))
    (values : ι → α) (initial : α) : (indices : List ι) →
    embed (indices.foldr (fun index total => step (values index) total) initial) =
      indices.foldr (fun index total => other (embed (values index)) total) (embed initial)
  | [] => rfl
  | index :: rest => by
      simp only [List.foldr_cons, commutes, foldr_map_step embed commutes values initial rest]

/-- A nonnegative reduction is the real reduction of the embedded entries. -/
@[trust_claim] theorem toReal_nnrealReduce {shape : Shape} (op : Reduction)
    (values : Shape.Index shape → NNReal) :
    NNReal.toReal (base.nnrealReduce op values) =
      base.realReduce op (fun index => NNReal.toReal (values index)) := by
  have maxStep : ∀ first second : NNReal,
      NNReal.toReal (bif base.nnrealLt first second then second else first) =
        bif base.realLt (NNReal.toReal first) (NNReal.toReal second)
          then NNReal.toReal second else NNReal.toReal first := fun first second => by
    rw [nnrealLt_toReal]
    cases base.realLt (NNReal.toReal first) (NNReal.toReal second) <;> rfl
  have minStep : ∀ first second : NNReal,
      NNReal.toReal (bif base.nnrealLt first second then first else second) =
        bif base.realLt (NNReal.toReal first) (NNReal.toReal second)
          then NNReal.toReal first else NNReal.toReal second := fun first second => by
    rw [nnrealLt_toReal]
    cases base.realLt (NNReal.toReal first) (NNReal.toReal second) <;> rfl
  cases op with
  | sum => exact foldr_map_step NNReal.toReal (fun _ _ => rfl) values _ _
  | prod => exact foldr_map_step NNReal.toReal (fun _ _ => rfl) values _ _
  | max =>
      simp only [Base.nnrealReduce, Base.realReduce, Reduction.apply]
      unfold Shape.foldFirst
      generalize Shape.enumerate shape = indices
      cases indices with
      | nil => rfl
      | cons first rest =>
          exact foldr_map_step
            (step := fun first second => bif base.nnrealLt first second then second else first)
            (other := fun first second => bif base.realLt first second then second else first)
            NNReal.toReal maxStep values _ rest
  | min =>
      simp only [Base.nnrealReduce, Base.realReduce, Reduction.apply]
      unfold Shape.foldFirst
      generalize Shape.enumerate shape = indices
      cases indices with
      | nil => rfl
      | cons first rest =>
          exact foldr_map_step
            (step := fun first second => bif base.nnrealLt first second then first else second)
            (other := fun first second => bif base.realLt first second then first else second)
            NNReal.toReal minStep values _ rest

section Select

variable {α ι : Type} (le : α → α → Prop) {step : α → α → α}

/-- A step that returns one of its arguments stays below a common bound. -/
theorem foldr_select_le (picks : ∀ first second, step first second = first ∨
      step first second = second)
    {values : ι → α} {bound : α} : (indices : List ι) → {initial : α} → le initial bound →
    (∀ index ∈ indices, le (values index) bound) →
      le (indices.foldr (fun index total => step (values index) total) initial) bound
  | [], _, initialLe, _ => initialLe
  | index :: rest, _, initialLe, below => by
      rw [List.foldr_cons]
      rcases picks (values index) (rest.foldr (fun index total => step (values index) total) _)
        with chosen | chosen <;> rw [chosen]
      · exact below index List.mem_cons_self
      · exact foldr_select_le picks rest initialLe fun other member =>
          below other (List.mem_cons_of_mem _ member)

/-- A step above both arguments stays above every entry and the seed. -/
theorem le_foldr_select (refl : ∀ value, le value value)
    (trans : ∀ {first second third}, le first second → le second third → le first third)
    (above : ∀ first second, le first (step first second) ∧ le second (step first second))
    {values : ι → α} : (indices : List ι) → (initial : α) →
    le initial (indices.foldr (fun index total => step (values index) total) initial) ∧
      ∀ index ∈ indices,
        le (values index) (indices.foldr (fun index total => step (values index) total) initial)
  | [], initial => ⟨refl initial, fun _ member => nomatch member⟩
  | index :: rest, initial => by
      obtain ⟨seed, entries⟩ := le_foldr_select refl trans above rest initial
      rw [List.foldr_cons]
      refine ⟨trans seed (above _ _).2, fun other member => ?_⟩
      rcases List.mem_cons.mp member with here | there
      · rw [here]
        exact (above _ _).1
      · exact trans (entries other there) (above _ _).2

/-- A fold seeded by the first entry, whose step picks an argument above both,
returns the entry every other entry lies below. -/
theorem foldFirst_select (refl : ∀ value, le value value)
    (trans : ∀ {first second third}, le first second → le second third → le first third)
    (antisymm : ∀ {first second}, le first second → le second first → first = second)
    (picks : ∀ first second, step first second = first ∨ step first second = second)
    (above : ∀ first second, le first (step first second) ∧ le second (step first second))
    {shape : Shape} (empty : α) {values : Shape.Index shape → α} (best : Shape.Index shape)
    (below : ∀ index, le (values index) (values best)) :
    Shape.foldFirst step empty values = values best := by
  have member := Shape.mem_enumerate shape best
  unfold Shape.foldFirst
  generalize Shape.enumerate shape = indices at member
  cases indices with
  | nil => exact nomatch member
  | cons first rest =>
      dsimp only
      obtain ⟨seed, entries⟩ := le_foldr_select le refl trans above rest (values first)
      refine antisymm (foldr_select_le le picks rest (below first)
        fun index _ => below index) ?_
      rcases List.mem_cons.mp member with here | there
      · rw [here]
        exact seed
      · exact entries best there

/-- A fold seeded by the first entry lies above every entry. -/
theorem le_foldFirst_select (refl : ∀ value, le value value)
    (trans : ∀ {first second third}, le first second → le second third → le first third)
    (above : ∀ first second, le first (step first second) ∧ le second (step first second))
    {shape : Shape} (empty : α) {values : Shape.Index shape → α} (index : Shape.Index shape) :
    le (values index) (Shape.foldFirst step empty values) := by
  have member := Shape.mem_enumerate shape index
  unfold Shape.foldFirst
  generalize Shape.enumerate shape = indices at member
  cases indices with
  | nil => exact nomatch member
  | cons first rest =>
      dsimp only
      obtain ⟨seed, entries⟩ := le_foldr_select le refl trans above rest (values first)
      rcases List.mem_cons.mp member with here | there
      · rw [here]
        exact seed
      · exact entries index there

end Select

/-- Where the real comparison fails, the reverse order holds. -/
theorem le_of_realLt_false {first second : selection.Carrier}
    (fails : base.realLt first second = false) : le second first := by
  rcases le_total second first with holds | reversed
  · exact holds
  · exact Classical.byContradiction fun missing =>
      Bool.false_ne_true (fails.symm.trans ((real_order.spec first second).mpr ⟨reversed, missing⟩))

/-- The real maximum step returns an argument. -/
theorem max_picks (first second : selection.Carrier) :
    (bif base.realLt first second then second else first) = first ∨
      (bif base.realLt first second then second else first) = second := by
  cases base.realLt first second
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The real maximum step lies above both arguments. -/
theorem max_above (first second : selection.Carrier) :
    le first (bif base.realLt first second then second else first) ∧
      le second (bif base.realLt first second then second else first) := by
  cases compared : base.realLt first second
  · exact ⟨le_refl first, le_of_realLt_false compared⟩
  · exact ⟨((real_order.spec first second).mp compared).1, le_refl second⟩

/-- The real minimum step returns an argument. -/
theorem min_picks (first second : selection.Carrier) :
    (bif base.realLt first second then first else second) = first ∨
      (bif base.realLt first second then first else second) = second := by
  cases base.realLt first second
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The real minimum step lies below both arguments. -/
theorem min_below (first second : selection.Carrier) :
    le (bif base.realLt first second then first else second) first ∧
      le (bif base.realLt first second then first else second) second := by
  cases compared : base.realLt first second
  · exact ⟨le_of_realLt_false compared, le_refl second⟩
  · exact ⟨le_refl first, ((real_order.spec first second).mp compared).1⟩

/-- The real maximum of a tensor is its entry above every other. -/
@[trust_claim] theorem realReduce_max_eq {shape : Shape} {values : Shape.Index shape → selection.Carrier}
    (best : Shape.Index shape) (below : ∀ index, le (values index) (values best)) :
    base.realReduce .max values = values best :=
  foldFirst_select le le_refl le_trans le_antisymm max_picks max_above _ best below

/-- The real minimum of a tensor is its entry below every other. -/
@[trust_claim] theorem realReduce_min_eq {shape : Shape} {values : Shape.Index shape → selection.Carrier}
    (best : Shape.Index shape) (above : ∀ index, le (values best) (values index)) :
    base.realReduce .min values = values best :=
  foldFirst_select (fun first second => le second first) le_refl
    (fun first second => le_trans second first)
    (fun first second => (le_antisymm first second).symm) min_picks
    (fun first second => min_below first second) _ best above

/-- The real maximum of a tensor lies above each entry. -/
theorem le_realReduce_max {shape : Shape} (values : Shape.Index shape → selection.Carrier)
    (index : Shape.Index shape) : le (values index) (base.realReduce .max values) :=
  le_foldFirst_select le le_refl le_trans max_above _ index

/-- The real minimum of a tensor lies below each entry. -/
theorem realReduce_min_le {shape : Shape} (values : Shape.Index shape → selection.Carrier)
    (index : Shape.Index shape) : le (base.realReduce .min values) (values index) :=
  le_foldFirst_select (fun first second => le second first) le_refl
    (fun first second => le_trans second first) (fun first second => min_below first second) _
    index

/-- A shape without indices enumerates none. -/
theorem enumerate_eq_nil {shape : Shape} (empty : Shape.Index shape → False) :
    Shape.enumerate shape = [] := by
  cases indices : Shape.enumerate shape with
  | nil => rfl
  | cons first _ => exact (empty first).elim

/-- A maximum or a minimum over a shape without indices is zero. -/
theorem realReduce_empty {shape : Shape} (empty : Shape.Index shape → False)
    (values : Shape.Index shape → selection.Carrier) :
    base.realReduce .max values = selection.ofRat 0 ∧
      base.realReduce .min values = selection.ofRat 0 := by
  simp only [Base.realReduce, Reduction.apply, Shape.foldFirst, enumerate_eq_nil empty]
  exact ⟨rfl, rfl⟩

/-- The pointwise fact a reduction's jet needs at the base environment. A sum
needs none. A product needs every entry nonzero, as a division needs its
denominator. A maximum or a minimum needs a unique entry attaining it, so the
same entry attains it near zero. A shape without indices needs nothing. -/
def ReduceAdmissible {shape : Shape} : Reduction → (Shape.Index shape → selection.Carrier) →
    Prop
  | .sum, _ => True
  | .prod, values => ∀ index, values index ≠ zero
  | .max, values => (Shape.Index shape → False) ∨
      ∃ best, ∀ index, index ≠ best → lt (values index) (values best)
  | .min, values => (Shape.Index shape → False) ∨
      ∃ best, ∀ index, index ≠ best → lt (values best) (values index)

/-- The jet `Body.reduce` computes from a tensor of jets. -/
noncomputable def reduceJet {shape : Shape} :
    Reduction → (Shape.Index shape → selection.Carrier × selection.Carrier) →
      selection.Carrier × selection.Carrier
  | .sum, jets =>
      (base.realReduce .sum fun index => (jets index).1,
        base.realReduce .sum fun index => (jets index).2)
  | .prod, jets =>
      (base.realReduce .prod fun index => (jets index).1,
        mul (base.realReduce .prod fun index => (jets index).1)
          (base.realReduce .sum fun index => div (jets index).2 (jets index).1))
  | .max, jets =>
      (base.realReduce .max fun index => (jets index).1,
        base.realReduce .max fun index =>
          match base.realLt (jets index).1 (base.realReduce .max fun index => (jets index).1) with
          | true => base.realReduce .min fun index => (jets index).2
          | false => (jets index).2)
  | .min, jets =>
      (base.realReduce .min fun index => (jets index).1,
        base.realReduce .min fun index =>
          match base.realLt (base.realReduce .min fun index => (jets index).1) (jets index).1 with
          | true => base.realReduce .max fun index => (jets index).2
          | false => (jets index).2)

/-- The jet body evaluates to `reduceJet`. -/
@[trust_claim] theorem reduce_eval {context : Ctx} {shape : Shape} (op : Reduction)
    (pure : Pure (Body.reduce (context := context) (shape := shape) op))
    (jets : Shape.Index shape → selection.Carrier × selection.Carrier)
    (environment : Env base context) :
    (Body.reduce op).eval base pure (jets, environment) = reduceJet op jets := by
  cases op with
  | sum => rfl
  | prod => rfl
  | max | min =>
      simp only [Body.reduce, Phrase.eval, Var.get, Base.reduce, reduceJet]
      congr 2
      funext index
      split <;> rename_i compared <;> simp only [compared]

/-- Finitely many facts that each hold on a ball around zero hold together on
one ball. -/
theorem near_all_balls {ι : Type} (fact : ι → selection.Carrier → Prop) : (indices : List ι) →
    (∀ index ∈ indices, ∃ radius : selection.Carrier, lt zero radius ∧
      ∀ step : selection.Carrier, lt (abs step) radius → fact index step) →
    ∃ radius : selection.Carrier, lt zero radius ∧
      ∀ step : selection.Carrier, lt (abs step) radius → ∀ index ∈ indices, fact index step
  | [], _ => ⟨one, one_positive, fun _ _ _ member => nomatch member⟩
  | index :: rest, near => by
      obtain ⟨headRadius, headPositive, headHolds⟩ := near index List.mem_cons_self
      obtain ⟨restRadius, restPositive, restHolds⟩ :=
        near_all_balls fact rest fun other member => near other (List.mem_cons_of_mem _ member)
      have both : ∀ radius, lt zero radius → le radius headRadius → le radius restRadius →
          ∃ radius : selection.Carrier, lt zero radius ∧ ∀ step : selection.Carrier,
            lt (abs step) radius → ∀ other ∈ index :: rest, fact other step :=
        fun radius positive belowHead belowRest => ⟨radius, positive, fun step small other member =>
          match List.mem_cons.mp member with
          | .inl here =>
              here ▸ headHolds step (lt_of_lt_of_le small belowHead)
          | .inr there =>
              restHolds step (lt_of_lt_of_le small belowRest) other there⟩
      rcases le_total headRadius restRadius with smaller | larger
      · exact both headRadius headPositive (le_refl _) smaller
      · exact both restRadius restPositive larger (le_refl _)

/-- Finitely many facts that each hold near zero at a side hold together
there. -/
theorem near_all {ι : Type} (fact : ι → selection.Carrier → Prop) (indices : List ι)
    (near : ∀ index ∈ indices, NearZeroOn side (fact index)) :
    NearZeroOn side fun step => ∀ index ∈ indices, fact index step :=
  near_all_balls (fun index step => fact index (side.along step)) indices near

namespace Related

variable {shape : Shape} {values : selection.Carrier → Shape.Index shape → selection.Carrier}
variable {jets : Shape.Index shape → selection.Carrier × selection.Carrier}

/-- A sum of related entries is related to the sum of their jets. -/
theorem real_fold_sum
    (related : ∀ index, Related side (ty% ℝ) (fun step => values step index) (jets index)) :
    (indices : List (Shape.Index shape)) →
    Related side (ty% ℝ)
      (fun step => indices.foldr (fun index total => add (values step index) total)
        (selection.ofRat 0))
      (indices.foldr (fun index total => add (jets index).1 total) (selection.ofRat 0),
        indices.foldr (fun index total => add (jets index).2 total) (selection.ofRat 0))
  | [] => ⟨rfl, const_slope (selection.ofRat 0)⟩
  | index :: rest => real_add (related index) (real_fold_sum related rest)

/-- A product of related nonzero entries is related to the product times the
sum of the relative tangents. -/
theorem real_fold_prod
    (related : ∀ index, Related side (ty% ℝ) (fun step => values step index) (jets index))
    (nonzero : ∀ index, (jets index).1 ≠ zero) : (indices : List (Shape.Index shape)) →
    Related side (ty% ℝ)
      (fun step => indices.foldr (fun index total => mul (values step index) total)
        (selection.ofRat 1))
      (indices.foldr (fun index total => mul (jets index).1 total) (selection.ofRat 1),
        mul (indices.foldr (fun index total => mul (jets index).1 total) (selection.ofRat 1))
          (indices.foldr (fun index total => add (div (jets index).2 (jets index).1) total)
            (selection.ofRat 0)))
  | [] => by
      refine ⟨rfl, ?_⟩
      have slope := const_slope (side := side) (selection.ofRat 1)
      show HasDerivativeOn side _ zero (mul (selection.ofRat 1) (selection.ofRat 0))
      rw [ofRat_zero, mul_zero]
      rw [ofRat_zero] at slope
      exact slope
  | index :: rest => by
      have step := real_mul (related index) (real_fold_prod related nonzero rest)
      refine ⟨step.1, ?_⟩
      have slope := step.2
      simp only [List.foldr_cons]
      have algebra : ∀ primal tangent product total : selection.Carrier, primal ≠ zero →
          add (mul tangent product) (mul primal (mul product total)) =
            mul (mul primal product) (add (div tangent primal) total) := by
        intro primal tangent product total nonzeroPrimal
        rw [mul_add, mul_assoc primal product total, mul_comm primal product,
          mul_assoc product primal, mul_div_cancel tangent nonzeroPrimal, mul_comm product tangent]
      rw [← algebra _ _ _ _ (nonzero index)]
      exact slope

/-- The jet of a reduction of related entries is related to the reduction, at
every admissible base. -/
@[trust_claim] theorem realReduce (op : Reduction)
    (related : ∀ index, Related side (ty% ℝ) (fun step => values step index) (jets index))
    (admits : ReduceAdmissible op (values zero)) :
    Related side (ty% ℝ) (fun step => base.realReduce op (values step)) (reduceJet op jets) := by
  have atZero : ∀ index, values zero index = (jets index).1 := fun index => (related index).1
  cases op with
  | sum => exact real_fold_sum related (Shape.enumerate shape)
  | prod =>
      exact real_fold_prod related (fun index => atZero index ▸ admits index)
        (Shape.enumerate shape)
  | max =>
      rcases admits with empty | ⟨best, above⟩
      · simp only [reduceJet, (realReduce_empty empty _).1]
        exact ⟨rfl, const_slope (selection.ofRat 0)⟩
      · have below : ∀ index, le (values zero index) (values zero best) := fun index => by
          by_cases same : index = best
          · rw [same]
            exact le_refl _
          · exact le_of_lt (above index same)
        have primal : base.realReduce .max (fun index => (jets index).1) = (jets best).1 :=
          realReduce_max_eq best fun index => atZero index ▸ atZero best ▸ below index
        have tangent : base.realReduce .max (fun index =>
            match base.realLt (jets index).1 (jets best).1 with
            | true => base.realReduce .min fun index => (jets index).2
            | false => (jets index).2) = (jets best).2 := by
          have atBest : base.realLt (jets best).1 (jets best).1 = false :=
            realLt_false (lt_irrefl _)
          refine (realReduce_max_eq best fun index => ?_).trans (by rw [atBest])
          rw [atBest]
          by_cases same : index = best
          · rw [same, atBest]
            exact le_refl _
          · have less : base.realLt (jets index).1 (jets best).1 = true :=
              realLt_true (atZero index ▸ atZero best ▸ above index same)
            rw [less]
            exact realReduce_min_le (fun index => (jets index).2) best
        have value : reduceJet .max jets = jets best := by
          simp only [reduceJet, primal, tangent]
        have near := near_all (side := side)
          (fun index step => le (values step index) (values step best))
          (Shape.enumerate shape) fun index _ => by
            by_cases same : index = best
            · exact NearZeroOn.of_forall fun _ => same ▸ le_refl _
            · exact (positive_near (hasDerivativeOn_sub (related best).2 (related index).2)
                (sub_positive_iff.mpr (above index same))).mono fun _ stays =>
                  le_of_lt (sub_positive_iff.mp stays)
        rw [value]
        exact Related.congr_near .real
          (near.mono fun step bound => (realReduce_max_eq best fun index =>
            bound index (Shape.mem_enumerate shape index)).symm)
          (related best)
  | min =>
      rcases admits with empty | ⟨best, below⟩
      · simp only [reduceJet, (realReduce_empty empty _).2]
        exact ⟨rfl, const_slope (selection.ofRat 0)⟩
      · have above : ∀ index, le (values zero best) (values zero index) := fun index => by
          by_cases same : index = best
          · rw [same]
            exact le_refl _
          · exact le_of_lt (below index same)
        have primal : base.realReduce .min (fun index => (jets index).1) = (jets best).1 :=
          realReduce_min_eq best fun index => atZero index ▸ atZero best ▸ above index
        have tangent : base.realReduce .min (fun index =>
            match base.realLt (jets best).1 (jets index).1 with
            | true => base.realReduce .max fun index => (jets index).2
            | false => (jets index).2) = (jets best).2 := by
          have atBest : base.realLt (jets best).1 (jets best).1 = false :=
            realLt_false (lt_irrefl _)
          refine (realReduce_min_eq best fun index => ?_).trans (by rw [atBest])
          rw [atBest]
          by_cases same : index = best
          · rw [same, atBest]
            exact le_refl _
          · have less : base.realLt (jets best).1 (jets index).1 = true :=
              realLt_true (atZero index ▸ atZero best ▸ below index same)
            rw [less]
            exact le_realReduce_max (fun index => (jets index).2) best
        have value : reduceJet .min jets = jets best := by
          simp only [reduceJet, primal, tangent]
        have near := near_all (side := side)
          (fun index step => le (values step best) (values step index))
          (Shape.enumerate shape) fun index _ => by
            by_cases same : index = best
            · exact NearZeroOn.of_forall fun _ => same ▸ le_refl _
            · exact (positive_near (hasDerivativeOn_sub (related index).2 (related best).2)
                (sub_positive_iff.mpr (below index same))).mono fun _ stays =>
                  le_of_lt (sub_positive_iff.mp stays)
        rw [value]
        exact Related.congr_near .real
          (near.mono fun step bound => (realReduce_min_eq best fun index =>
            bound index (Shape.mem_enumerate shape index)).symm)
          (related best)

end Related


/-! ### Cases of the value lemma

Each lemma is one case of the value lemma, stated on `Phrase.eval` of the
source constructor and of its dual, with the children's relations as
hypotheses in the form the recursion supplies them. The recursion only applies
them, so every unfolding of the transform and of evaluation happens in a small
declaration of its own. -/

/-- A value's curve along a curve of environments is related to its dual's
value at the dual environment. -/
abbrev ValueRelated (side : Side) {context : Ctx} {ty : Ty} (value : context ⊢ ty)
    (pure : Pure value)
    (curve : selection.Carrier → Env base context) (dual : Env base (dualCtx context)) :
    Prop :=
  Related side ty (fun step => value.eval base pure (curve step))
    ((dualValue value).eval base (dualValue_pure pure) dual)

/-- The clamp's body evaluates to `clampJet`. -/
theorem clamp_eval {context : Ctx} (pure : Pure (Body.clamp (context := context)))
    (jet : selection.Carrier × selection.Carrier) (environment : Env base context) :
    Body.clamp.eval base pure (jet, environment) = clampJet jet := by
  have literal : base.realLiteral 0 = selection.ofRat 0 := rfl
  simp only [Body.clamp, Phrase.eval, BinaryOp.eval, Var.get, literal]
  unfold clampJet
  cases base.realLt (selection.ofRat 0) jet.1 <;> cases base.realLt jet.1 (selection.ofRat 0) <;>
    cases base.realLt (selection.ofRat 0) jet.2 <;> rfl

/-- `log (1 + x)`'s body evaluates to `log1pJet`. -/
theorem log1p_eval {context : Ctx} (pure : Pure (Body.log1p (context := context)))
    (jet : selection.Carrier × selection.Carrier) (environment : Env base context) :
    Body.log1p.eval base pure (jet, environment) = log1pJet jet := by
  have zeroLiteral : base.realLiteral 0 = selection.ofRat 0 := rfl
  have oneLiteral : base.realLiteral 1 = selection.ofRat 1 := rfl
  have addition : ∀ left right, base.realAdd left right = add left right := fun _ _ => rfl
  have division : ∀ left right, base.realDiv left right = div left right := fun _ _ => rfl
  simp only [Body.log1p, Phrase.eval, UnaryOp.eval, BinaryOp.eval, Var.get, zeroLiteral,
    oneLiteral, addition, division]
  unfold log1pJet
  cases base.realLt (selection.ofRat 0) (add (selection.ofRat 1) jet.1) <;> rfl

/-- The arctangent's body evaluates to its chain rule. -/
theorem atan_eval {context : Ctx} (pure : Pure (Body.atan (context := context)))
    (jet : selection.Carrier × selection.Carrier) (environment : Env base context) :
    Body.atan.eval base pure (jet, environment) =
      (base.atan jet.1, div jet.2 (add (selection.ofRat 1) (mul jet.1 jet.1))) := by
  have oneLiteral : base.realLiteral 1 = selection.ofRat 1 := rfl
  have addition : ∀ left right, base.realAdd left right = add left right := fun _ _ => rfl
  have product : ∀ left right, base.realMul left right = mul left right := fun _ _ => rfl
  have division : ∀ left right, base.realDiv left right = div left right := fun _ _ => rfl
  simp only [Body.atan, Phrase.eval, UnaryOp.eval, BinaryOp.eval, Var.get, oneLiteral,
    addition, product, division]

/-- The body of `log Φ` evaluates to its chain rule. -/
theorem logNormalCdf_eval {context : Ctx} (pure : Pure (Body.logNormalCdf (context := context)))
    (jet : selection.Carrier × selection.Carrier) (environment : Env base context) :
    Body.logNormalCdf.eval base pure (jet, environment) =
      (base.logNormalCdf jet.1, mul (logNormalCdfSlope jet.1) jet.2) := by
  simp only [Body.logNormalCdf, Phrase.eval, UnaryOp.eval, BinaryOp.eval, NullaryOp.eval, Var.get]
  unfold logNormalCdfSlope
  rfl

/-- A fact the transform needs only at the two-sided reading, where the source
has a kink. At the right side the kink has a right derivative, and the dual
computes it, so nothing is needed. -/
def KinkFree : Side → Prop → Prop
  | .two, fact => fact
  | .right, _ => True

@[trust_claim] theorem KinkFree.imp {fact other : Prop} (implies : fact → other) :
    {side : Side} → KinkFree side fact → KinkFree side other
  | .two, holds => implies holds
  | .right, _ => True.intro

namespace Case

variable {context : Ctx} {curve : selection.Carrier → Env base context}
variable {dual : Env base (dualCtx context)}

theorem atomEq (left right : context ⊢ String) (pure : Pure (Phrase.atomEq left right))
    (leftRelated : ValueRelated side left (Pure.left pure) curve dual)
    (rightRelated : ValueRelated side right (Pure.right pure) curve dual) :
    ValueRelated side (Phrase.atomEq left right) pure curve dual :=
  ⟨LocallyConstant.combine (fun first second => (String.decEq first second).decide)
      leftRelated.1 rightRelated.1,
    congr (congrArg (fun first second => (String.decEq first second).decide)
      leftRelated.2) rightRelated.2⟩

theorem indexEq {shape : Shape} (left right : context ⊢ Ty.index shape)
    (pure : Pure (Phrase.indexEq left right))
    (leftRelated : ValueRelated side left (Pure.left pure) curve dual)
    (rightRelated : ValueRelated side right (Pure.right pure) curve dual) :
    ValueRelated side (Phrase.indexEq left right) pure curve dual :=
  ⟨LocallyConstant.combine (fun first second => Shape.indexEqual shape first second)
      leftRelated.1 rightRelated.1,
    congr (congrArg (fun first second => Shape.indexEqual shape first second)
      leftRelated.2) rightRelated.2⟩

/-- The checked result has only discrete leaves, so a locally constant
result curve relates to its value at zero through the selected sum arms. -/
@[trust_claim] theorem indexArith {n m : Nat} (op : IndexArith)
    (left : context ⊢ Ty.index [n]) (right : context ⊢ Ty.index [m])
    (pure : Pure (Phrase.indexArith op left right))
    (leftRelated : ValueRelated side left (Pure.left pure) curve dual)
    (rightRelated : ValueRelated side right (Pure.right pure) curve dual) :
    ValueRelated side (Phrase.indexArith op left right) pure curve dual := by
  let resultCurve := fun step => op.eval (left.eval base (Pure.left pure) (curve step))
    (right.eval base (Pure.right pure) (curve step))
  let resultDual := op.eval ((dualValue left).eval base (dualValue_pure (Pure.left pure)) dual)
    ((dualValue right).eval base (dualValue_pure (Pure.right pure)) dual)
  have constant : LocallyConstant side resultCurve :=
    LocallyConstant.combine (IndexArith.eval op) leftRelated.1 rightRelated.1
  have atZero : resultCurve zero = resultDual :=
    congr (congrArg (IndexArith.eval op) leftRelated.2) rightRelated.2
  have self : Related side (Checked n) (fun _ => resultDual) resultDual := by
    cases resultDual with
    | inl outside =>
        cases outside with
        | inl index =>
            exact ⟨fun _ => Sum.inl index, NearZeroOn.of_forall (fun _ => rfl),
              fun _ => index, NearZeroOn.of_forall (fun _ => rfl), LocallyConstant.const index, rfl⟩
        | inr index =>
            exact ⟨fun _ => Sum.inr index, NearZeroOn.of_forall (fun _ => rfl),
              fun _ => index, NearZeroOn.of_forall (fun _ => rfl), LocallyConstant.const index, rfl⟩
    | inr index =>
        exact ⟨fun _ => index, NearZeroOn.of_forall (fun _ => rfl),
          LocallyConstant.const index, rfl⟩
  exact Related.congr_near (Checked n)
    (constant.mono fun _ equal => atZero.symm.trans equal.symm) self

theorem app {argument result : Ty} (function : context ⊢ argument → result)
    (input : context ⊢ argument) (pure : Pure (Phrase.app function input))
    (functionRelated : ValueRelated side function (Pure.left pure) curve dual)
    (inputRelated : ValueRelated side input (Pure.right pure) curve dual) :
    ValueRelated side (Phrase.app function input) pure curve dual :=
  functionRelated _ _ inputRelated

theorem intervalLt (left right : context ⊢ 𝕀)
    (pure : Pure (Phrase.intervalLt left right))
    (leftRelated : ValueRelated side left (Pure.left pure) curve dual)
    (rightRelated : ValueRelated side right (Pure.right pure) curve dual) :
    ValueRelated side (Phrase.intervalLt left right) pure curve dual :=
  ⟨LocallyConstant.combine base.intervalLt leftRelated.1 rightRelated.1,
    congr (congrArg base.intervalLt leftRelated.2) rightRelated.2⟩

theorem realAdd (left right : context ⊢ ℝ) (pure : Pure (Phrase.realAdd left right))
    (leftRelated : ValueRelated side left (Pure.left pure) curve dual)
    (rightRelated : ValueRelated side right (Pure.right pure) curve dual) :
    ValueRelated side (Phrase.realAdd left right) pure curve dual := by
  simp only [ValueRelated, dualValue, dualPhrase, Body.add, Phrase.eval, Var.get]
  exact Related.real_add leftRelated rightRelated

theorem realMul (left right : context ⊢ ℝ) (pure : Pure (Phrase.realMul left right))
    (leftRelated : ValueRelated side left (Pure.left pure) curve dual)
    (rightRelated : ValueRelated side right (Pure.right pure) curve dual) :
    ValueRelated side (Phrase.realMul left right) pure curve dual := by
  simp only [ValueRelated, dualValue, dualPhrase, Body.mul, Phrase.eval, Var.get]
  exact Related.real_mul leftRelated rightRelated

theorem realSub (left right : context ⊢ ℝ) (pure : Pure (Phrase.realSub left right))
    (leftRelated : ValueRelated side left (Pure.left pure) curve dual)
    (rightRelated : ValueRelated side right (Pure.right pure) curve dual) :
    ValueRelated side (Phrase.realSub left right) pure curve dual := by
  simp only [ValueRelated, dualValue, dualPhrase, Body.sub, Phrase.eval, Var.get]
  exact Related.real_sub leftRelated rightRelated

theorem realDiv (left right : context ⊢ ℝ) (pure : Pure (Phrase.realDiv left right))
    (leftRelated : ValueRelated side left (Pure.left pure) curve dual)
    (rightRelated : ValueRelated side right (Pure.right pure) curve dual)
    (site : right.eval base (Pure.right pure) (curve zero) ≠ zero ∨
      LocallyConstant side fun step => right.eval base (Pure.right pure) (curve step)) :
    ValueRelated side (Phrase.realDiv left right) pure curve dual := by
  simp only [ValueRelated, dualValue, dualPhrase, Body.div, Phrase.eval, Var.get]
  by_cases vanishes : right.eval base (Pure.right pure) (curve zero) = zero
  · exact Related.real_div_vanishing
      (first := fun step => left.eval base (Pure.left pure) (curve step))
      (firstJet := (dualValue left).eval base (dualValue_pure (Pure.left pure)) dual) rightRelated
      (site.resolve_left fun nonzero => nonzero vanishes) vanishes
  · exact Related.real_div leftRelated rightRelated vanishes

theorem realLt (left right : context ⊢ ℝ) (pure : Pure (Phrase.realLt left right))
    (leftRelated : ValueRelated side left (Pure.left pure) curve dual)
    (rightRelated : ValueRelated side right (Pure.right pure) curve dual)
    (site : left.eval base (Pure.left pure) (curve zero) ≠
        right.eval base (Pure.right pure) (curve zero) ∨
      LocallyConstant side fun step => base.realLt (left.eval base (Pure.left pure) (curve step))
        (right.eval base (Pure.right pure) (curve step))) :
    ValueRelated side (Phrase.realLt left right) pure curve dual :=
  site.elim (Related.realLt leftRelated rightRelated)
    fun constant => ⟨constant, congr (congrArg base.realLt leftRelated.1) rightRelated.1⟩

theorem nnrealAdd (left right : context ⊢ ℝ≥0) (pure : Pure (Phrase.nnrealAdd left right))
    (leftRelated : ValueRelated side left (Pure.left pure) curve dual)
    (rightRelated : ValueRelated side right (Pure.right pure) curve dual) :
    ValueRelated side (Phrase.nnrealAdd left right) pure curve dual := by
  simp only [ValueRelated, dualValue, dualPhrase, Body.add, Phrase.eval, Var.get]
  exact Related.nnreal_add leftRelated rightRelated

theorem nnrealMul (left right : context ⊢ ℝ≥0) (pure : Pure (Phrase.nnrealMul left right))
    (leftRelated : ValueRelated side left (Pure.left pure) curve dual)
    (rightRelated : ValueRelated side right (Pure.right pure) curve dual) :
    ValueRelated side (Phrase.nnrealMul left right) pure curve dual := by
  simp only [ValueRelated, dualValue, dualPhrase, Body.mul, Phrase.eval, Var.get]
  exact Related.nnreal_mul leftRelated rightRelated

@[trust_claim] theorem positiveAdd (left right : context ⊢ ℝ>0)
    (pure : Pure (Phrase.positiveAdd left right))
    (leftRelated : ValueRelated side left (Pure.left pure) curve dual)
    (rightRelated : ValueRelated side right (Pure.right pure) curve dual) :
    ValueRelated side (Phrase.positiveAdd left right) pure curve dual := by
  simp only [ValueRelated, dualValue, dualPhrase, Body.positiveAdd, Phrase.eval, Var.get]
  exact Related.positiveAdd leftRelated rightRelated

@[trust_claim] theorem positiveAddNNReal (left : context ⊢ ℝ>0) (right : context ⊢ ℝ≥0)
    (pure : Pure (Phrase.positiveAddNNReal left right))
    (leftRelated : ValueRelated side left (Pure.left pure) curve dual)
    (rightRelated : ValueRelated side right (Pure.right pure) curve dual) :
    ValueRelated side (Phrase.positiveAddNNReal left right) pure curve dual := by
  simp only [ValueRelated, dualValue, dualPhrase, Body.positiveAddNNReal, Phrase.eval, Var.get]
  exact Related.positiveAddNNReal leftRelated rightRelated

@[trust_claim] theorem positiveMul (left right : context ⊢ ℝ>0)
    (pure : Pure (Phrase.positiveMul left right))
    (leftRelated : ValueRelated side left (Pure.left pure) curve dual)
    (rightRelated : ValueRelated side right (Pure.right pure) curve dual) :
    ValueRelated side (Phrase.positiveMul left right) pure curve dual := by
  simp only [ValueRelated, dualValue, dualPhrase, Body.positiveMul, Phrase.eval, Var.get]
  exact Related.positiveMul leftRelated rightRelated

@[trust_claim] theorem positiveDiv (left right : context ⊢ ℝ>0)
    (pure : Pure (Phrase.positiveDiv left right))
    (leftRelated : ValueRelated side left (Pure.left pure) curve dual)
    (rightRelated : ValueRelated side right (Pure.right pure) curve dual) :
    ValueRelated side (Phrase.positiveDiv left right) pure curve dual := by
  simp only [ValueRelated, dualValue, dualPhrase, Body.positiveDiv, Phrase.eval, Var.get]
  exact Related.positiveDiv leftRelated rightRelated

@[trust_claim] theorem realDivPositive (left : context ⊢ ℝ) (right : context ⊢ ℝ>0)
    (pure : Pure (Phrase.realDivPositive left right))
    (leftRelated : ValueRelated side left (Pure.left pure) curve dual)
    (rightRelated : ValueRelated side right (Pure.right pure) curve dual) :
    ValueRelated side (Phrase.realDivPositive left right) pure curve dual := by
  simp only [ValueRelated, dualValue, dualPhrase, Body.realDivPositive, Phrase.eval, Var.get]
  exact Related.realDivPositive leftRelated rightRelated

@[trust_claim] theorem positiveSqrt (child : context ⊢ ℝ>0) (pure : Pure (Phrase.positiveSqrt child))
    (childRelated : ValueRelated side child pure curve dual) :
    ValueRelated side (Phrase.positiveSqrt child) pure curve dual := by
  simp only [ValueRelated, dualValue, dualPhrase, UnaryOp.dual, unary, Body.positiveSqrt,
    Phrase.eval, Var.get]
  exact Related.positiveSqrt childRelated

@[trust_claim] theorem expPositive (child : context ⊢ ℝ) (pure : Pure (Phrase.expPositive child))
    (childRelated : ValueRelated side child pure curve dual) :
    ValueRelated side (Phrase.expPositive child) pure curve dual := by
  simp only [ValueRelated, dualValue, dualPhrase, UnaryOp.dual, unary, Body.expPositive,
    Phrase.eval, Var.get]
  exact Related.expPositive childRelated

@[trust_claim] theorem logPositive (child : context ⊢ ℝ>0) (pure : Pure (Phrase.logPositive child))
    (childRelated : ValueRelated side child pure curve dual) :
    ValueRelated side (Phrase.logPositive child) pure curve dual := by
  simp only [ValueRelated, dualValue, dualPhrase, UnaryOp.dual, unary, Phrase.eval, Var.get]
  exact Related.logPositive childRelated

/-- `log (1 + x)` is exact where `1 + x` is nonzero at either side, and needs
`1 + x` steady at a tie. -/
@[trust_claim] theorem log1p (child : context ⊢ ℝ) (pure : Pure (Phrase.log1p child))
    (childRelated : ValueRelated side child pure curve dual)
    (site : add (selection.ofRat 1) (child.eval base pure (curve zero)) ≠ zero ∨
      LocallyConstant side fun step => add (selection.ofRat 1) (child.eval base pure (curve step))) :
    ValueRelated side (Phrase.log1p child) pure curve dual := by
  simp only [ValueRelated, dualValue, dualPhrase, Phrase.eval, log1p_eval]
  exact Related.log1p childRelated site

@[trust_claim] theorem sin (child : context ⊢ ℝ) (pure : Pure (Phrase.sin child))
    (childRelated : ValueRelated side child pure curve dual) :
    ValueRelated side (Phrase.sin child) pure curve dual := by
  simp only [ValueRelated, dualValue, dualPhrase, UnaryOp.dual, unary, Body.sin,
    Phrase.eval, Var.get]
  exact Related.sin childRelated

@[trust_claim] theorem cos (child : context ⊢ ℝ) (pure : Pure (Phrase.cos child))
    (childRelated : ValueRelated side child pure curve dual) :
    ValueRelated side (Phrase.cos child) pure curve dual := by
  simp only [ValueRelated, dualValue, dualPhrase, UnaryOp.dual, unary, Body.cos,
    Phrase.eval, Var.get]
  exact Related.cos childRelated

@[trust_claim] theorem atan (child : context ⊢ ℝ) (pure : Pure (Phrase.atan child))
    (childRelated : ValueRelated side child pure curve dual) :
    ValueRelated side (Phrase.atan child) pure curve dual := by
  simp only [ValueRelated, dualValue, dualPhrase, Phrase.eval, atan_eval]
  exact Related.atan childRelated

@[trust_claim] theorem logNormalCdf (child : context ⊢ ℝ) (pure : Pure (Phrase.logNormalCdf child))
    (childRelated : ValueRelated side child pure curve dual) :
    ValueRelated side (Phrase.logNormalCdf child) pure curve dual := by
  simp only [ValueRelated, dualValue, dualPhrase, Phrase.eval, logNormalCdf_eval]
  exact Related.logNormalCdf childRelated

theorem intervalToReal (child : context ⊢ 𝕀)
    (pure : Pure (Phrase.intervalToReal child))
    (childRelated : ValueRelated side child pure curve dual) :
    ValueRelated side (Phrase.intervalToReal child) pure curve dual :=
  Related.interval_to_real childRelated

@[trust_claim] theorem intervalToNNReal (child : context ⊢ 𝕀)
    (pure : Pure (Phrase.intervalToNNReal child))
    (childRelated : ValueRelated side child pure curve dual) :
    ValueRelated side (Phrase.intervalToNNReal child) pure curve dual :=
  Related.interval_to_nnreal childRelated

theorem nnrealToReal (child : context ⊢ ℝ≥0) (pure : Pure (Phrase.nnrealToReal child))
    (childRelated : ValueRelated side child pure curve dual) :
    ValueRelated side (Phrase.nnrealToReal child) pure curve dual :=
  Related.nnreal_to_real childRelated

@[trust_claim] theorem positiveToReal (child : context ⊢ ℝ>0)
    (pure : Pure (Phrase.positiveToReal child))
    (childRelated : ValueRelated side child pure curve dual) :
    ValueRelated side (Phrase.positiveToReal child) pure curve dual := by
  simp only [ValueRelated, dualValue, dualPhrase, UnaryOp.dual, unary, Body.includePositive,
    Phrase.eval, Var.get]
  exact Related.positiveToReal_eval childRelated

@[trust_claim] theorem positiveToNNReal (child : context ⊢ ℝ>0)
    (pure : Pure (Phrase.positiveToNNReal child))
    (childRelated : ValueRelated side child pure curve dual) :
    ValueRelated side (Phrase.positiveToNNReal child) pure curve dual := by
  simp only [ValueRelated, dualValue, dualPhrase, UnaryOp.dual, unary, Body.includePositive,
    Phrase.eval, Var.get]
  exact Related.positiveToNNReal_eval childRelated

theorem realNeg (child : context ⊢ ℝ) (pure : Pure (Phrase.realNeg child))
    (childRelated : ValueRelated side child pure curve dual) :
    ValueRelated side (Phrase.realNeg child) pure curve dual := by
  simp only [ValueRelated, dualValue, dualPhrase, Body.neg, Phrase.eval, Var.get]
  exact Related.real_neg childRelated

/-- The clamp is exact away from a tie at either side. At a tie the right
side reads its kink, and the two sides need the argument steady there. -/
theorem toNNReal (child : context ⊢ ℝ) (pure : Pure (Phrase.toNNReal child))
    (childRelated : ValueRelated side child pure curve dual)
    (site : KinkFree side (child.eval base pure (curve zero) ≠ zero ∨
      LocallyConstant side fun step => child.eval base pure (curve step))) :
    ValueRelated side (Phrase.toNNReal child) pure curve dual := by
  simp only [ValueRelated, dualValue, dualPhrase, Phrase.eval, clamp_eval]
  by_cases vanishes : child.eval base pure (curve zero) = zero
  · cases side with
    | two =>
        exact Related.to_nnreal_vanishing childRelated
          (site.resolve_left fun nonzero => nonzero vanishes) vanishes
    | right => exact Related.to_nnreal_tie childRelated vanishes
  · exact Related.to_nnreal childRelated vanishes

@[trust_claim] theorem toPositive (child : context ⊢ ℝ) (pure : Pure (Phrase.toPositive child))
    (childRelated : ValueRelated side child pure curve dual)
    (site : child.eval base pure (curve zero) ≠ zero ∨
      LocallyConstant side fun step => child.eval base pure (curve step)) :
    ValueRelated side (Phrase.toPositive child) pure curve dual := by
  have related := Related.toPositive childRelated site
  simp only [ValueRelated, dualValue, dualPhrase, UnaryOp.dual, unary, Body.toPositive,
    Phrase.eval, Var.get]
  split <;> rename_i answered <;> simp only [guardJet, dualValue, answered] at related <;>
    exact related

theorem tensorIndex {shape : Shape} {element : Ty} (tensor : context ⊢ element^shape)
    (index : context ⊢ Fin shape) (pure : Pure (Phrase.tensorIndex tensor index))
    (tensorRelated : ValueRelated side tensor (Pure.left pure) curve dual)
    (indexRelated : ValueRelated side index (Pure.right pure) curve dual) :
    ValueRelated side (Phrase.tensorIndex tensor index) pure curve dual :=
  Related.tensor_index tensorRelated indexRelated

theorem listFold {element result : Ty} (step : context ⊢ element → result → result)
    (initial : context ⊢ result) (values : context ⊢ List element)
    (pure : Pure (Phrase.listFold step initial values))
    (stepRelated : ValueRelated side step (Pure.left pure) curve dual)
    (initialRelated : ValueRelated side initial (Pure.left (Pure.right pure)) curve dual)
    (valuesRelated : ValueRelated side values (Pure.right (Pure.right pure)) curve dual) :
    ValueRelated side (Phrase.listFold step initial values) pure curve dual :=
  Related.foldr stepRelated initialRelated valuesRelated

/-- A condition constant near zero selects one branch near zero. -/
theorem ite {result : Ty} (condition : context ⊢ 𝔹) (left right : context ⊢ result)
    (pure : Pure (Phrase.ite condition left right))
    (conditionRelated : Related side (ty% 𝔹)
      (fun step => condition.eval base (Pure.left pure) (curve step))
      ((dualValue condition).eval base (dualValue_pure (Pure.left pure)) dual))
    (trueRelated : condition.eval base (Pure.left pure) (curve zero) = true →
      Related side result (fun step => left.eval base (Pure.left (Pure.right pure)) (curve step))
        ((dualValue left).eval base (dualValue_pure (Pure.left (Pure.right pure))) dual))
    (falseRelated : condition.eval base (Pure.left pure) (curve zero) = false →
      Related side result (fun step => right.eval base (Pure.right (Pure.right pure)) (curve step))
        ((dualValue right).eval base (dualValue_pure (Pure.right (Pure.right pure))) dual)) :
    Related side result (fun step => (Phrase.ite condition left right).eval base pure (curve step))
      ((dualValue (Phrase.ite condition left right)).eval base (dualValue_pure pure) dual) := by
  obtain ⟨⟨radius, positive, constant⟩, atZero⟩ := conditionRelated
  simp only [dualValue] at atZero trueRelated falseRelated
  simp only [dualValue, dualPhrase, Phrase.eval]
  rw [← atZero]
  cases value : condition.eval base (Pure.left pure) (curve zero) with
  | true =>
      refine Related.congr_near result ⟨radius, positive, fun step small => ?_⟩
        (trueRelated value)
      have atStep : condition.eval base (Pure.left pure) (curve (side.along step)) = true :=
        (constant step small).trans value
      simp only [atStep]
  | false =>
      refine Related.congr_near result ⟨radius, positive, fun step small => ?_⟩
        (falseRelated value)
      have atStep : condition.eval base (Pure.left pure) (curve (side.along step)) = false :=
        (constant step small).trans value
      simp only [atStep]

/-- A scrutinee that stays in one branch near zero selects that branch. -/
theorem valueSumCases {left right result : Ty} (scrutinee : context ⊢ left ⊕ right)
    (onLeft : (context, left) ⊢ result) (onRight : (context, right) ⊢ result)
    (pure : Pure (Phrase.valueSumCases scrutinee onLeft onRight))
    (scrutineeRelated : Related side (ty% left ⊕ right)
      (fun step => scrutinee.eval base (Pure.left pure) (curve step))
      ((dualValue scrutinee).eval base (dualValue_pure (Pure.left pure)) dual))
    (leftRelated : ∀ (branch : selection.Carrier → left.denote base)
      (value : (dualTy left).denote base), Related side left branch value →
        scrutinee.eval base (Pure.left pure) (curve zero) = Sum.inl (branch zero) →
          Related side result
            (fun step => onLeft.eval base (Pure.left (Pure.right pure)) (branch step, curve step))
            ((dualValue onLeft).eval base (dualValue_pure (Pure.left (Pure.right pure)))
              (value, dual)))
    (rightRelated : ∀ (branch : selection.Carrier → right.denote base)
      (value : (dualTy right).denote base), Related side right branch value →
        scrutinee.eval base (Pure.left pure) (curve zero) = Sum.inr (branch zero) →
          Related side result
            (fun step => onRight.eval base (Pure.right (Pure.right pure)) (branch step, curve step))
            ((dualValue onRight).eval base (dualValue_pure (Pure.right (Pure.right pure)))
              (value, dual))) :
    Related side result
      (fun step => (Phrase.valueSumCases scrutinee onLeft onRight).eval base pure (curve step))
      ((dualValue (Phrase.valueSumCases scrutinee onLeft onRight)).eval base
        (dualValue_pure pure) dual) := by
  simp only [dualValue] at scrutineeRelated leftRelated rightRelated
  simp only [dualValue, dualPhrase, Phrase.eval]
  revert scrutineeRelated
  cases (dualPhrase scrutinee).eval base (dualValue_pure (Pure.left pure)) dual with
  | inl value =>
      rintro ⟨branch, near, branchRelated⟩
      have atZero := near.at_zero
      obtain ⟨radius, positive, equal⟩ := near
      refine Related.congr_near result ⟨radius, positive, fun step small => ?_⟩
        (leftRelated branch value branchRelated atZero)
      have atStep : scrutinee.eval base (Pure.left pure) (curve (side.along step)) =
          Sum.inl (branch (side.along step)) :=
        equal step small
      simp only [atStep]
  | inr value =>
      rintro ⟨branch, near, branchRelated⟩
      have atZero := near.at_zero
      obtain ⟨radius, positive, equal⟩ := near
      refine Related.congr_near result ⟨radius, positive, fun step small => ?_⟩
        (rightRelated branch value branchRelated atZero)
      have atStep : scrutinee.eval base (Pure.left pure) (curve (side.along step)) =
          Sum.inr (branch (side.along step)) :=
        equal step small
      simp only [atStep]

/-- A list keeps its shape near zero, so its view keeps its branch. -/
theorem listView {element : Ty} (child : context ⊢ List element)
    (pure : Pure (Phrase.listView child))
    (childRelated : Related side (ty% List element) (fun step => child.eval base pure (curve step))
      ((dualValue child).eval base (dualValue_pure pure) dual)) :
    Related side (ty% Option (element × List element))
      (fun step => (Phrase.listView child).eval base pure (curve step))
      ((dualValue (Phrase.listView child)).eval base (dualValue_pure pure) dual) := by
  simp only [dualValue] at childRelated
  simp only [dualValue, dualPhrase, Phrase.eval]
  revert childRelated
  cases (dualPhrase child).eval base (dualValue_pure pure) dual with
  | nil =>
      rintro ⟨radius, positive, equal⟩
      refine ⟨fun _ => (), ⟨radius, positive, fun step small => ?_⟩, LocallyConstant.const (), rfl⟩
      have atStep : child.eval base pure (curve (side.along step)) = [] := equal step small
      simp only [atStep]
  | cons _ _ =>
      rintro ⟨head, tail, ⟨radius, positive, equal⟩, headRelated, tailRelated⟩
      refine ⟨fun step => (head step, tail step), ⟨radius, positive, fun step small => ?_⟩,
        headRelated, tailRelated⟩
      have atStep : child.eval base pure (curve (side.along step)) =
          head (side.along step) :: tail (side.along step) :=
        equal step small
      simp only [atStep]

/-- A real reduction of related entries is related to its jet, where admissible. -/
theorem reduce_real {shape : Shape} (op : Reduction) (tensor : context ⊢ ℝ^shape)
    (pure : Pure (Phrase.reduce op .real tensor))
    (tensorRelated : Related side (ty% ℝ^shape)
      (fun step => tensor.eval base pure (curve step))
      ((dualValue tensor).eval base (dualValue_pure pure) dual))
    (admits : ReduceAdmissible op fun index => tensor.eval base pure (curve zero) index) :
    Related side (ty% ℝ) (fun step => (Phrase.reduce op .real tensor).eval base pure (curve step))
      ((dualValue (Phrase.reduce op .real tensor)).eval base (dualValue_pure pure) dual) := by
  have jet : (dualValue (Phrase.reduce op .real tensor)).eval base (dualValue_pure pure) dual =
      reduceJet op ((dualValue tensor).eval base (dualValue_pure pure) dual) :=
    reduce_eval op _ _ dual
  rw [jet]
  exact Related.realReduce op tensorRelated admits

/-- A nonnegative reduction of related entries is related to its jet, where
admissible, through the real reduction of the embedded entries. -/
theorem reduce_nnreal {shape : Shape} (op : Reduction)
    (tensor : context ⊢ ℝ≥0^shape) (pure : Pure (Phrase.reduce op .nnreal tensor))
    (tensorRelated : Related side (ty% ℝ≥0^shape)
      (fun step => tensor.eval base pure (curve step))
      ((dualValue tensor).eval base (dualValue_pure pure) dual))
    (admits : ReduceAdmissible op fun index =>
      NNReal.toReal (tensor.eval base pure (curve zero) index)) :
    Related side (ty% ℝ≥0)
      (fun step => (Phrase.reduce op .nnreal tensor).eval base pure (curve step))
      ((dualValue (Phrase.reduce op .nnreal tensor)).eval base (dualValue_pure pure) dual) := by
  have jet : (dualValue (Phrase.reduce op .nnreal tensor)).eval base (dualValue_pure pure) dual =
      reduceJet op ((dualValue tensor).eval base (dualValue_pure pure) dual) :=
    reduce_eval op _ _ dual
  have embedded : (fun step => NNReal.toReal
        ((Phrase.reduce op .nnreal tensor).eval base pure (curve step))) =
      fun step => base.realReduce op fun index =>
        NNReal.toReal (tensor.eval base pure (curve step) index) :=
    funext fun step => toReal_nnrealReduce op _
  show Related side .real (fun step => NNReal.toReal
    ((Phrase.reduce op .nnreal tensor).eval base pure (curve step))) _
  rw [jet, embedded]
  exact Related.realReduce
    (values := fun step index => NNReal.toReal (tensor.eval base pure (curve step) index))
    op tensorRelated admits

end Case

/-! ### The value lemma -/

/-- What a unary row asks at a side, given `operand`, the facts its operand
needs, and `value`, the operand's reading. The clamp needs a nonzero or `Steady`
argument only at the two-sided reading, as its `KinkFree` fact. The guard
needs a nonzero or `Steady` argument at both readings, since its branch jumps at
zero from either side. The floor needs an argument that is no positive
natural, or a `Steady` floor, since it jumps at each. `log Γ` is outside ADEV:
its dual carries no tangent, so it asks for a `Steady` reading, which a moving
operand does not give. `log (1 + x)` needs `1 + x` nonzero or `Steady`, since
the row is zero where `1 + x` is not positive. Φ is a probability, whose dual
carries no tangent either, so it asks for a `Steady` reading as `log Γ` does;
`log Φ` carries Φ's slope. Every other row asks nothing of its own. -/
def UnaryOp.Admissible (side : Side) {context : Ctx} :
    {argument result : Ty} → UnaryOp argument result → Prop →
      (Env base context → argument.denote base) → Env base context → Prop
  | _, _, .natToReal, operand, _, _ => operand
  | _, _, .natFloor, operand, value, environment =>
      operand ∧ ((∀ n : Nat, value environment ≠ base.natToReal (n + 1)) ∨
        Steady side (fun input => base.natFloor (value input)) environment)
  | _, _, .intervalToReal, operand, _, _ => operand
  | _, _, .toNNReal, operand, value, environment =>
      operand ∧ KinkFree side (value environment ≠ zero ∨ Steady side value environment)
  | _, _, .nnrealToReal, operand, _, _ => operand
  | _, _, .positiveToReal, operand, _, _ => operand
  | _, _, .positiveToNNReal, operand, _, _ => operand
  | _, _, .intervalToNNReal, operand, _, _ => operand
  | _, _, .realNeg, operand, _, _ => operand
  | _, _, .positiveSqrt, operand, _, _ => operand
  | _, _, .expPositive, operand, _, _ => operand
  | _, _, .logPositive, operand, _, _ => operand
  | _, _, .lgamma, operand, value, environment =>
      operand ∧ Steady side (fun input => base.lgamma (value input)) environment
  | _, _, .sin, operand, _, _ => operand
  | _, _, .cos, operand, _, _ => operand
  | _, _, .atan, operand, _, _ => operand
  | _, _, .normalCdf, operand, value, environment =>
      operand ∧ Steady side (fun input => base.normalCdf (value input)) environment
  | _, _, .logNormalCdf, operand, _, _ => operand
  | _, _, .log1p, operand, value, environment =>
      operand ∧ (add (selection.ofRat 1) (value environment) ≠ zero ∨
        Steady side (fun input => add (selection.ofRat 1) (value input)) environment)
  | _, _, .toPositive, operand, value, environment =>
      operand ∧ (value environment ≠ zero ∨ Steady side value environment)

/-- What a binary row asks at a side, given the facts its operands need and
their readings. A division needs a nonzero denominator and a real comparison
distinct operands, or else the denominator or the comparison `Steady` there.
Every other row asks nothing of its own. -/
def BinaryOp.Admissible (side : Side) {context : Ctx} :
    {left right result : Ty} → BinaryOp left right result → Prop → Prop →
      (Env base context → left.denote base) → (Env base context → right.denote base) →
        Env base context → Prop
  | _, _, _, .intervalLt, first, second, _, _, _ => first ∧ second
  | _, _, _, .realAdd, first, second, _, _, _ => first ∧ second
  | _, _, _, .realMul, first, second, _, _, _ => first ∧ second
  | _, _, _, .realSub, first, second, _, _, _ => first ∧ second
  | _, _, _, .realDiv, first, second, _, divisor, environment =>
      first ∧ second ∧ (divisor environment ≠ zero ∨ Steady side divisor environment)
  | _, _, _, .realLt, first, second, leftValue, rightValue, environment =>
      first ∧ second ∧
        (leftValue environment ≠ rightValue environment ∨
          Steady side (fun input => base.realLt (leftValue input) (rightValue input))
            environment)
  | _, _, _, .nnrealAdd, first, second, _, _, _ => first ∧ second
  | _, _, _, .nnrealMul, first, second, _, _, _ => first ∧ second
  | _, _, _, .positiveAdd, first, second, _, _, _ => first ∧ second
  | _, _, _, .positiveAddNNReal, first, second, _, _, _ => first ∧ second
  | _, _, _, .positiveMul, first, second, _, _, _ => first ∧ second
  | _, _, _, .positiveDiv, first, second, _, _, _ => first ∧ second
  | _, _, _, .realDivPositive, first, second, _, _, _ => first ∧ second
  | _, _, _, .natEq, first, second, _, _, _ => first ∧ second
  | _, _, _, .natAdd, first, second, _, _, _ => first ∧ second
  | _, _, _, .natSub, first, second, _, _, _ => first ∧ second
  | _, _, _, .natLt, first, second, _, _, _ => first ∧ second

/-- The value lemma at a unary row, from its operand's, by the row's case
lemma. -/
theorem UnaryOp.dual_related {context : Ctx} {curve : selection.Carrier → Env base context}
    {dual : Env base (dualCtx context)} {argument result : Ty} (op : UnaryOp argument result)
    (child : context ⊢ argument) (pure : Pure (Phrase.unary op child))
    (related : EnvRelated side context curve dual) {operand : Prop}
    (childRelated : operand → ValueRelated side child pure curve dual)
    (admits : UnaryOp.Admissible side op operand (child.eval base pure) (curve zero)) :
    ValueRelated side (Phrase.unary op child) pure curve dual := by
  cases op with
  | natToReal =>
      have childRelated := childRelated admits
      exact ⟨congrArg base.natToReal childRelated.2,
        (const_slope (base.natToReal (child.eval base pure (curve zero)))).congr_near_zero
          (childRelated.1.mono fun _ equal => (congrArg base.natToReal equal).symm)⟩
  | natFloor =>
      have childRelated := childRelated admits.1
      exact admits.2.elim (Related.natFloor childRelated) fun steady =>
        ⟨steady curve dual related rfl, congrArg base.natFloor childRelated.1⟩
  | intervalToReal => exact Case.intervalToReal child pure (childRelated admits)
  | toNNReal =>
      exact Case.toNNReal child pure (childRelated admits.1)
        (admits.2.imp fun site => site.imp id fun steady => steady curve dual related rfl)
  | nnrealToReal => exact Case.nnrealToReal child pure (childRelated admits)
  | positiveToReal => exact Case.positiveToReal child pure (childRelated admits)
  | positiveToNNReal => exact Case.positiveToNNReal child pure (childRelated admits)
  | intervalToNNReal => exact Case.intervalToNNReal child pure (childRelated admits)
  | realNeg => exact Case.realNeg child pure (childRelated admits)
  | positiveSqrt => exact Case.positiveSqrt child pure (childRelated admits)
  | expPositive => exact Case.expPositive child pure (childRelated admits)
  | logPositive => exact Case.logPositive child pure (childRelated admits)
  | lgamma =>
      have childRelated := childRelated admits.1
      exact ⟨congrArg base.lgamma childRelated.1,
        (const_slope (base.lgamma (child.eval base pure (curve zero)))).congr_near_zero
          ((admits.2 curve dual related rfl).mono fun _ equal => equal.symm)⟩
  | sin => exact Case.sin child pure (childRelated admits)
  | cos => exact Case.cos child pure (childRelated admits)
  | atan => exact Case.atan child pure (childRelated admits)
  | normalCdf =>
      have childRelated := childRelated admits.1
      exact ⟨admits.2 curve dual related rfl, congrArg base.normalCdf childRelated.1⟩
  | logNormalCdf => exact Case.logNormalCdf child pure (childRelated admits)
  | log1p =>
      exact Case.log1p child pure (childRelated admits.1)
        (admits.2.imp id fun steady => steady curve dual related rfl)
  | toPositive =>
      exact Case.toPositive child pure (childRelated admits.1)
        (admits.2.imp id fun steady => steady curve dual related rfl)

/-- The value lemma at a binary row, from its operands', by the row's case
lemma. A natural equality is locally constant, as its operands are. -/
theorem BinaryOp.dual_related {context : Ctx} {curve : selection.Carrier → Env base context}
    {dual : Env base (dualCtx context)} {leftType rightType result : Ty}
    (op : BinaryOp leftType rightType result) (left : context ⊢ leftType)
    (right : context ⊢ rightType) (pure : Pure (Phrase.binary op left right))
    (related : EnvRelated side context curve dual) {leftFacts rightFacts : Prop}
    (leftRelated : leftFacts → ValueRelated side left (Pure.left pure) curve dual)
    (rightRelated : rightFacts → ValueRelated side right (Pure.right pure) curve dual)
    (admits : BinaryOp.Admissible side op leftFacts rightFacts (left.eval base (Pure.left pure))
      (right.eval base (Pure.right pure)) (curve zero)) :
    ValueRelated side (Phrase.binary op left right) pure curve dual := by
  cases op with
  | intervalLt =>
      exact Case.intervalLt left right pure (leftRelated admits.1) (rightRelated admits.2)
  | realAdd => exact Case.realAdd left right pure (leftRelated admits.1) (rightRelated admits.2)
  | realMul => exact Case.realMul left right pure (leftRelated admits.1) (rightRelated admits.2)
  | realSub => exact Case.realSub left right pure (leftRelated admits.1) (rightRelated admits.2)
  | realDiv =>
      exact Case.realDiv left right pure (leftRelated admits.1) (rightRelated admits.2.1)
        (admits.2.2.imp id fun steady => steady curve dual related rfl)
  | realLt =>
      exact Case.realLt left right pure (leftRelated admits.1) (rightRelated admits.2.1)
        (admits.2.2.imp id fun steady => steady curve dual related rfl)
  | nnrealAdd =>
      exact Case.nnrealAdd left right pure (leftRelated admits.1) (rightRelated admits.2)
  | nnrealMul =>
      exact Case.nnrealMul left right pure (leftRelated admits.1) (rightRelated admits.2)
  | positiveAdd =>
      exact Case.positiveAdd left right pure (leftRelated admits.1) (rightRelated admits.2)
  | positiveAddNNReal =>
      exact Case.positiveAddNNReal left right pure (leftRelated admits.1)
        (rightRelated admits.2)
  | positiveMul =>
      exact Case.positiveMul left right pure (leftRelated admits.1) (rightRelated admits.2)
  | positiveDiv =>
      exact Case.positiveDiv left right pure (leftRelated admits.1) (rightRelated admits.2)
  | realDivPositive =>
      exact Case.realDivPositive left right pure (leftRelated admits.1) (rightRelated admits.2)
  | natEq =>
      have l := leftRelated admits.1
      have r := rightRelated admits.2
      exact ⟨LocallyConstant.combine Nat.beq l.1 r.1, congr (congrArg Nat.beq l.2) r.2⟩
  | natAdd =>
      have l := leftRelated admits.1
      have r := rightRelated admits.2
      exact ⟨LocallyConstant.combine Nat.add l.1 r.1, congr (congrArg Nat.add l.2) r.2⟩
  | natSub =>
      have l := leftRelated admits.1
      have r := rightRelated admits.2
      exact ⟨LocallyConstant.combine Nat.sub l.1 r.1, congr (congrArg Nat.sub l.2) r.2⟩
  | natLt =>
      have l := leftRelated admits.1
      have r := rightRelated admits.2
      exact ⟨LocallyConstant.combine Nat.blt l.1 r.1, congr (congrArg Nat.blt l.2) r.2⟩

/-- The facts the transform needs at the base environment, read at a side. Four
sites carry one. A division needs a nonzero denominator and a real comparison
distinct operands, or else the denominator or the comparison `Steady` there. The
clamp needs a nonzero or `Steady` argument only at the two-sided reading, as its
`KinkFree` fact. The inclusions `positiveToNNReal` and `intervalToNNReal` keep
their value, have the identity jet and no kink, and need nothing. A reduction
needs the fact `ReduceAdmissible` names for its operation. A branch needs its
facts only when the base environment selects it. An abstraction and a tabulation
need their body's facts at every argument, because the relation at an arrow
quantifies over every related input. -/
def Admissible (side : Side) : {context : Ctx} → {judgment : Judgment} →
    (phrase : Phrase context judgment) → Pure phrase → Env base context → Prop
  | _, _, .var _, _, _ => True
  | _, _, .unit, _, _ => True
  | _, _, .bool _, _, _ => True
  | _, _, .atom _, _, _ => True
  | _, _, .atomEq left right, pure, environment =>
      Admissible side left (Pure.left pure) environment ∧
        Admissible side right (Pure.right pure) environment
  | _, _, .indexEq left right, pure, environment =>
      Admissible side left (Pure.left pure) environment ∧
        Admissible side right (Pure.right pure) environment
  | _, _, .indexArith _ left right, pure, environment =>
      Admissible side left (Pure.left pure) environment ∧
        Admissible side right (Pure.right pure) environment
  | _, _, .nat _, _, _ => True
  | _, _, .real _, _, _ => True
  | _, _, .nnrat _, _, _ => True
  | _, _, .positive _, _, _ => True
  | _, _, .nullary _, _, _ => True
  | _, _, .interval _, _, _ => True
  | _, _, .literal _ _, _, _ => True
  | _, _, .pair left right, pure, environment =>
      Admissible side left (Pure.left pure) environment ∧
        Admissible side right (Pure.right pure) environment
  | _, _, .projectFirst child, pure, environment =>
      Admissible side child (Pure.right (Pure.right pure)) environment
  | _, _, .projectSecond child, pure, environment =>
      Admissible side child (Pure.right (Pure.right pure)) environment
  | _, _, .inl child, pure, environment =>
      Admissible side child (Pure.right (Pure.right pure)) environment
  | _, _, .inr child, pure, environment =>
      Admissible side child (Pure.right (Pure.right pure)) environment
  | _, _, .valueSumCases scrutinee left right, pure, environment =>
      Admissible side scrutinee (Pure.left pure) environment ∧
        (∀ value, scrutinee.eval base (Pure.left pure) environment = Sum.inl value →
          Admissible side left (Pure.left (Pure.right pure)) (value, environment)) ∧
        (∀ value, scrutinee.eval base (Pure.left pure) environment = Sum.inr value →
          Admissible side right (Pure.right (Pure.right pure)) (value, environment))
  | _, _, .lam (argument := argument) body, pure, environment =>
      ∀ input : argument.denote base,
        Admissible side body (Pure.right (Pure.right pure)) (input, environment)
  | _, _, .app function argument, pure, environment =>
      Admissible side function (Pure.left pure) environment ∧
        Admissible side argument (Pure.right pure) environment
  | _, _, .ite condition left right, pure, environment =>
      Admissible side condition (Pure.left pure) environment ∧
        (condition.eval base (Pure.left pure) environment = true →
          Admissible side left (Pure.left (Pure.right pure)) environment) ∧
        (condition.eval base (Pure.left pure) environment = false →
          Admissible side right (Pure.right (Pure.right pure)) environment)
  | _, _, .unary op child, pure, environment =>
      UnaryOp.Admissible side op (Admissible side child pure environment) (child.eval base pure)
        environment
  | _, _, .binary op left right, pure, environment =>
      BinaryOp.Admissible side op (Admissible side left (Pure.left pure) environment)
        (Admissible side right (Pure.right pure) environment) (left.eval base (Pure.left pure))
        (right.eval base (Pure.right pure)) environment
  | _, _, .reduce op numeric tensor, pure, environment =>
      Admissible side tensor pure environment ∧
        ReduceAdmissible op fun index => realOf numeric (tensor.eval base pure environment index)
  | _, _, .tabulate (shape := shape) body, pure, environment =>
      ∀ index : Shape.Index shape, Admissible side body pure (index, environment)
  | _, _, .tensorIndex tensor index, pure, environment =>
      Admissible side tensor (Pure.left pure) environment ∧
        Admissible side index (Pure.right pure) environment
  | _, _, .listNil, _, _ => True
  | _, _, .listCons head tail, pure, environment =>
      Admissible side head (Pure.left pure) environment ∧
        Admissible side tail (Pure.right pure) environment
  | _, _, .listView child, pure, environment => Admissible side child pure environment
  | _, _, .listFold step initial values, pure, environment =>
      Admissible side step (Pure.left pure) environment ∧
        Admissible side initial (Pure.left (Pure.right pure)) environment ∧
          Admissible side values (Pure.right (Pure.right pure)) environment
  | _, _, .thunk _, _, _ => True
  | _, _, .argsNil, _, _ => True
  | _, _, .argsCons _ _, _, _ => True
  | _, _, .ret _, _, _ => True
  | _, _, .realFn _ _, _, _ => True
  | _, _, .prim _ _, _, _ => True
  | _, _, .lift _, _, _ => True
  | _, _, .bind _ _, _, _ => True
  | _, _, .score _, _, _ => True
  | _, _, .normalize _, _, _ => True
  | _, _, .sumCases _ _ _, _, _ => True
  | _, _, .superpose _ _, _, _ => True
  | _, _, .mem _ _, _, _ => True
  | _, _, .vmap _ _, _, _ => True
  | _, _, .force _, _, _ => True
  | _, _, .recur _, _, _ => True
termination_by structural _ _ phrase => phrase

/-- What `dual_phrase_related` proves at each judgment. -/
def RelatedMotive (side : Side) {context : Ctx} :
    {judgment : Judgment} → Phrase context judgment → Prop
  | .val _, phrase =>
      ∀ (pure : Pure phrase) (curve : selection.Carrier → Env base context)
        (dual : Env base (dualCtx context)),
        EnvRelated side context curve dual → Admissible side phrase pure (curve zero) →
          ValueRelated side phrase pure curve dual
  | .code _ _, _ => True
  | .args _, _ => True

/-- The value lemma at every judgment, one structural recursion. -/
@[trust_claim] theorem dual_phrase_related : {context : Ctx} → {judgment : Judgment} →
    (phrase : Phrase context judgment) → RelatedMotive side phrase
  | _, _, .var boundVar => fun _ _ _ related _ => EnvRelated.get boundVar related
  | _, _, .unit => fun _ _ _ _ _ => ⟨LocallyConstant.const (), rfl⟩
  | _, _, .bool value => fun _ _ _ _ _ => ⟨LocallyConstant.const value, rfl⟩
  | _, _, .atom value => fun _ _ _ _ _ => ⟨LocallyConstant.const value, rfl⟩
  | _, _, .atomEq left right => fun pure curve dual related admits =>
      Case.atomEq left right pure
        (dual_phrase_related left (Pure.left pure) curve dual related admits.1)
        (dual_phrase_related right (Pure.right pure) curve dual related admits.2)
  | _, _, .indexEq left right => fun pure curve dual related admits =>
      Case.indexEq left right pure
        (dual_phrase_related left (Pure.left pure) curve dual related admits.1)
        (dual_phrase_related right (Pure.right pure) curve dual related admits.2)
  | _, _, .indexArith op left right => fun pure curve dual related admits =>
      Case.indexArith op left right pure
        (dual_phrase_related left (Pure.left pure) curve dual related admits.1)
        (dual_phrase_related right (Pure.right pure) curve dual related admits.2)
  | _, _, .nat value => fun _ _ _ _ _ => ⟨LocallyConstant.const value, rfl⟩
  | _, _, .real value => fun _ _ _ _ _ => ⟨rfl, const_slope (selection.ofRat value)⟩
  | _, _, .nnrat value => fun _ _ _ _ _ => ⟨rfl, const_slope (selection.ofRat value.val)⟩
  | _, _, .positive value => fun _ _ _ _ _ => ⟨rfl, const_slope (selection.ofRat value.val)⟩
  | _, _, .nullary .positivePi => fun _ _ _ _ _ => ⟨rfl, const_slope _⟩
  | _, _, .interval value => fun _ _ _ _ _ =>
      ⟨LocallyConstant.const (base.intervalLiteral value), rfl⟩
  | _, _, .literal form value => fun _ _ _ _ _ => literalForm_related form value
  | _, _, .pair left right => fun pure curve dual related admits =>
      ⟨dual_phrase_related left (Pure.left pure) curve dual related admits.1,
        dual_phrase_related right (Pure.right pure) curve dual related admits.2⟩
  | _, _, .projectFirst child => fun pure curve dual related admits =>
      (dual_phrase_related child (Pure.right (Pure.right pure)) curve dual related admits).1
  | _, _, .projectSecond child => fun pure curve dual related admits =>
      (dual_phrase_related child (Pure.right (Pure.right pure)) curve dual related admits).2
  | _, _, .inl child => fun pure curve dual related admits =>
      ⟨fun step => child.eval base (Pure.right (Pure.right pure)) (curve step),
        NearZeroOn.of_forall fun _ => rfl,
        dual_phrase_related child (Pure.right (Pure.right pure)) curve dual related admits⟩
  | _, _, .inr child => fun pure curve dual related admits =>
      ⟨fun step => child.eval base (Pure.right (Pure.right pure)) (curve step),
        NearZeroOn.of_forall fun _ => rfl,
        dual_phrase_related child (Pure.right (Pure.right pure)) curve dual related admits⟩
  | _, _, .valueSumCases scrutinee left right => fun pure curve dual related admits =>
      Case.valueSumCases scrutinee left right pure
        (dual_phrase_related scrutinee (Pure.left pure) curve dual related admits.1)
        (fun branch value branchRelated atZero =>
          dual_phrase_related left (Pure.left (Pure.right pure))
            (fun step => (branch step, curve step)) (value, dual) ⟨branchRelated, related⟩
            (admits.2.1 (branch zero) atZero))
        (fun branch value branchRelated atZero =>
          dual_phrase_related right (Pure.right (Pure.right pure))
            (fun step => (branch step, curve step)) (value, dual) ⟨branchRelated, related⟩
            (admits.2.2 (branch zero) atZero))
  | _, _, .lam body => fun pure curve dual related admits =>
      fun input dualInput inputRelated =>
        dual_phrase_related body (Pure.right (Pure.right pure))
          (fun step => (input step, curve step)) (dualInput, dual) ⟨inputRelated, related⟩
          (admits (input zero))
  | _, _, .app function argument => fun pure curve dual related admits =>
      Case.app function argument pure
        (dual_phrase_related function (Pure.left pure) curve dual related admits.1)
        (dual_phrase_related argument (Pure.right pure) curve dual related admits.2)
  | _, _, .ite condition left right => fun pure curve dual related admits =>
      Case.ite condition left right pure
        (dual_phrase_related condition (Pure.left pure) curve dual related admits.1)
        (fun atTrue => dual_phrase_related left (Pure.left (Pure.right pure)) curve dual
          related (admits.2.1 atTrue))
        (fun atFalse => dual_phrase_related right (Pure.right (Pure.right pure)) curve dual
          related (admits.2.2 atFalse))
  | _, _, .unary op child => fun pure curve dual related admits =>
      UnaryOp.dual_related op child pure related
        (dual_phrase_related child pure curve dual related) admits
  | _, _, .binary op left right => fun pure curve dual related admits =>
      BinaryOp.dual_related op left right pure related
        (dual_phrase_related left (Pure.left pure) curve dual related)
        (dual_phrase_related right (Pure.right pure) curve dual related) admits
  | _, _, .reduce op .real tensor => fun pure curve dual related admits =>
      Case.reduce_real op tensor pure
        (dual_phrase_related tensor pure curve dual related admits.1) admits.2
  | _, _, .reduce op .nnreal tensor => fun pure curve dual related admits =>
      Case.reduce_nnreal op tensor pure
        (dual_phrase_related tensor pure curve dual related admits.1) admits.2
  | _, _, .tabulate body => fun pure curve dual related admits => fun index =>
      dual_phrase_related body pure (fun step => (index, curve step)) (index, dual)
        ⟨⟨LocallyConstant.const index, rfl⟩, related⟩ (admits index)
  | _, _, .tensorIndex tensor index => fun pure curve dual related admits =>
      Case.tensorIndex tensor index pure
        (dual_phrase_related tensor (Pure.left pure) curve dual related admits.1)
        (dual_phrase_related index (Pure.right pure) curve dual related admits.2)
  | _, _, .listNil => fun _ _ _ _ _ => ⟨one, one_positive, fun _ _ => rfl⟩
  | _, _, .listCons head tail => fun pure curve dual related admits =>
      ⟨fun step => head.eval base (Pure.left pure) (curve step),
        fun step => tail.eval base (Pure.right pure) (curve step),
        NearZeroOn.of_forall fun _ => rfl,
        dual_phrase_related head (Pure.left pure) curve dual related admits.1,
        dual_phrase_related tail (Pure.right pure) curve dual related admits.2⟩
  | _, _, .listView child => fun pure curve dual related admits =>
      Case.listView child pure (dual_phrase_related child pure curve dual related admits)
  | _, _, .listFold step initial values => fun pure curve dual related admits =>
      Case.listFold step initial values pure
        (dual_phrase_related step (Pure.left pure) curve dual related admits.1)
        (dual_phrase_related initial (Pure.left (Pure.right pure)) curve dual related
          admits.2.1)
        (dual_phrase_related values (Pure.right (Pure.right pure)) curve dual related
          admits.2.2)
  | _, _, .thunk _ => fun pure => nomatch pure
  | _, _, .argsNil => True.intro
  | _, _, .argsCons _ _ => True.intro
  | _, _, .ret _ => True.intro
  | _, _, .realFn _ _ => True.intro
  | _, _, .prim _ _ => True.intro
  | _, _, .lift _ => True.intro
  | _, _, .bind _ _ => True.intro
  | _, _, .score _ => True.intro
  | _, _, .normalize _ => True.intro
  | _, _, .sumCases _ _ _ => True.intro
  | _, _, .superpose _ _ => True.intro
  | _, _, .mem _ _ => True.intro
  | _, _, .vmap _ _ => True.intro
  | _, _, .force _ => True.intro
  | _, _, .recur _ => True.intro
termination_by structural _ _ phrase => phrase

/-- The value lemma. Along a curve of environments related to a dual
environment, a pure value's curve is related to its dual's value, wherever the
value is admissible at the base environment. -/
@[trust_claim] theorem dualValue_related {context : Ctx} {ty : Ty} (value : context ⊢ ty)
    (pure : Pure value) {curve : selection.Carrier → Env base context}
    {dual : Env base (dualCtx context)} (related : EnvRelated side context curve dual)
    (admits : Admissible side value pure (curve zero)) :
    Related side ty (fun step => value.eval base pure (curve step))
      ((dualValue value).eval base (dualValue_pure pure) dual) :=
  dual_phrase_related value pure curve dual related admits

/-! ### Lines as jets -/

/-- A parameter and a direction as one dual value. Each real coordinate carries
its direction as its tangent. -/
def lineJet : {ty : Ty} → Euclidean ty → ty.denote base → ty.denote base →
    (dualTy ty).denote base
  | _, .real, point, direction => (point, direction)
  | _, .product left right, point, direction =>
      (lineJet left point.1 direction.1, lineJet right point.2 direction.2)

/-- The line through `point` in `direction` has slope `direction`. -/
theorem line_slope (point direction : selection.Carrier) :
    HasDerivative (fun step => Problib.Analysis.Real.line point direction step) zero
      direction := by
  have slope := hasDerivative_add (hasDerivative_const point zero)
    (hasDerivative_smul direction (hasDerivative_identity zero))
  rw [mul_one, add_comm, add_zero] at slope
  exact slope

/-- A line through a parameter is related to its jet. -/
@[trust_claim] theorem line_related : {ty : Ty} → (euclidean : Euclidean ty) →
    (point direction : ty.denote base) →
      Related side ty (euclidean.line point direction) (lineJet euclidean point direction)
  | _, .real, point, direction =>
      ⟨line_at_zero point direction, (line_slope point direction).atSide side⟩
  | _, .product left right, point, direction =>
      ⟨line_related left point.1 direction.1, line_related right point.2 direction.2⟩

end RePPL.Ag.Continuous.ADEV
