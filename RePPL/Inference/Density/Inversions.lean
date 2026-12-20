module

public import RePPL.Ch.Meaning.Inversion
public import Probability.Real.Inverse
import RePPL.Inference.Density.Registry
import RePPL.Ch.Syntax.EvalSimp
meta import RePPL.Inference.Density.Registry

@[expose] public section

/-! # The rules that invert a value

Each rule inverts one construct of a returned value: a variable is read where
it stands, a pair at either coordinate, a sum or difference by moving its
constant across, a negation by negating, a product by dividing by a factor
whose domain a quotient divides by or by a nonzero literal, an exponential by
the logarithm. `derive` applies the first rule registered at the value's head
whose premises close, so the recovery phrase is assembled by the rules and a
new operation is inverted by registering its rule with `@[church]`.

A sum of two parts that both read the bound value, such as `x + x`, has no
rule: nothing here collects terms.
-/

set_option autoImplicit false

namespace RePPL.Inference.Density.Inversions

open Probability.Real Probability.Real.Construction
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base
open Ch.Meaning.Inversion (Inverts Outer)

variable {context scope : Ctx} {kept result shape : Ty}

variable {expected : Env base scope → kept.denote base} {outer : Env base scope → Env base context}
  {recover : Phrase (result :: context) (.val kept)} {pure : Pure recover}

/-- A variable that reads the expected value is recovered where it stands. -/
@[church]
theorem _root_.RePPL.Ch.Meaning.Inversion.Inverts.var {position : Var scope kept} {valuePure : Pure (.var position)}
    {current : Phrase (result :: context) (.val kept)} {currentPure : Pure current}
    (reads : ∀ input, position.get base input = expected input) :
    Inverts (.var position) valuePure expected outer current currentPure current currentPure :=
  fun input _ same => same.trans (by simp only [phrase_eval]; exact reads input)

/-- A pair is inverted at its first coordinate. -/
@[church]
theorem _root_.RePPL.Ch.Meaning.Inversion.Inverts.pairFirst {leftType rightType : Ty} {left : Phrase scope (.val leftType)}
    {right : Phrase scope (.val rightType)} {valuePure : Pure (.pair left right)}
    {current : Phrase (result :: context) (.val (.product leftType rightType))}
    {currentPure : Pure current} {projectedPure : Pure (.projectFirst current)}
    (inverse : Inverts left (Pure.left valuePure) expected outer (.projectFirst current)
      projectedPure recover pure) :
    Inverts (.pair left right) valuePure expected outer current currentPure recover pure :=
  fun input point same => inverse input point (by
    simp only [phrase_eval] at same ⊢
    exact congrArg Prod.fst same)

/-- A pair is inverted at its second coordinate. -/
@[church]
theorem _root_.RePPL.Ch.Meaning.Inversion.Inverts.pairSecond {leftType rightType : Ty} {left : Phrase scope (.val leftType)}
    {right : Phrase scope (.val rightType)} {valuePure : Pure (.pair left right)}
    {current : Phrase (result :: context) (.val (.product leftType rightType))}
    {currentPure : Pure current} {projectedPure : Pure (.projectSecond current)}
    (inverse : Inverts right (Pure.right valuePure) expected outer (.projectSecond current)
      projectedPure recover pure) :
    Inverts (.pair left right) valuePure expected outer current currentPure recover pure :=
  fun input point same => inverse input point (by
    simp only [phrase_eval] at same ⊢
    exact congrArg Prod.snd same)

/-- A sum with a constant on the right is inverted by subtracting it. -/
@[church]
theorem _root_.RePPL.Ch.Meaning.Inversion.Inverts.addRight {row : Domain.addRow .all .all = some .all}
    {left constant : Phrase scope (.val (.real .all))}
    {valuePure : Pure (.binary (.add row) left constant)}
    {current : Phrase (result :: context) (.val (.real .all))} {currentPure : Pure current}
    (shifted : Phrase (result :: context) (.val (.real .all))) {shiftedPure : Pure shifted}
    {differencePure : Pure (.binary .sub current shifted)}
    (constantOuter : Outer constant (Pure.right valuePure) outer shifted shiftedPure)
    (inverse : Inverts left (Pure.left valuePure) expected outer (.binary .sub current shifted)
      differencePure recover pure) :
    Inverts (.binary (.add row) left constant) valuePure expected outer current currentPure
      recover pure :=
  fun input point same => inverse input point (by
    have constantValue := constantOuter input point
    simp only [phrase_eval] at same ⊢
    rw [same, constantValue]
    exact Subtype.ext (by
      change Dedekind.sub (Dedekind.add _ _) _ = _
      rw [Dedekind.add_comm, Dedekind.add_sub_self]))

/-- A sum with a constant on the left is inverted by subtracting it. -/
@[church]
theorem _root_.RePPL.Ch.Meaning.Inversion.Inverts.addLeft {row : Domain.addRow .all .all = some .all}
    {constant right : Phrase scope (.val (.real .all))}
    {valuePure : Pure (.binary (.add row) constant right)}
    {current : Phrase (result :: context) (.val (.real .all))} {currentPure : Pure current}
    (shifted : Phrase (result :: context) (.val (.real .all))) {shiftedPure : Pure shifted}
    {differencePure : Pure (.binary .sub current shifted)}
    (constantOuter : Outer constant (Pure.left valuePure) outer shifted shiftedPure)
    (inverse : Inverts right (Pure.right valuePure) expected outer (.binary .sub current shifted)
      differencePure recover pure) :
    Inverts (.binary (.add row) constant right) valuePure expected outer current currentPure
      recover pure :=
  fun input point same => inverse input point (by
    have constantValue := constantOuter input point
    simp only [phrase_eval] at same ⊢
    rw [same, constantValue]
    exact Subtype.ext (Dedekind.add_sub_self _ _))

/-- A difference with a constant subtracted is inverted by adding it back. -/
@[church]
theorem _root_.RePPL.Ch.Meaning.Inversion.Inverts.subRight {left constant : Phrase scope (.val (.real .all))}
    {valuePure : Pure (.binary .sub left constant)}
    {current : Phrase (result :: context) (.val (.real .all))} {currentPure : Pure current}
    (shifted : Phrase (result :: context) (.val (.real .all))) {shiftedPure : Pure shifted}
    {sumPure : Pure (.binary (.add rfl) current shifted)}
    (constantOuter : Outer constant (Pure.right valuePure) outer shifted shiftedPure)
    (inverse : Inverts left (Pure.left valuePure) expected outer
      (.binary (.add rfl) current shifted) sumPure recover pure) :
    Inverts (.binary .sub left constant) valuePure expected outer current currentPure
      recover pure :=
  fun input point same => inverse input point (by
    have constantValue := constantOuter input point
    simp only [phrase_eval] at same ⊢
    rw [same, constantValue]
    exact Subtype.ext (Dedekind.sub_add_cancel _ _))

/-- A constant less a value is inverted by subtracting from the constant. -/
@[church]
theorem _root_.RePPL.Ch.Meaning.Inversion.Inverts.subLeft {constant right : Phrase scope (.val (.real .all))}
    {valuePure : Pure (.binary .sub constant right)}
    {current : Phrase (result :: context) (.val (.real .all))} {currentPure : Pure current}
    (shifted : Phrase (result :: context) (.val (.real .all))) {shiftedPure : Pure shifted}
    {differencePure : Pure (.binary .sub shifted current)}
    (constantOuter : Outer constant (Pure.left valuePure) outer shifted shiftedPure)
    (inverse : Inverts right (Pure.right valuePure) expected outer (.binary .sub shifted current)
      differencePure recover pure) :
    Inverts (.binary .sub constant right) valuePure expected outer current currentPure
      recover pure :=
  fun input point same => inverse input point (by
    have constantValue := constantOuter input point
    simp only [phrase_eval] at same ⊢
    rw [same, constantValue]
    exact Subtype.ext (by
      change Dedekind.sub _ (Dedekind.sub _ _) = _
      generalize (constant.eval base _ input).val = whole
      generalize (right.eval base _ input).val = part
      calc Dedekind.sub whole (Dedekind.sub whole part)
          = Dedekind.sub (Dedekind.add (Dedekind.sub whole part) part)
              (Dedekind.sub whole part) := by rw [Dedekind.sub_add_cancel]
        _ = part := Dedekind.add_sub_self _ _))

/-- A negation is inverted by negating. -/
@[church]
theorem _root_.RePPL.Ch.Meaning.Inversion.Inverts.neg {child : Phrase scope (.val (.real .all))}
    {valuePure : Pure (.unary .neg child)}
    {current : Phrase (result :: context) (.val (.real .all))} {currentPure : Pure current}
    {negatedPure : Pure (.unary .neg current)}
    (inverse : Inverts child valuePure expected outer (.unary .neg current) negatedPure
      recover pure) :
    Inverts (.unary .neg child) valuePure expected outer current currentPure recover pure :=
  fun input point same => inverse input point (by
    simp only [phrase_eval] at same ⊢
    rw [same]
    exact Subtype.ext (Dedekind.neg_neg _))

/-- An exponential is inverted by the logarithm. -/
@[church]
theorem _root_.RePPL.Ch.Meaning.Inversion.Inverts.exp {child : Phrase scope (.val (.real .all))}
    {valuePure : Pure (.unary .exp child)}
    {current : Phrase (result :: context) (.val (.real .positive))} {currentPure : Pure current}
    {logPure : Pure (.unary .log current)}
    (inverse : Inverts child valuePure expected outer (.unary .log current) logPure
      recover pure) :
    Inverts (.unary .exp child) valuePure expected outer current currentPure recover pure :=
  fun input point same => inverse input point (by
    simp only [phrase_eval] at same ⊢
    rw [same]
    exact Subtype.ext (Probability.Analysis.log_exp _))

/-- A product by a nonzero factor leaves the other factor on division. -/
theorem div_mul_left {factor value : Dedekind.selection.Carrier}
    (nonzero : factor ≠ Dedekind.zero) :
    Dedekind.div (Dedekind.mul factor value) factor = value := by
  rw [Dedekind.mul_comm factor value, Dedekind.div_eq_mul_inverse, Dedekind.mul_assoc,
    Dedekind.mul_inverse_cancel nonzero, Dedekind.mul_one]

/-- A product with a constant on the left, of a domain a quotient divides by,
is inverted by dividing by it. -/
@[church]
theorem _root_.RePPL.Ch.Meaning.Inversion.Inverts.mulLeft {row : Domain.mulRow .all .all = some .all} {domain : Domain}
    {le : domain ≤ .all} {constant : Phrase scope (.val (.real domain))}
    {right : Phrase scope (.val (.real .all))}
    {valuePure : Pure (.binary (.mul row) (.unary (.widen le) constant) right)}
    {current : Phrase (result :: context) (.val (.real .all))} {currentPure : Pure current}
    (divides : Domain.divRow .all domain = some .all)
    (shifted : Phrase (result :: context) (.val (.real domain))) {shiftedPure : Pure shifted}
    {quotientPure : Pure (.binary (.div divides) current shifted)}
    (constantOuter : Outer constant (Pure.left valuePure) outer shifted shiftedPure)
    (inverse : Inverts right (Pure.right valuePure) expected outer
      (.binary (.div divides) current shifted) quotientPure recover pure) :
    Inverts (.binary (.mul row) (.unary (.widen le) constant) right) valuePure expected outer
      current currentPure recover pure :=
  fun input point same => inverse input point (by
    have constantValue := constantOuter input point
    simp only [phrase_eval] at same ⊢
    rw [same, constantValue]
    exact Subtype.ext (div_mul_left
      (base.mono (Domain.divRow_le divides) (constant.eval base _ input).property)))

/-- A product with a constant on the right, of a domain a quotient divides by,
is inverted by dividing by it. -/
@[church]
theorem _root_.RePPL.Ch.Meaning.Inversion.Inverts.mulRight {row : Domain.mulRow .all .all = some .all} {domain : Domain}
    {le : domain ≤ .all} {left : Phrase scope (.val (.real .all))}
    {constant : Phrase scope (.val (.real domain))}
    {valuePure : Pure (.binary (.mul row) left (.unary (.widen le) constant))}
    {current : Phrase (result :: context) (.val (.real .all))} {currentPure : Pure current}
    (divides : Domain.divRow .all domain = some .all)
    (shifted : Phrase (result :: context) (.val (.real domain))) {shiftedPure : Pure shifted}
    {quotientPure : Pure (.binary (.div divides) current shifted)}
    (constantOuter : Outer constant (Pure.right valuePure) outer shifted shiftedPure)
    (inverse : Inverts left (Pure.left valuePure) expected outer
      (.binary (.div divides) current shifted) quotientPure recover pure) :
    Inverts (.binary (.mul row) left (.unary (.widen le) constant)) valuePure expected outer
      current currentPure recover pure :=
  fun input point same => inverse input point (by
    have constantValue := constantOuter input point
    simp only [phrase_eval] at same ⊢
    rw [same, constantValue]
    exact Subtype.ext (by
      change Dedekind.div (Dedekind.mul _ _) _ = _
      rw [Dedekind.mul_comm]
      exact div_mul_left
        (base.mono (Domain.divRow_le divides) (constant.eval base _ input).property)))

/-- A product with a nonzero literal on the left is inverted by dividing by
it. -/
@[church]
theorem _root_.RePPL.Ch.Meaning.Inversion.Inverts.scaleLeft {row : Domain.mulRow .all .all = some .all}
    {factor : Domain.RatIn .all} {right : Phrase scope (.val (.real .all))}
    {valuePure : Pure (.binary (.mul row) (.literal (.real .all) factor) right)}
    {current : Phrase (result :: context) (.val (.real .all))} {currentPure : Pure current}
    (nonzero : Domain.nonzero.HoldsRat factor.val = true)
    {quotientPure : Pure (.binary (.div (d := .all) (e := .nonzero) rfl) current
      (.literal (.real .nonzero) ⟨factor.val, nonzero⟩))}
    (inverse : Inverts right (Pure.right valuePure) expected outer
      (.binary (.div (d := .all) (e := .nonzero) rfl) current
        (.literal (.real .nonzero) ⟨factor.val, nonzero⟩)) quotientPure recover pure) :
    Inverts (.binary (.mul row) (.literal (.real .all) factor) right) valuePure expected outer
      current currentPure recover pure :=
  fun input point same => inverse input point (by
    simp only [phrase_eval] at same ⊢
    rw [same]
    exact Subtype.ext (div_mul_left
      (((LiteralForm.real (place := .top) .nonzero).denote base
        ⟨factor.val, nonzero⟩ : (Ty.real .nonzero).denote base).property)))

/-- A product with a nonzero literal on the right is inverted by dividing by
it. -/
@[church]
theorem _root_.RePPL.Ch.Meaning.Inversion.Inverts.scaleRight {row : Domain.mulRow .all .all = some .all}
    {factor : Domain.RatIn .all} {left : Phrase scope (.val (.real .all))}
    {valuePure : Pure (.binary (.mul row) left (.literal (.real .all) factor))}
    {current : Phrase (result :: context) (.val (.real .all))} {currentPure : Pure current}
    (nonzero : Domain.nonzero.HoldsRat factor.val = true)
    {quotientPure : Pure (.binary (.div (d := .all) (e := .nonzero) rfl) current
      (.literal (.real .nonzero) ⟨factor.val, nonzero⟩))}
    (inverse : Inverts left (Pure.left valuePure) expected outer
      (.binary (.div (d := .all) (e := .nonzero) rfl) current
        (.literal (.real .nonzero) ⟨factor.val, nonzero⟩)) quotientPure recover pure) :
    Inverts (.binary (.mul row) left (.literal (.real .all) factor)) valuePure expected outer
      current currentPure recover pure :=
  fun input point same => inverse input point (by
    simp only [phrase_eval] at same ⊢
    rw [same]
    exact Subtype.ext (by
      change Dedekind.div (Dedekind.mul _ _) _ = _
      rw [Dedekind.mul_comm]
      exact div_mul_left
        (((LiteralForm.real (place := .top) .nonzero).denote base
          ⟨factor.val, nonzero⟩ : (Ty.real .nonzero).denote base).property)))

theorem sqrtMulRow {d r : Domain} (row : Domain.sqrtRow d = some r) :
    Domain.mulRow r r = some d := by
  cases d <;> cases r <;> first | rfl | cases row

/-- Invert the natural logarithm by exponentiating the recovered value. -/
@[church]
theorem _root_.RePPL.Ch.Meaning.Inversion.Inverts.log
    {child : Val scope (.real .positive)}
    {valuePure : Pure (.unary UnaryOp.log child)}
    {current : Val (result :: context) (.real .all)}
    {currentPure : Pure current}
    {expPure : Pure (.unary UnaryOp.exp current)}
    (inner : Inverts child valuePure expected outer (.unary UnaryOp.exp current) expPure recover pure) :
    Inverts (.unary UnaryOp.log child) valuePure expected outer current currentPure recover pure := by
  intro input point equal
  apply inner input point
  apply Subtype.ext
  have read := congrArg (fun number : base.Refined .all => number.val) equal
  simp only [phrase_eval, UnaryOp.eval] at read ⊢
  rw [read]
  exact Probability.Analysis.exp_log _ (child.eval base valuePure input).property

/-- Invert the square root on a nonnegative or positive real by squaring the
recovered value. -/
@[church]
theorem _root_.RePPL.Ch.Meaning.Inversion.Inverts.sqrt
    {d r : Domain} {row : Domain.sqrtRow d = some r}
    {child : Val scope (.real d)}
    {valuePure : Pure (.unary (.sqrt row) child)}
    {current : Val (result :: context) (.real r)}
    {currentPure : Pure current}
    (inner : Inverts child valuePure expected outer
      (.binary (.mul (sqrtMulRow row)) current current)
      (by
        simp only [Syntax.Core.Pure, Phrase.admitted] at currentPure ⊢
        exact Bool.and_eq_true_iff.mpr ⟨currentPure, currentPure⟩)
      recover pure) :
    Inverts (.unary (.sqrt row) child) valuePure expected outer current currentPure recover pure := by
  intro input point equal
  apply inner input point
  have read := congrArg (fun number : base.Refined r => number.val) equal
  simp only [phrase_eval, BinaryOp.eval, UnaryOp.eval] at read ⊢
  change ({ val := _, property := _ } : base.Refined d) = child.eval base valuePure input
  apply Subtype.ext
  change Dedekind.mul (current.eval base currentPure (point, outer input)).val
      (current.eval base currentPure (point, outer input)).val =
    (child.eval base valuePure input).val
  rw [read]
  have nonneg : Dedekind.le Dedekind.zero (child.eval base valuePure input).val :=
    Domain.sqrtRow_nonneg row (child.eval base valuePure input).property
  change Dedekind.mul (Domain.realSqrt _) (Domain.realSqrt _) = _
  have sq := congrArg NNReal.toReal (Probability.Analysis.sqrt_square
    (NNReal.ofReal (child.eval base valuePure input).val))
  rw [NNReal.toReal_ofReal nonneg] at sq
  exact sq

/-- Any unit value is uniquely recovered as unit. -/
theorem _root_.RePPL.Ch.Meaning.Inversion.Inverts.unit
    {expected : Env base scope → (Ty.unit).denote base}
    {valuePure : Pure (.unit : Val scope .unit)}
    {current : Val (result :: context) .unit}
    {currentPure : Pure current} :
    Inverts (.unit : Val scope .unit) valuePure expected outer current currentPure
      (.unit : Val (result :: context) .unit) rfl := by
  intro input _ _
  rfl

end RePPL.Inference.Density.Inversions
