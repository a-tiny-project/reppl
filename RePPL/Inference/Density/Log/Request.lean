module

public import RePPL.Api
public import RePPL.Inference.Core.Rules
public import RePPL.Inference.Density.Law
public import RePPL.Inference.Density.Kernel
public import RePPL.Inference.Density.Combinators
public import RePPL.Ch.Carrier.Uniform
public import Probability.Analysis.Exponential
public import Probability.Analysis.Logarithm.Basic
import RePPL.Inference.Core.RequestMetadata
meta import RePPL.Inference.Core.RequestMetadata
meta import RePPL.Inference.Core.Rules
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

namespace RePPL.Inference.Density.Log

open Probability Probability.QuasiBorel
open Probability.Measure hiding Space
open Probability.Real (ENNReal NNReal)
open Probability.Real.Construction
open Probability.Analysis (exp exp_positive exp_add exp_zero exp_log log_exp)
open Probability.Analysis.Logarithm (logIntegral)
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.FirstOrder.Values
open Density.Law (densityWith densityAt densityCodeAt scalarWeight sectionWeight reindexWeight
  sectionWeight_reindex weakenWeight weaken_satisfies lookup_liftWeaken scalarToCode)

section Decoding

/-- Semantic weight decoding of a finite real log-density `l : ℝ` as
`exp(l) : ENNReal`. -/
@[trust_claim] noncomputable def expPos :
    Hom (space (.real .all)) SFinite.weightSpace :=
  Hom.comp finiteWeight
    (Hom.comp (Space.Operations.unaryValue (.widen (d := .positive) (e := .nonneg) rfl))
      (Space.Operations.unaryValue .exp))

/-- Semantic weight decoding of an extended log-density `Unit ⊕ ℝ`:
`inl ()` denotes density `0` (`-∞` in log-space) and `inr l` denotes
`exp(l) > 0`. -/
@[trust_claim] noncomputable def expLog :
    Hom (space (.sum .unit (.real .all))) SFinite.weightSpace :=
  Space.copair (Hom.constant (space .unit) SFinite.weightSpace ENNReal.zero) expPos

/-- `expPos r` equals `ENNReal.ofReal (exp r.val)`. -/
@[trust_claim] theorem expPos_apply (r : (space (.real .all)).Carrier) :
    expPos r = ENNReal.ofReal (exp r.val) :=
  (ENNReal.ofReal_of_nonnegative (exp_positive r.val).1).symm

/-- `expPos r` equals `ENNReal.finite (NNReal.ofReal (exp r.val))`. -/
@[trust_claim] theorem expPos_eq_finite (r : (space (.real .all)).Carrier) :
    expPos r = ENNReal.finite ⟨exp r.val, (exp_positive r.val).1⟩ :=
  rfl

/-- `expPos` is always strictly positive (nonzero). -/
@[trust_claim] theorem expPos_ne_zero (r : (space (.real .all)).Carrier) :
    expPos r ≠ ENNReal.zero := by
  rw [expPos_apply]
  intro eqZero
  have pos : Dedekind.lt Dedekind.zero (exp r.val) := exp_positive r.val
  have zeroEq : exp r.val = Dedekind.zero := by
    have toR := congrArg ENNReal.toReal eqZero
    rw [ENNReal.toReal_ofReal pos.1, ENNReal.toReal_zero] at toR
    exact toR
  rw [zeroEq] at pos
  exact Dedekind.lt_irrefl Dedekind.zero pos

/-- `expPos` is always finite. -/
@[trust_claim] theorem expPos_finite (r : (space (.real .all)).Carrier) :
    ENNReal.Finite (expPos r) :=
  trivial

/-- `expPos` has strictly positive real value. -/
@[trust_claim] theorem expPos_toReal_positive (r : (space (.real .all)).Carrier) :
    Dedekind.lt Dedekind.zero (expPos r).toReal := by
  rw [expPos_apply, ENNReal.toReal_ofReal (exp_positive r.val).1]
  exact exp_positive r.val

/-- `expPos r` has real value `exp r.val`. -/
@[trust_claim] theorem expPos_toReal (r : (space (.real .all)).Carrier) :
    (expPos r).toReal = exp r.val := by
  rw [expPos_apply, ENNReal.toReal_ofReal (exp_positive r.val).1]

/-- `log (expPos r).toReal = r.val`. -/
@[trust_claim] theorem log_expPos_toReal (r : (space (.real .all)).Carrier) :
    logIntegral (expPos r).toReal = r.val := by
  rw [expPos_toReal, log_exp]

/-- `expPos` maps `0` to `1`. -/
@[trust_claim] theorem expPos_zero :
    expPos ⟨Dedekind.zero, True.intro⟩ = ENNReal.one := by
  rw [expPos_apply, exp_zero, ENNReal.ofReal_one]

/-- `expPos` turns real addition into `ENNReal` multiplication. -/
@[trust_claim] theorem expPos_add (a b : (space (.real .all)).Carrier) :
    expPos ⟨Dedekind.add a.val b.val, True.intro⟩ = ENNReal.mul (expPos a) (expPos b) := by
  rw [expPos_apply, expPos_apply, expPos_apply, exp_add,
    Measure.Real.ofReal_mul (exp_positive a.val).1 (exp_positive b.val).1]

/-- `expLog (.inl ()) = 0`. -/
@[simp, trust_claim] theorem expLog_inl :
    expLog (.inl ()) = ENNReal.zero :=
  rfl

/-- `expLog (.inr r) = expPos r`. -/
@[simp, trust_claim] theorem expLog_inr (r : (space (.real .all)).Carrier) :
    expLog (.inr r) = expPos r :=
  rfl

/-- `expLog` is always finite. -/
@[trust_claim] theorem expLog_finite (v : (space (.sum .unit (.real .all))).Carrier) :
    ENNReal.Finite (expLog v) := by
  cases v with
  | inl _ => exact trivial
  | inr r => exact expPos_finite r

/-- `expLog v = 0` iff `v = .inl ()`. -/
@[trust_claim] theorem expLog_eq_zero_iff (v : (space (.sum .unit (.real .all))).Carrier) :
    expLog v = ENNReal.zero ↔ v = .inl () := by
  cases v with
  | inl u =>
      cases u
      exact ⟨fun _ => rfl, fun _ => rfl⟩
  | inr r =>
      exact ⟨fun h => False.elim (expPos_ne_zero r h), fun h => by cases h⟩

/-- `expLog v ≠ 0` iff `v` is `.inr r` for some `r`. -/
@[trust_claim] theorem expLog_ne_zero_iff (v : (space (.sum .unit (.real .all))).Carrier) :
    expLog v ≠ ENNReal.zero ↔ ∃ r, v = .inr r := by
  cases v with
  | inl u =>
      cases u
      exact ⟨fun h => False.elim (h rfl), fun ⟨_, h⟩ => by cases h⟩
  | inr r =>
      exact ⟨fun _ => ⟨r, rfl⟩, fun _ => expPos_ne_zero r⟩

end Decoding

section Exhibits

/-- Pure real-valued Church exhibit (`Val context ℝ`), used for strictly
positive log-densities. -/
structure RealScalar (context : Ctx) where
  value : Val context (.real .all)
  executable : Core.Pure value

/-- A pure `RealScalar` is safe everywhere. -/
@[trust_claim] theorem RealScalar.safe {context : Ctx} (scalar : RealScalar context) :
    Safe scalar.value Set.univ :=
  Safe.of_pure scalar.executable Set.univ

/-- Global QBS meaning of a `RealScalar`. -/
noncomputable def RealScalar.eval {context : Ctx} (scalar : RealScalar context) :
    Hom (environment context) (space (.real .all)) :=
  Safe.Meaning.meaning scalar.value scalar.safe

/-- Pure extended log-density Church exhibit (`Val context (Unit ⊕ ℝ)`):
`inl ()` represents `-∞` (density `0`) and `inr l` represents finite
log-density `l` (density `exp l > 0`). -/
structure LogScalar (context : Ctx) where
  value : Val context (.sum .unit (.real .all))
  executable : Core.Pure value

/-- A pure `LogScalar` is safe everywhere. -/
@[trust_claim] theorem LogScalar.safe {context : Ctx} (scalar : LogScalar context) :
    Safe scalar.value Set.univ :=
  Safe.of_pure scalar.executable Set.univ

/-- Global QBS meaning of a `LogScalar`. -/
noncomputable def LogScalar.eval {context : Ctx} (scalar : LogScalar context) :
    Hom (environment context) (space (.sum .unit (.real .all))) :=
  Safe.Meaning.meaning scalar.value scalar.safe

/-- Embed a strictly-positive `RealScalar` into `LogScalar` via `inr`. -/
def RealScalar.toLogScalar {context : Ctx} (scalar : RealScalar context) : LogScalar context where
  value := ch% some scalar.value
  executable := scalar.executable

/-- Exponentiate a `RealScalar` to a nonnegative density `Scalar`. -/
def RealScalar.toScalar {context : Ctx} (scalar : RealScalar context) :
    Exact.Law.Continuous.Law.Scalar context where
  value := ch% toNNReal (exp scalar.value : ℝ>0)
  executable := scalar.executable

/-- Exponentiate a `LogScalar` to a nonnegative density `Scalar`
(`inl () ↦ 0`, `inr l ↦ exp l`). -/
def LogScalar.toScalar {context : Ctx} (scalar : LogScalar context) :
    Exact.Law.Continuous.Law.Scalar context where
  value := ch% match scalar.value with
    | none => 0
    | some logWeight => toNNReal (exp logWeight : ℝ>0)
  executable := by
    simp [Core.Pure, Phrase.admitted, scalar.executable, total_reads]

/-- Evaluating `RealScalar.toScalar` yields the exact weight `expPos`. -/
@[trust_claim] theorem RealScalar.toScalar_eval {context : Ctx} (scalar : RealScalar context)
    (input : (environment context).Carrier) :
    ENNReal.finite (scalar.toScalar.eval input) = expPos (scalar.eval input) := by
  change ENNReal.finite (Safe.Meaning.meaning
      (.unary (.widen (d := .positive) (e := .nonneg) rfl) (.unary .exp scalar.value))
      scalar.toScalar.safe input) = _
  rw [Safe.Values.unary_apply _ _ scalar.toScalar.safe (Safe.unary .exp scalar.safe),
    Safe.Values.unary_apply _ _ (Safe.unary .exp scalar.safe) scalar.safe]
  rfl

/-- Evaluating `LogScalar.toScalar` yields the exact weight `expLog`. -/
@[trust_claim] theorem LogScalar.toScalar_eval {context : Ctx} (scalar : LogScalar context)
    (input : (environment context).Carrier) :
    ENNReal.finite (scalar.toScalar.eval input) = expLog (scalar.eval input) := by
  let zeroSafe : Safe (.rat .nonneg ⟨0, by decide⟩ : Val (.unit :: context) (.real .nonneg)) Set.univ :=
    Safe.literal _ _
  let expSafe : Safe (.unary (.widen (d := .positive) (e := .nonneg) rfl) (.unary .exp (.var .head)) :
      Val (.real .all :: context) (.real .nonneg)) Set.univ :=
    Safe.unary _ (Safe.unary .exp (Safe.var _))
  change ENNReal.finite (Safe.Meaning.meaning
      (.valueSumCases scalar.value (.rat .nonneg ⟨0, by decide⟩)
        (.unary (.widen (d := .positive) (e := .nonneg) rfl) (.unary .exp (.var .head))))
      scalar.toScalar.safe input) = expLog (Safe.Meaning.meaning scalar.value scalar.safe input)
  rw [Safe.Values.valueSumCases_apply _ _ _ scalar.toScalar.safe scalar.safe zeroSafe expSafe input,
    Space.Operations.sumCases_apply]
  cases h : Safe.Meaning.meaning scalar.value scalar.safe input with
  | inl u =>
      cases u
      change ENNReal.finite (Safe.Meaning.meaning _ zeroSafe ((), input)) = ENNReal.zero
      rw [Safe.Rules.literal_apply]
      exact congrArg ENNReal.finite NNReal.ofRat_zero
  | inr r =>
      change ENNReal.finite (Safe.Meaning.meaning _ expSafe (r, input)) = expPos r
      rw [Safe.Values.unary_apply _ _ expSafe (Safe.unary .exp (Safe.var _)),
        Safe.Values.unary_apply _ _ (Safe.unary .exp (Safe.var _)) (Safe.var _),
        Safe.Values.var_apply]
      rfl

/-- Convert any nonnegative density value `w : Val context ℝ≥0` into an extended
log-density `Val context (Unit ⊕ ℝ)` by classifying positivity via `toPositive?`
and applying `log`. -/
def logOfWeightVal {context : Ctx} (weight : Val context (.real .nonneg)) :
    Val context (.sum .unit (.real .all)) :=
  ch% match toPositive? (toReal weight) with
    | none => none
    | some w => some (log w)

@[trust_claim] theorem logOfWeightVal_pure {context : Ctx} {weight : Val context (.real .nonneg)}
    (weightPure : Core.Pure weight) : Core.Pure (logOfWeightVal weight) := by
  simp [logOfWeightVal, Core.Pure, Phrase.admitted, weightPure, total_reads]

/-- Decoding `logOfWeightVal weight` through `expLog` recovers `weight` exactly
at every input, including zero weights (`inl ()`) and positive weights (`inr (log w)`). -/
@[trust_claim] theorem expLog_logOfWeightVal {context : Ctx}
    (weight : Val context (.real .nonneg)) (weightSafe : Safe weight Set.univ)
    (safe : Safe (logOfWeightVal weight) Set.univ)
    (input : (environment context).Carrier) :
    expLog (Safe.Meaning.meaning (logOfWeightVal weight) safe input) =
      ENNReal.finite (Safe.Meaning.meaning weight weightSafe input) := by
  let scrutSafe : Safe (.unary (.classify .positive)
      (.unary (.widen (d := .nonneg) (e := .all) rfl) weight)) Set.univ :=
    Safe.unary (.classify .positive) (Safe.unary (.widen rfl) weightSafe)
  let inlSafe : Safe (.inl .unit : Val (.unit :: context) (.sum .unit (.real .all))) Set.univ :=
    Safe.inl Safe.unit
  let inrSafe : Safe (.inr (.unary .log (.var .head)) :
      Val (.real .positive :: context) (.sum .unit (.real .all))) Set.univ :=
    Safe.inr (Safe.unary .log (Safe.var _))
  unfold logOfWeightVal at safe ⊢
  rw [Safe.Values.valueSumCases_apply _ _ _ safe scrutSafe inlSafe inrSafe input,
    Space.Operations.sumCases_apply,
    Safe.Values.unary_apply _ _ scrutSafe (Safe.unary (.widen rfl) weightSafe),
    Safe.Values.unary_apply _ _ (Safe.unary (.widen rfl) weightSafe) weightSafe]
  let w : NNReal := Safe.Meaning.meaning weight weightSafe input
  by_cases pos : Dedekind.lt Dedekind.zero w.val
  · have classified : Space.Operations.unaryValue (.classify .positive)
        (Space.Operations.unaryValue (.widen (d := .nonneg) (e := .all) rfl)
          (Safe.Meaning.meaning weight weightSafe input)) =
        Sum.inr ⟨w.val, pos⟩ :=
      Carrier.Uniform.toPositive_of_positive pos
    rw [classified]
    dsimp only
    rw [Safe.Rules.inr_apply _ inrSafe (Safe.unary .log (Safe.var _)),
      Safe.Values.unary_apply _ _ (Safe.unary .log (Safe.var _)) (Safe.var _),
      Safe.Values.var_apply, expLog_inr, expPos_apply]
    change ENNReal.ofReal (exp (logIntegral w.val)) = ENNReal.finite w
    rw [exp_log w.val pos]
    exact ENNReal.ofReal_of_nonnegative w.property
  · have classified : Space.Operations.unaryValue (.classify .positive)
        (Space.Operations.unaryValue (.widen (d := .nonneg) (e := .all) rfl)
          (Safe.Meaning.meaning weight weightSafe input)) = Sum.inl () :=
      Carrier.Uniform.toPositive_of_not_positive pos
    have vanishes : w.val = Dedekind.zero := by
      rcases Dedekind.lt_trichotomy Dedekind.zero w.val with above | equal | below
      · exact absurd above pos
      · exact equal.symm
      · exact absurd w.property (Dedekind.not_le_of_lt below)
    rw [classified]
    dsimp only
    rw [Safe.Rules.inl_apply _ inlSafe Safe.unit, Safe.Rules.unit_apply, expLog_inl]
    have wZero : Safe.Meaning.meaning weight weightSafe input = NNReal.zero := NNReal.ext vanishes
    rw [wZero]
    rfl

/-- Direct addition in `Unit ⊕ ℝ`: returns `inl ()` if either term is `-∞`,
otherwise adds the two real log-densities directly in `ℝ`. -/
def logAddVal {context : Ctx} (left right : Val context (.sum .unit (.real .all))) :
    Val context (.sum .unit (.real .all)) :=
  ch% match left with
    | none => none
    | some x =>
      match right with
      | none => none
      | some y => some (x + y)

@[trust_claim] theorem logAddVal_pure {context : Ctx} {left right : Val context (.sum .unit (.real .all))}
    (leftPure : Core.Pure left) (rightPure : Core.Pure right) :
    Core.Pure (logAddVal left right) := by
  have rightWeakPure : Core.Pure (right.weaken (.real .all)) :=
    (Phrase.admitted_rename _ _).trans rightPure
  simp [logAddVal, Core.Pure, Phrase.admitted, leftPure, rightWeakPure, total_reads]

/-- `logAddVal` realizes `ENNReal` multiplication under `expLog`. -/
@[trust_claim] theorem expLog_logAddVal {context : Ctx}
    (left right : Val context (.sum .unit (.real .all)))
    (leftSafe : Safe left Set.univ) (rightSafe : Safe right Set.univ)
    (safe : Safe (logAddVal left right) Set.univ)
    (input : (environment context).Carrier) :
    expLog (Safe.Meaning.meaning (logAddVal left right) safe input) =
      ENNReal.mul (expLog (Safe.Meaning.meaning left leftSafe input))
        (expLog (Safe.Meaning.meaning right rightSafe input)) := by
  let inlSafe : Safe (.inl .unit : Val (.unit :: context) (.sum .unit (.real .all))) Set.univ :=
    Safe.inl Safe.unit
  let inlInnerSafe : Safe (.inl .unit :
      Val (.unit :: .real .all :: context) (.sum .unit (.real .all))) Set.univ :=
    Safe.inl Safe.unit
  let addSafe : Safe (.inr (.binary (.add rfl) (.var (.tail .head)) (.var .head)) :
      Val (.real .all :: .real .all :: context) (.sum .unit (.real .all))) Set.univ :=
    Safe.inr (Safe.binary (.add rfl) (Safe.var _) (Safe.var _))
  let rightWeakSafe : Safe (right.weaken (.real .all)) Set.univ :=
    Safe.rename right (Renaming.weaken (.real .all)) rightSafe
  let innerSafe : Safe (.valueSumCases (right.weaken (.real .all)) (.inl .unit)
      (.inr (.binary (.add rfl) (.var (.tail .head)) (.var .head)))) Set.univ :=
    Safe.valueSumCasesOn rightWeakSafe (Safe.safe_restrict _ (fun _ _ => trivial) inlInnerSafe)
      (Safe.safe_restrict _ (fun _ _ => trivial) addSafe)
  unfold logAddVal at safe ⊢
  rw [Safe.Values.valueSumCases_apply _ _ _ safe leftSafe inlSafe innerSafe input,
    Space.Operations.sumCases_apply]
  cases hl : Safe.Meaning.meaning left leftSafe input with
  | inl u =>
      cases u
      dsimp only
      rw [Safe.Rules.inl_apply _ inlSafe Safe.unit, Safe.Rules.unit_apply, expLog_inl,
        ENNReal.zero_mul]
  | inr a =>
      dsimp only
      rw [Safe.Values.valueSumCases_apply _ _ _ innerSafe rightWeakSafe inlInnerSafe addSafe
          (a, input),
        Space.Operations.sumCases_apply,
        Safe.Meaning.weaken right rightSafe rightWeakSafe a input]
      cases hr : Safe.Meaning.meaning right rightSafe input with
      | inl u =>
          cases u
          dsimp only
          rw [Safe.Rules.inl_apply _ inlInnerSafe Safe.unit, Safe.Rules.unit_apply, expLog_inl,
            ENNReal.mul_zero]
      | inr b =>
          dsimp only
          rw [Safe.Rules.inr_apply _ addSafe (Safe.binary (.add rfl) (Safe.var _) (Safe.var _)),
            Safe.Values.binary_apply (.add rfl) _ _ _ (Safe.var _) (Safe.var _),
            Safe.Values.var_apply, Safe.Values.var_apply, expLog_inr, expLog_inr, expLog_inr]
          exact expPos_add a b

/-- Add a strictly-positive real log-density `a : Val context ℝ` directly to an
extended log-density `b : Val context (Unit ⊕ ℝ)`. -/
def logAddPosVal {context : Ctx} (left : Val context (.real .all))
    (right : Val context (.sum .unit (.real .all))) :
    Val context (.sum .unit (.real .all)) :=
  ch% match right with
    | none => none
    | some y => some (left + y)

@[trust_claim] theorem logAddPosVal_pure {context : Ctx} {left : Val context (.real .all)}
    {right : Val context (.sum .unit (.real .all))}
    (leftPure : Core.Pure left) (rightPure : Core.Pure right) :
    Core.Pure (logAddPosVal left right) := by
  have leftWeakPure : Core.Pure (left.weaken (.real .all)) :=
    (Phrase.admitted_rename _ _).trans leftPure
  simp [logAddPosVal, Core.Pure, Phrase.admitted, leftWeakPure, rightPure, total_reads]

/-- `logAddPosVal` realizes `ENNReal` multiplication under `expPos` and `expLog`. -/
@[trust_claim] theorem expLog_logAddPosVal {context : Ctx}
    (left : Val context (.real .all)) (right : Val context (.sum .unit (.real .all)))
    (leftSafe : Safe left Set.univ) (rightSafe : Safe right Set.univ)
    (safe : Safe (logAddPosVal left right) Set.univ)
    (input : (environment context).Carrier) :
    expLog (Safe.Meaning.meaning (logAddPosVal left right) safe input) =
      ENNReal.mul (expPos (Safe.Meaning.meaning left leftSafe input))
        (expLog (Safe.Meaning.meaning right rightSafe input)) := by
  let inlSafe : Safe (.inl .unit : Val (.unit :: context) (.sum .unit (.real .all))) Set.univ :=
    Safe.inl Safe.unit
  let leftWeakSafe : Safe (left.weaken (.real .all)) Set.univ :=
    Safe.rename left (Renaming.weaken (.real .all)) leftSafe
  let inrSafe : Safe (.inr (.binary (.add rfl) (left.weaken (.real .all)) (.var .head)) :
      Val (.real .all :: context) (.sum .unit (.real .all))) Set.univ :=
    Safe.inr (Safe.binary (.add rfl) leftWeakSafe (Safe.var _))
  unfold logAddPosVal at safe ⊢
  rw [Safe.Values.valueSumCases_apply _ _ _ safe rightSafe inlSafe inrSafe input,
    Space.Operations.sumCases_apply]
  cases hr : Safe.Meaning.meaning right rightSafe input with
  | inl u =>
      cases u
      dsimp only
      rw [Safe.Rules.inl_apply _ inlSafe Safe.unit, Safe.Rules.unit_apply, expLog_inl,
        ENNReal.mul_zero]
  | inr b =>
      dsimp only
      rw [Safe.Rules.inr_apply _ inrSafe (Safe.binary (.add rfl) leftWeakSafe (Safe.var _)),
        Safe.Values.binary_apply (.add rfl) _ _ _ leftWeakSafe (Safe.var _),
        Safe.Meaning.weaken left leftSafe leftWeakSafe b input,
        Safe.Values.var_apply, expLog_inr, expLog_inr]
      exact expPos_add (Safe.Meaning.meaning left leftSafe input) b

end Exhibits

section Requests

variable {context : Ctx} {result : Ty} {X Y : Core.Law.QSpace}

/-- Delivery interface for strictly-positive log-densities as pure real values
`Val (result :: context) ℝ`, realizing a weight `w` by `exp(exhibit) = w`. -/
noncomputable def positiveLogScalarDelivery (encode : Hom X (environment context)) (result : Ty) :
    Core.Request.Interface (Hom (Space.product (space result) X) SFinite.weightSpace) where
  Exhibit := RealScalar (result :: context)
  realizes exhibit witness :=
    ∀ x value, expPos (exhibit.eval (value, encode x)) = witness (value, x)

/-- Delivery interface for general log-densities as pure extended values
`Val (result :: context) (Unit ⊕ ℝ)`, where `inl ()` denotes density `0` (`-∞`)
and `inr l` denotes density `exp(l) > 0`. -/
noncomputable def logScalarDelivery (encode : Hom X (environment context)) (result : Ty) :
    Core.Request.Interface (Hom (Space.product (space result) X) SFinite.weightSpace) where
  Exhibit := LogScalar (result :: context)
  realizes exhibit witness :=
    ∀ x value, expLog (exhibit.eval (value, encode x)) = witness (value, x)

/-- Request a strictly-positive log-density delivered as a pure `RealScalar`
(`Val (result :: context) ℝ`). -/
noncomputable abbrev positiveLogDensityAt (encode : Hom X (environment context)) (result : Ty)
    (reference : X.Carrier → SFinite.Law (space result)) :
    Core.Request (Core.Law.LawFamily (environment context) (space result)) :=
  densityWith (positiveLogScalarDelivery encode result) encode reference

/-- Request a general extended log-density delivered as a pure `LogScalar`
(`Val (result :: context) (Unit ⊕ ℝ)`). -/
noncomputable abbrev logDensityAt (encode : Hom X (environment context)) (result : Ty)
    (reference : X.Carrier → SFinite.Law (space result)) :
    Core.Request (Core.Law.LawFamily (environment context) (space result)) :=
  densityWith (logScalarDelivery encode result) encode reference

request_facts {
  key := ``positiveLogDensityAt
  category := some .exact }

request_facts {
  key := ``logDensityAt
  category := some .exact }

/-- Completed strictly-positive log-density `Answer` for `program` against
`reference`, delivering pure `Val (result :: context) ℝ`. -/
abbrev PositiveLogDensityAnswer {X : Core.Law.QSpace} {context : Ctx} {grade : Grade} {result : Ty}
    (program : Code context grade result) (reference : X.Carrier → SFinite.Law (space result))
    (encoding : Exact.Encoded.LawEncoding X context) :=
  Core.Law.LawAnswer (positiveLogDensityAt encoding.encode result reference) program

/-- Completed extended log-density `Answer` for `program` against `reference`,
delivering pure `Val (result :: context) (Unit ⊕ ℝ)`. -/
abbrev LogDensityAnswer {X : Core.Law.QSpace} {context : Ctx} {grade : Grade} {result : Ty}
    (program : Code context grade result) (reference : X.Carrier → SFinite.Law (space result))
    (encoding : Exact.Encoded.LawEncoding X context) :=
  Core.Law.LawAnswer (logDensityAt encoding.encode result reference) program

request_reading {
  key := ``positiveLogDensityAt
  answer := ``PositiveLogDensityAnswer
  constant := ``PositiveLogDensityAnswer
  programs := #[`program]
  explanation := "Pure real-valued log-density code whose exponential reconstructs the target measure against the stated reference at every parameter and point."
  reading := {
    noun := "a strictly positive log-density of `{program}`"
    run := "it computes a finite real log-density at each point without drawing"
    returns := "a real number `l : ℝ` whose exponential `exp(l)` is the density at `x : {value}`"
    gloss := "For each choice of its parameters θ, `{program}` denotes a measure on `{value}`, \
      written ⟦`{program}` θ⟧. At every point `x`, `exp(l)` is an exact strictly positive \
      density of ⟦`{program}` θ⟧ against the stated reference measure, keeping log-space \
      algorithms such as HMC and variational objectives numerically well-conditioned." } }

request_reading {
  key := ``logDensityAt
  answer := ``LogDensityAnswer
  constant := ``LogDensityAnswer
  programs := #[`program]
  explanation := "Pure extended log-density code returning `inl ()` where density is zero and `inr l` where density equals `exp(l)` against the stated reference."
  reading := {
    noun := "an extended log-density of `{program}`"
    run := "it computes either zero density (`inl ()`) or a finite log-density (`inr l`) at each point"
    returns := "an extended log-density `Unit ⊕ ℝ` at each point `x : {value}`"
    gloss := "For each choice of its parameters θ, `{program}` denotes a measure on `{value}`, \
      written ⟦`{program}` θ⟧. Evaluating `{answer}` at `x` returns `inl ()` where the \
      density vanishes and `inr l` where the density equals `exp(l)` against the stated \
      reference measure." } }

/-- Rank for embedding strictly-positive log-densities into general
`LogDensity` answers via `inr`. -/
def positiveToLogRank : Core.Rules.PolicyRank := { category := .exact, value := 1500 }

/-- Rank for the fallback rule converting any scalar `Density` answer to a
`LogDensity` answer via `toPositive?` and `log`. -/
def fallbackOfDensityRank : Core.Rules.PolicyRank := { category := .exact, value := 400 }

/-- Embed any strictly-positive log-density answer cleanly into `LogDensity`
via `inr` (no `exp`/`log` round-trip). -/
@[api rules, algorithm positiveToLogRank, macro_inline, trust_claim] def toLogDensity
    {encode : Hom X (environment context)} {reference : X.Carrier → SFinite.Law (space result)}
    {grade : Grade} {program : Code context grade result}
    (answer : Core.Law.LawAnswer (positiveLogDensityAt encode result reference) program) :
    Core.Law.LawAnswer (logDensityAt encode result reference) program where
  exhibit := answer.exhibit.toLogScalar
  holds := ⟨answer.target, answer.witness, answer.denotation, answer.satisfaction,
    fun x value => by
      change expLog (Safe.Meaning.meaning (.inr answer.exhibit.value)
          answer.exhibit.toLogScalar.safe (value, encode x)) = _
      rw [Safe.Rules.inr_apply answer.exhibit.value answer.exhibit.toLogScalar.safe
          answer.exhibit.safe (value, encode x), expLog_inr]
      exact answer.realization x value⟩

/-- Convert a strictly-positive log-density answer to a nonnegative scalar
`densityAt` answer via `exp`. -/
@[macro_inline, trust_claim] def posToDensityAt
    {encode : Hom X (environment context)} {reference : X.Carrier → SFinite.Law (space result)}
    {grade : Grade} {program : Code context grade result}
    (answer : Core.Law.LawAnswer (positiveLogDensityAt encode result reference) program) :
    Core.Law.LawAnswer (densityAt encode result reference) program where
  exhibit := answer.exhibit.toScalar
  holds := ⟨answer.target, answer.witness, answer.denotation, answer.satisfaction,
    fun x value => (answer.exhibit.toScalar_eval (value, encode x)).trans (answer.realization x value)⟩

/-- Convert a strictly-positive log-density answer to a `densityCodeAt` answer. -/
@[macro_inline, trust_claim] def posToDensityCodeAt
    {encode : Hom X (environment context)} {reference : X.Carrier → SFinite.Law (space result)}
    {grade : Grade} {program : Code context grade result}
    (answer : Core.Law.LawAnswer (positiveLogDensityAt encode result reference) program) :
    Core.Law.LawAnswer (densityCodeAt encode result reference) program :=
  scalarToCode (posToDensityAt answer)

/-- Convert a general `logDensityAt` answer to a nonnegative scalar `densityAt`
answer (`inl () ↦ 0`, `inr l ↦ exp l`). -/
@[macro_inline, trust_claim] def logToDensityAt
    {encode : Hom X (environment context)} {reference : X.Carrier → SFinite.Law (space result)}
    {grade : Grade} {program : Code context grade result}
    (answer : Core.Law.LawAnswer (logDensityAt encode result reference) program) :
    Core.Law.LawAnswer (densityAt encode result reference) program where
  exhibit := answer.exhibit.toScalar
  holds := ⟨answer.target, answer.witness, answer.denotation, answer.satisfaction,
    fun x value => (answer.exhibit.toScalar_eval (value, encode x)).trans (answer.realization x value)⟩

/-- Convert a general `logDensityAt` answer to a `densityCodeAt` answer. -/
@[macro_inline, trust_claim] def logToDensityCodeAt
    {encode : Hom X (environment context)} {reference : X.Carrier → SFinite.Law (space result)}
    {grade : Grade} {program : Code context grade result}
    (answer : Core.Law.LawAnswer (logDensityAt encode result reference) program) :
    Core.Law.LawAnswer (densityCodeAt encode result reference) program :=
  scalarToCode (logToDensityAt answer)

/-- General fallback rule: classify any existing scalar `Density` answer via
`toPositive?` and `log` to obtain an exact `LogDensity` answer. -/
@[api rules, algorithm fallbackOfDensityRank, macro_inline, trust_claim] def ofDensityAt
    {encode : Hom X (environment context)} {reference : X.Carrier → SFinite.Law (space result)}
    {grade : Grade} {program : Code context grade result}
    (answer : Core.Law.LawAnswer (densityAt encode result reference) program) :
    Core.Law.LawAnswer (logDensityAt encode result reference) program where
  exhibit := ⟨logOfWeightVal answer.exhibit.value, logOfWeightVal_pure answer.exhibit.executable⟩
  holds := ⟨answer.target, answer.witness, answer.denotation, answer.satisfaction,
    fun x value =>
      (expLog_logOfWeightVal answer.exhibit.value answer.exhibit.safe _ (value, encode x)).trans
        (answer.realization x value)⟩

/-- Convert any first-order `Exact.Encoded.ChurchDensityAnswer` into a QBS
`LogDensity` answer via `Density.Kernel.toLaw` and `ofDensityAt`. -/
@[macro_inline, trust_claim] noncomputable def ofChurchDensityAnswer {α : Type}
    {source : Measure.Space α} {env : Ch.Carrier.Space.FirstOrderContext context}
    {resOrder : Syntax.FirstOrder result} {grade : Grade} {program : Code context grade result}
    {reference : Kernel source resOrder.space}
    {encoding : Exact.Encoded.Encoding source env}
    (answer : Exact.Encoded.ChurchDensityAnswer source env resOrder grade program reference encoding)
    (referenceFinite : ∀ a, Measure.SFinite (reference a)) :
    Core.Law.LawAnswer
      (logDensityAt (Exact.Encoded.lawEncoding encoding.measurable) result
        (Density.Kernel.lawReference resOrder reference referenceFinite))
      program :=
  ofDensityAt (Density.Kernel.toLaw answer referenceFinite)

/-- The density witness of a `positiveLogDensityAt` answer is everywhere
strictly positive (nonzero). -/
@[trust_claim] theorem pos_witness_ne_zero {encode : Hom X (environment context)}
    {reference : X.Carrier → SFinite.Law (space result)} {grade : Grade}
    {program : Code context grade result}
    (answer : Core.Law.LawAnswer (positiveLogDensityAt encode result reference) program)
    (x : X.Carrier) (value : (space result).Carrier) :
    Hom.apply answer.witness (value, x) ≠ ENNReal.zero := by
  rw [← answer.realization x value]
  exact expPos_ne_zero _

/-- The exhibit of a `positiveLogDensityAt` answer evaluates to the exact
logarithm of its witness density. -/
@[trust_claim] theorem pos_eval_eq_log {encode : Hom X (environment context)}
    {reference : X.Carrier → SFinite.Law (space result)} {grade : Grade}
    {program : Code context grade result}
    (answer : Core.Law.LawAnswer (positiveLogDensityAt encode result reference) program)
    (x : X.Carrier) (value : (space result).Carrier) :
    (answer.exhibit.eval (value, encode x)).val =
      logIntegral (Hom.apply answer.witness (value, x)).toReal := by
  rw [← answer.realization x value, log_expPos_toReal]

/-- Whenever a `logDensityAt` exhibit evaluates to `inr l`, `l` is the exact
logarithm of the witness density. -/
@[trust_claim] theorem log_eval_inr_eq_log {encode : Hom X (environment context)}
    {reference : X.Carrier → SFinite.Law (space result)} {grade : Grade}
    {program : Code context grade result}
    (answer : Core.Law.LawAnswer (logDensityAt encode result reference) program)
    (x : X.Carrier) (value : (space result).Carrier) {l : (space (.real .all)).Carrier}
    (isInr : answer.exhibit.eval (value, encode x) = .inr l) :
    l.val = logIntegral (Hom.apply answer.witness (value, x)).toReal := by
  have real := answer.realization x value
  rw [isInr, expLog_inr] at real
  rw [← real, log_expPos_toReal]

/-- A `logDensityAt` exhibit evaluates to `inl ()` if and only if the witness
density is zero. -/
@[trust_claim] theorem log_eval_inl_iff_zero {encode : Hom X (environment context)}
    {reference : X.Carrier → SFinite.Law (space result)} {grade : Grade}
    {program : Code context grade result}
    (answer : Core.Law.LawAnswer (logDensityAt encode result reference) program)
    (x : X.Carrier) (value : (space result).Carrier) :
    answer.exhibit.eval (value, encode x) = .inl () ↔
      Hom.apply answer.witness (value, x) = ENNReal.zero := by
  rw [← answer.realization x value]
  exact (expLog_eq_zero_iff _).symm

/-- Reindex a strictly-positive log-density answer along any parameter map
factoring through its encoding. -/
@[macro_inline, trust_claim] def posReindex (along : Hom Y X)
    {encode : Hom X (environment context)} {encode' : Hom Y (environment context)}
    (same : ∀ y, encode (along y) = encode' y)
    {reference : X.Carrier → SFinite.Law (space result)} {grade : Grade}
    {program : Code context grade result}
    (answer : Core.Law.LawAnswer (positiveLogDensityAt encode result reference) program) :
    Core.Law.LawAnswer
      (positiveLogDensityAt encode' result fun y => reference (along y)) program where
  exhibit := answer.exhibit
  holds := ⟨answer.target, reindexWeight along answer.witness, answer.denotation,
    Density.Law.reindex_satisfies along same answer.satisfaction,
    fun y value =>
      (congrArg (fun pt => expPos (answer.exhibit.eval (value, pt))) (same y)).symm.trans
        (answer.realization (along y) value)⟩

/-- Reindex an extended log-density answer along any parameter map factoring
through its encoding. -/
@[macro_inline, trust_claim] def logReindex (along : Hom Y X)
    {encode : Hom X (environment context)} {encode' : Hom Y (environment context)}
    (same : ∀ y, encode (along y) = encode' y)
    {reference : X.Carrier → SFinite.Law (space result)} {grade : Grade}
    {program : Code context grade result}
    (answer : Core.Law.LawAnswer (logDensityAt encode result reference) program) :
    Core.Law.LawAnswer
      (logDensityAt encode' result fun y => reference (along y)) program where
  exhibit := answer.exhibit
  holds := ⟨answer.target, reindexWeight along answer.witness, answer.denotation,
    Density.Law.reindex_satisfies along same answer.satisfaction,
    fun y value =>
      (congrArg (fun pt => expLog (answer.exhibit.eval (value, pt))) (same y)).symm.trans
        (answer.realization (along y) value)⟩

/-- Weaken a strictly-positive log-density answer beneath an unused binder. -/
@[macro_inline, trust_claim] def posWeaken (bound : Ty)
    {encode : Hom X (environment context)}
    {reference : X.Carrier → SFinite.Law (space result)} {grade : Grade}
    {program : Code context grade result}
    (answer : Core.Law.LawAnswer (positiveLogDensityAt encode result reference) program) :
    Core.Law.LawAnswer
      (positiveLogDensityAt (Space.productMap (Hom.identity (space bound)) encode) result
        fun point : (Space.product (space bound) X).Carrier => reference point.2)
      (program.weaken bound) where
  exhibit :=
    ⟨answer.exhibit.value.rename (Renaming.lift (Renaming.weaken bound)),
      (answer.exhibit.value.admitted_rename _).trans answer.exhibit.executable⟩
  holds := by
    obtain ⟨safe, denotes⟩ := (Core.Law.sem_churchLaw_iff _ _).mp answer.denotation
    refine ⟨Hom.comp answer.target (Space.second _ _), weakenWeight bound answer.witness, ?_,
      weaken_satisfies bound answer.satisfaction, fun point value => ?_⟩
    · refine ⟨Safe.rename _ _ safe, Hom.ext fun input => ?_⟩
      rw [denotes]
      exact congrArg _ (Safe.Meaning.weaken program safe _ input.1 input.2).symm
    · refine Eq.trans ?_ (answer.realization point.2 value)
      exact congrArg expPos
        (Safe.Meaning.rename_at answer.exhibit.value answer.exhibit.safe _ _ _ _
          (lookup_liftWeaken bound value point.1 (encode point.2)))

/-- Weaken an extended log-density answer beneath an unused binder. -/
@[macro_inline, trust_claim] def logWeaken (bound : Ty)
    {encode : Hom X (environment context)}
    {reference : X.Carrier → SFinite.Law (space result)} {grade : Grade}
    {program : Code context grade result}
    (answer : Core.Law.LawAnswer (logDensityAt encode result reference) program) :
    Core.Law.LawAnswer
      (logDensityAt (Space.productMap (Hom.identity (space bound)) encode) result
        fun point : (Space.product (space bound) X).Carrier => reference point.2)
      (program.weaken bound) where
  exhibit :=
    ⟨answer.exhibit.value.rename (Renaming.lift (Renaming.weaken bound)),
      (answer.exhibit.value.admitted_rename _).trans answer.exhibit.executable⟩
  holds := by
    obtain ⟨safe, denotes⟩ := (Core.Law.sem_churchLaw_iff _ _).mp answer.denotation
    refine ⟨Hom.comp answer.target (Space.second _ _), weakenWeight bound answer.witness, ?_,
      weaken_satisfies bound answer.satisfaction, fun point value => ?_⟩
    · refine ⟨Safe.rename _ _ safe, Hom.ext fun input => ?_⟩
      rw [denotes]
      exact congrArg _ (Safe.Meaning.weaken program safe _ input.1 input.2).symm
    · refine Eq.trans ?_ (answer.realization point.2 value)
      exact congrArg expLog
        (Safe.Meaning.rename_at answer.exhibit.value answer.exhibit.safe _ _ _ _
          (lookup_liftWeaken bound value point.1 (encode point.2)))

/-- Lift a probability program's strictly-positive log-density answer to the
s-finite grade. -/
@[macro_inline, trust_claim] def liftPosAt {encode : Hom X (environment context)}
    {reference : X.Carrier → SFinite.Law (space result)}
    {program : Code context .prob result}
    (answer : Core.Law.LawAnswer (positiveLogDensityAt encode result reference) program) :
    Core.Law.LawAnswer (positiveLogDensityAt encode result reference) program.lift where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨safe, denotes⟩ := (Core.Law.sem_churchLaw_iff program answer.target).mp answer.denotation
    refine ⟨_, answer.witness, Core.Law.lawDenotation program.lift (Safe.lift safe), fun x => ?_,
      answer.realization⟩
    have liftEq : Safe.Meaning.meaning program.lift (Safe.lift safe) (encode x) =
        SFinite.ofProbability (Safe.Meaning.meaning program safe (encode x)) :=
      (Safe.Meaning.meaning_apply _ _ _).trans
        ((Safe.lift_apply program (Safe.lift safe) ⟨encode x, trivial⟩).trans
          (congrArg _ (Safe.Meaning.meaning_apply _ _ _).symm))
    have sat := answer.satisfaction x
    rw [denotes] at sat
    exact liftEq.trans sat

/-- Lift a probability program's extended log-density answer to the s-finite
grade. -/
@[macro_inline, trust_claim] def liftLogAt {encode : Hom X (environment context)}
    {reference : X.Carrier → SFinite.Law (space result)}
    {program : Code context .prob result}
    (answer : Core.Law.LawAnswer (logDensityAt encode result reference) program) :
    Core.Law.LawAnswer (logDensityAt encode result reference) program.lift where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨safe, denotes⟩ := (Core.Law.sem_churchLaw_iff program answer.target).mp answer.denotation
    refine ⟨_, answer.witness, Core.Law.lawDenotation program.lift (Safe.lift safe), fun x => ?_,
      answer.realization⟩
    have liftEq : Safe.Meaning.meaning program.lift (Safe.lift safe) (encode x) =
        SFinite.ofProbability (Safe.Meaning.meaning program safe (encode x)) :=
      (Safe.Meaning.meaning_apply _ _ _).trans
        ((Safe.lift_apply program (Safe.lift safe) ⟨encode x, trivial⟩).trans
          (congrArg _ (Safe.Meaning.meaning_apply _ _ _).symm))
    have sat := answer.satisfaction x
    rw [denotes] at sat
    exact liftEq.trans sat

/-- Pull a strictly-positive log-density answer over parameter context `Δ` back
along any pure substitution `sub : Substitution Δ context` into an arbitrary
context. -/
@[macro_inline, trust_claim] def substPosAt {Δ : Ctx} {encode : Hom X (environment context)}
    {grade : Grade} {program : Code Δ grade result} {ref : SFinite.Law (space result)}
    (base : Core.Law.LawAnswer
      (positiveLogDensityAt (Hom.identity (environment Δ)) result (fun _ => ref)) program)
    (sub : Substitution Δ context)
    (subPure : ∀ {t : Ty} (v : Var Δ t), Core.Pure (sub v)) :
    Core.Law.LawAnswer (positiveLogDensityAt encode result (fun _ => ref))
      (program.subst sub) where
  exhibit :=
    ⟨base.exhibit.value.subst (Substitution.lift sub),
      Phrase.admitted_subst _ (Density.Combinators.substLift_admitted subPure)
        base.exhibit.executable⟩
  holds := by
    obtain ⟨safe, denotes⟩ := (Core.Law.sem_churchLaw_iff program base.target).mp base.denotation
    let subSafe : ∀ {t : Ty} (v : Var Δ t), Safe (sub v) Set.univ :=
      fun v => Safe.of_pure (subPure v) Set.univ
    let along := Hom.comp (Safe.Images.argumentMap sub subSafe) encode
    have progSubstSafe := Safe.subst program sub subSafe safe
    let baseWitness : Hom (Space.product (space result) (environment Δ)) SFinite.weightSpace :=
      base.witness
    refine ⟨_, reindexWeight along baseWitness, Core.Law.lawDenotation _ progSubstSafe,
      fun x => ?_, fun x value => ?_⟩
    · have subEq := Safe.Images.subst_apply program safe sub subSafe (encode x)
      have baseSat := base.satisfaction (along x)
      rw [denotes] at baseSat
      change Space.Monad.Laws.embed grade (space result)
          (Safe.Meaning.meaning (program.subst sub) progSubstSafe (encode x)) = _
      rw [subEq, sectionWeight_reindex]
      exact baseSat
    · have valEq := Safe.Images.subst_lift_apply base.exhibit.value base.exhibit.safe sub subSafe
        value (encode x)
      exact (congrArg expPos valEq).trans (base.realization (along x) value)

/-- Pull an extended log-density answer over parameter context `Δ` back along
any pure substitution `sub : Substitution Δ context` into an arbitrary context. -/
@[macro_inline, trust_claim] def substLogAt {Δ : Ctx} {encode : Hom X (environment context)}
    {grade : Grade} {program : Code Δ grade result} {ref : SFinite.Law (space result)}
    (base : Core.Law.LawAnswer
      (logDensityAt (Hom.identity (environment Δ)) result (fun _ => ref)) program)
    (sub : Substitution Δ context)
    (subPure : ∀ {t : Ty} (v : Var Δ t), Core.Pure (sub v)) :
    Core.Law.LawAnswer (logDensityAt encode result (fun _ => ref))
      (program.subst sub) where
  exhibit :=
    ⟨base.exhibit.value.subst (Substitution.lift sub),
      Phrase.admitted_subst _ (Density.Combinators.substLift_admitted subPure)
        base.exhibit.executable⟩
  holds := by
    obtain ⟨safe, denotes⟩ := (Core.Law.sem_churchLaw_iff program base.target).mp base.denotation
    let subSafe : ∀ {t : Ty} (v : Var Δ t), Safe (sub v) Set.univ :=
      fun v => Safe.of_pure (subPure v) Set.univ
    let along := Hom.comp (Safe.Images.argumentMap sub subSafe) encode
    have progSubstSafe := Safe.subst program sub subSafe safe
    let baseWitness : Hom (Space.product (space result) (environment Δ)) SFinite.weightSpace :=
      base.witness
    refine ⟨_, reindexWeight along baseWitness, Core.Law.lawDenotation _ progSubstSafe,
      fun x => ?_, fun x value => ?_⟩
    · have subEq := Safe.Images.subst_apply program safe sub subSafe (encode x)
      have baseSat := base.satisfaction (along x)
      rw [denotes] at baseSat
      change Space.Monad.Laws.embed grade (space result)
          (Safe.Meaning.meaning (program.subst sub) progSubstSafe (encode x)) = _
      rw [subEq, sectionWeight_reindex]
      exact baseSat
    · have valEq := Safe.Images.subst_lift_apply base.exhibit.value base.exhibit.safe sub subSafe
        value (encode x)
      exact (congrArg expLog valEq).trans (base.realization (along x) value)

end Requests

end RePPL.Inference.Density.Log

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
