module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Exact.Enumerate.Walk.Basic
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

namespace RePPL.Inference.Exact.Inner.Runtime

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Ch.Meaning.Safe.FirstOrder Probability.Measure Probability.Real
open _root_.RePPL.Inference.Exact.Enumerate.Universe (letIn letIn_pure eval_letIn)

variable (ops : Enumerate.ListOps.Carrier) {context : Ctx} {ty : Ty}

def integralCode (code : Val context (Enumerate.Walk.Accum ops ty))
    (test : Val (ty :: context) (.real .nonneg)) : Val context (.real .nonneg) :=
  ch% let rows := Enumerate.Walk.startCode ops code; Enumerate.Walk.carrierExpect ops test

theorem integralCode_pure {code : Val context (Enumerate.Walk.Accum ops ty)}
    {test : Val (ty :: context) (.real .nonneg)} (total : ty.total = true)
    (codePure : Core.Pure code) (testPure : Core.Pure test) :
    Core.Pure (integralCode ops code test) :=
  letIn_pure (ops.total total) rfl (Enumerate.Walk.startCode_pure ops total codePure)
    (Enumerate.Walk.carrierExpect_pure ops total testPure)

theorem integralCode_eval {code : Val context (Enumerate.Walk.Accum ops ty)}
    {test : Val (ty :: context) (.real .nonneg)} (total : ty.total = true)
    (codePure : Core.Pure code) (testPure : Core.Pure test) (input : Env base context) :
    (integralCode ops code test).eval base (integralCode_pure ops total codePure testPure) input =
      NNReal.additiveLaws.listSum
        ((ops.read ((Enumerate.Walk.startCode ops code).eval base
            (Enumerate.Walk.startCode_pure ops total codePure) input)).map
          fun row => NNReal.mul row.2 (test.eval base testPure (row.1, input))) := by
  exact (eval_letIn base (integralCode_pure ops total codePure testPure)
      (Enumerate.Walk.startCode_pure ops total codePure)
      (Enumerate.Walk.carrierExpect_pure ops total testPure) input).trans
    (Enumerate.Walk.eval_carrierExpect ops total testPure _ input)

@[trust_claim] theorem integralCode_correct {grade : Grade} {source : Code context grade ty}
    {code : Val context (Enumerate.Walk.Accum ops ty)}
    (emits : Enumerate.Walk.Emits ops source code) (environment : FirstOrderContext context)
    (result : FirstOrder ty) {test : Val (ty :: context) (.real .nonneg)}
    (testPure : Core.Pure test) :
    ∃ meaning : FirstOrderInterpretation environment result source,
      ∀ input,
        ENNReal.finite ((integralCode ops code test).eval base
            (integralCode_pure ops result.total emits.pure testPure) input) =
          lintegral (meaning.kernel input)
            (fun value => ENNReal.finite (test.eval base testPure (value, input))) := by
  obtain ⟨meaning, law⟩ := emits.sound environment result
  refine ⟨meaning, fun input => ?_⟩
  have measured := Enumerate.Walk.measure_start ops result.total emits.pure input (law input)
  rw [← measured, Enumerate.Discrete.lintegral_rows result]
  rw [integralCode_eval ops result.total emits.pure testPure]
  rw [NNReal.additiveLaws.listSum_map_hom ENNReal.additiveLaws ENNReal.finite rfl (fun _ _ => rfl)]
  exact congrArg ENNReal.additiveLaws.listSum
    (List.map_congr_left fun _ _ => ENNReal.finite_mul_finite _ _)

def totalCode (code : Val context (Enumerate.Walk.Accum ops ty)) : Val context (.real .nonneg) :=
  integralCode ops code (ch% 1)

theorem totalCode_pure {code : Val context (Enumerate.Walk.Accum ops ty)} (total : ty.total = true)
    (pure : Core.Pure code) : Core.Pure (totalCode ops code) :=
  integralCode_pure ops total pure rfl

@[trust_claim] theorem totalCode_correct {grade : Grade} {source : Code context grade ty}
    {code : Val context (Enumerate.Walk.Accum ops ty)}
    (emits : Enumerate.Walk.Emits ops source code) (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    ∃ meaning : FirstOrderInterpretation environment result source,
      ∀ input,
        ENNReal.finite
            ((totalCode ops code).eval base (totalCode_pure ops result.total emits.pure) input) =
          meaning.kernel input Set.univ := by
  obtain ⟨meaning, law⟩ := integralCode_correct ops emits environment result (test := (.rat .nonneg ⟨1, rfl⟩)) rfl
  refine ⟨meaning, fun input => (law input).trans ?_⟩
  simp only [phrase_eval, lintegral_const]
  change (ENNReal.finite (NNReal.ofRat 1 (by decide))).mul _ = _
  rw [NNReal.ofRat_one]
  exact ENNReal.one_mul _

def pointCode (code : Val context (Enumerate.Walk.Accum ops ty))
    (test : Val (ty :: context) .bool) : Val context (.real .nonneg) :=
  integralCode ops code (ch% if test then 1 else 0)

theorem pointCode_pure {code : Val context (Enumerate.Walk.Accum ops ty)}
    {test : Val (ty :: context) .bool} (total : ty.total = true) (codePure : Core.Pure code)
    (testPure : Core.Pure test) : Core.Pure (pointCode ops code test) :=
  integralCode_pure ops total codePure (by simp [Core.Pure, Phrase.admitted, testPure])

@[trust_claim] theorem pointCode_correct {grade : Grade} {source : Code context grade ty}
    {code : Val context (Enumerate.Walk.Accum ops ty)}
    (emits : Enumerate.Walk.Emits ops source code) (environment : FirstOrderContext context)
    (result : FirstOrder ty) {test : Val (ty :: context) .bool} (testPure : Core.Pure test)
    (point : Env base context → ty.denote base)
    (tests : ∀ input value, test.eval base testPure (value, input) = true ↔ value = point input) :
    ∃ meaning : FirstOrderInterpretation environment result source,
      ∀ input,
        ENNReal.finite ((pointCode ops code test).eval base
            (pointCode_pure ops result.total emits.pure testPure) input) =
          meaning.kernel input (Set.singleton (point input)) := by
  obtain ⟨meaning, law⟩ := integralCode_correct ops emits environment result
    (test := .ite test ((.rat .nonneg ⟨1, rfl⟩)) ((.rat .nonneg ⟨0, rfl⟩)))
    (by simp [Core.Pure, Phrase.admitted, testPure])
  refine ⟨meaning, fun input => (law input).trans ?_⟩
  rw [apply_eq_lintegral_indicator _ (result.singleton_measurable (point input))]
  apply lintegral_congr
  intro value
  classical
  simp only [phrase_eval]
  split
  · rename_i accepted
    have member : Set.singleton (point input) value := (tests input value).mp accepted
    simp only [ennrealIndicator, ennrealPiecewise, ite_eq_left member]
    exact congrArg ENNReal.finite NNReal.ofRat_one
  · rename_i refused
    have different : ¬Set.singleton (point input) value := fun equal =>
      Bool.false_ne_true (refused.symm.trans ((tests input value).mpr equal))
    simp only [ennrealIndicator, ennrealPiecewise, ite_eq_right different]
    exact congrArg ENNReal.finite NNReal.ofRat_zero

def discretePointCode (space : Enumerate.Discrete ty)
    (code : Val context (Enumerate.Walk.Accum ops ty)) (point : Val context ty) :
    Val context (.real .nonneg) :=
  pointCode ops code (space.eqCode (ch% value ⊢ value) (point.weaken ty))

theorem discretePointCode_pure (space : Enumerate.Discrete ty)
    {code : Val context (Enumerate.Walk.Accum ops ty)} {point : Val context ty}
    (codePure : Core.Pure code) (pointPure : Core.Pure point) :
    Core.Pure (discretePointCode ops space code point) :=
  pointCode_pure ops space.ty_total codePure
    (space.eqCode_pure (show Core.Pure (.var .head : Val (ty :: context) ty) from space.ty_total)
      ((Phrase.admitted_rename _ _).trans pointPure))

@[trust_claim] theorem discretePointCode_correct (space : Enumerate.Discrete ty) {grade : Grade}
    {source : Code context grade ty} {code : Val context (Enumerate.Walk.Accum ops ty)}
    (emits : Enumerate.Walk.Emits ops source code) (environment : FirstOrderContext context)
    {point : Val context ty} (pointPure : Core.Pure point) :
    ∃ meaning : FirstOrderInterpretation environment space.firstOrder source,
      ∀ input,
        ENNReal.finite ((discretePointCode ops space code point).eval base
            (discretePointCode_pure ops space emits.pure pointPure) input) =
          meaning.kernel input (Set.singleton (point.eval base pointPure input)) := by
  apply pointCode_correct ops emits environment space.firstOrder
    (test := space.eqCode (.var .head) (point.weaken ty))
    (space.eqCode_pure (show Core.Pure (.var .head : Val (ty :: context) ty) from space.ty_total)
      ((Phrase.admitted_rename _ _).trans pointPure))
    (fun input => point.eval base pointPure input)
  intro input value
  simp only [Phrase.weaken]
  rw [space.eval_eqCode base
      (show Core.Pure (.var .head : Val (ty :: context) ty) from space.ty_total)
      ((Phrase.admitted_rename point (Renaming.weaken ty)).trans pointPure)]
  have weakened := Enumerate.Universe.eval_weaken base point
    ((Phrase.admitted_rename point (Renaming.weaken ty)).trans pointPure) value input
  simp only [Phrase.weaken] at weakened
  rw [weakened]
  simp only [phrase_eval, Var.get]
  exact space.equal_iff base value (point.eval base pointPure input)

end RePPL.Inference.Exact.Inner.Runtime

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
