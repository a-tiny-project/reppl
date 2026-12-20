module

public import RePPL.Ch.Surface.Derived.FixWithin
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Meaning.Safe.Promote
public import RePPL.Ch.Meaning.Fix.Law
public import RePPL.Ch.Meaning.Fix.Instantiation
public import Probability.QuasiBorel.SFinite.Iteration.Bounds
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fix.Within

open Probability Probability.QuasiBorel

variable {context : Syntax.Core.Ctx} {state result : Syntax.Type.Ty}
  {body : Syntax.Core.Code (state :: .arrow state (.thunk .sfin result) :: context) .sfin result}

@[trust_claim] theorem unrolled_safe (bodySafe : Safe body Measure.Set.univ) :
    ∀ fuel, Safe (Syntax.Core.Code.unrolled body fuel) Measure.Set.univ
  | 0 => Safe.lam (Safe.thunk Safe.fail)
  | fuel + 1 => Safe.app (Safe.lam (Safe.lam (Safe.thunk bodySafe))) (unrolled_safe bodySafe fuel)

@[trust_claim] theorem fixWithin_safe {init : Syntax.Core.Val context state}
    (initSafe : Safe init Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ) (fuel : Nat) :
    Safe (Syntax.Core.Code.fixWithin fuel init body) Measure.Set.univ :=
  Safe.force (Safe.app (unrolled_safe bodySafe fuel) initSafe)

@[trust_claim] theorem unrolled_zero (bodySafe : Safe body Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier)
    (initial : (Space.Types.space state).Carrier) :
    Safe.Meaning.meaning (Syntax.Core.Code.unrolled body 0) (unrolled_safe bodySafe 0) input
        initial = SFinite.zero (Space.Types.space result) := by
  change Safe.Meaning.meaning (.lam (.thunk (.fail : Syntax.Core.Code (state :: context) .sfin result)))
    (Safe.lam (Safe.thunk Safe.fail)) input initial = _
  rw [Safe.Values.lam_apply _ _ (Safe.thunk Safe.fail), Safe.Values.thunk_apply _ _ Safe.fail,
    Safe.Promote.fail_apply]

@[trust_claim] theorem unrolled_succ (bodySafe : Safe body Measure.Set.univ) (fuel : Nat)
    (input : (Space.Types.environment context).Carrier)
    (initial : (Space.Types.space state).Carrier) :
    Safe.Meaning.meaning (Syntax.Core.Code.unrolled body (fuel + 1))
        (unrolled_safe bodySafe (fuel + 1)) input initial =
      Safe.Meaning.meaning body bodySafe
        (initial,
          (Safe.Meaning.meaning (Syntax.Core.Code.unrolled body fuel) (unrolled_safe bodySafe fuel)
              input,
            input)) := by
  change Safe.Meaning.meaning (.app (.lam (.lam (.thunk body))) (Syntax.Core.Code.unrolled body fuel))
    (Safe.app (Safe.lam (Safe.lam (Safe.thunk bodySafe))) (unrolled_safe bodySafe fuel))
    input initial = _
  rw [Safe.Values.app_apply _ _ _ (Safe.lam (Safe.lam (Safe.thunk bodySafe)))
      (unrolled_safe bodySafe fuel),
    Safe.Values.lam_apply _ _ (Safe.lam (Safe.thunk bodySafe)),
    Safe.Values.lam_apply _ _ (Safe.thunk bodySafe), Safe.Values.thunk_apply _ _ bodySafe]

@[trust_claim] theorem fixWithin_apply (fuel : Nat) (init : Syntax.Core.Val context state)
    (initSafe : Safe init Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (Syntax.Core.Code.fixWithin fuel init body)
        (fixWithin_safe initSafe bodySafe fuel) input =
      Safe.Meaning.meaning (Syntax.Core.Code.unrolled body fuel) (unrolled_safe bodySafe fuel) input
        (Safe.Meaning.meaning init initSafe input) := by
  change Safe.Meaning.meaning (.force (.app (Syntax.Core.Code.unrolled body fuel) init))
    (Safe.force (Safe.app (unrolled_safe bodySafe fuel) initSafe)) input = _
  rw [Safe.Values.force_apply _ _ (Safe.app (unrolled_safe bodySafe fuel) initSafe),
    Safe.Values.app_apply _ _ _ (unrolled_safe bodySafe fuel) initSafe]

variable {stateOut : Syntax.FirstOrder state} {evidence : Carrier.Space.FirstOrderContext context}
  {out : Syntax.FirstOrder result}

@[trust_claim] theorem unrolled_eq_unroll
    (reading : Kernel.KernelRead stateOut evidence out Kernel.Built.root body out)
    (bodySafe : Safe body Measure.Set.univ) (fuel : Nat)
    (input : (Space.Types.environment context).Carrier)
    (initial : (Space.Types.space state).Carrier) :
    Safe.Meaning.meaning (Syntax.Core.Code.unrolled body fuel) (unrolled_safe bodySafe fuel) input
        initial =
      SFinite.unroll (Law.fixOperator body Measure.Set.univ reading.fixReads) fuel
        ⟨(initial, input), trivial⟩ := by
  obtain ⟨_, step⟩ := reading.operator_specializes
  induction fuel generalizing input initial with
  | zero =>
      rw [unrolled_zero bodySafe]
      rfl
  | succ fuel induction =>
      rw [unrolled_succ bodySafe, SFinite.unroll, step]
      congr 2
      have calls : Safe.Meaning.meaning (Syntax.Core.Code.unrolled body fuel)
            (unrolled_safe bodySafe fuel) input =
          Instantiation.againAt
            (SFinite.unroll (Law.fixOperator body Measure.Set.univ reading.fixReads) fuel)
            input := by
        apply Hom.ext
        intro value
        exact induction input value
      exact congrArg (fun recursion => (recursion, input)) calls

@[trust_claim] theorem fixWithin_eq_unroll
    (reading : Kernel.KernelRead stateOut evidence out Kernel.Built.root body out) (fuel : Nat)
    (init : Syntax.Core.Val context state) (initSafe : Safe init Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (Syntax.Core.Code.fixWithin fuel init body)
        (fixWithin_safe initSafe bodySafe fuel) input =
      SFinite.unroll (Law.fixOperator body Measure.Set.univ reading.fixReads) fuel
        ⟨(Safe.Meaning.meaning init initSafe input, input), trivial⟩ := by
  rw [fixWithin_apply fuel init initSafe bodySafe input]
  exact unrolled_eq_unroll reading bodySafe fuel input _

@[trust_claim] theorem fixWithin_mono
    (reading : Kernel.KernelRead stateOut evidence out Kernel.Built.root body out)
    {first second : Nat} (ordered : first ≤ second) (init : Syntax.Core.Val context state)
    (initSafe : Safe init Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier)
    {set : Measure.Set (Space.Types.space result).Carrier}
    (measurable : (Space.Types.space result).toMeasurable.Measurable set) :
    Real.ENNReal.le
      ((Safe.Meaning.meaning (Syntax.Core.Code.fixWithin first init body)
          (fixWithin_safe initSafe bodySafe first) input).val
        set)
      ((Safe.Meaning.meaning (Syntax.Core.Code.fixWithin second init body)
          (fixWithin_safe initSafe bodySafe second) input).val
        set) := by
  rw [fixWithin_eq_unroll reading first init initSafe bodySafe input,
    fixWithin_eq_unroll reading second init initSafe bodySafe input]
  exact SFinite.unroll_le _ ordered _ set @measurable

@[trust_claim] theorem fixWithin_sup
    (reading : Kernel.KernelRead stateOut evidence out Kernel.Built.root body out)
    (init : Syntax.Core.Val context state) (initSafe : Safe init Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (input : (Space.Types.environment context).Carrier)
    {set : Measure.Set (Space.Types.space result).Carrier}
    (measurable : (Space.Types.space result).toMeasurable.Measurable set) :
    (Safe.Meaning.meaning (.fix init body) (reading.fix_safe initSafe) input).val set =
      Real.ENNReal.iSup (fun fuel =>
        (Safe.Meaning.meaning (Syntax.Core.Code.fixWithin fuel init body)
            (fixWithin_safe initSafe bodySafe fuel) input).val
          set) := by
  have start : Law.fixStart (invariant := (Measure.Set.univ : Safe.Invariant state context))
        initSafe (fun _ => trivial) (Safe.Region.everywhere context input) =
      ⟨(Safe.Meaning.meaning init initSafe input, input), trivial⟩ := by
    have initialEqual := (congrArg
        (fun reading : Hom (Safe.Region.space (Measure.Set.univ : Safe.Region context))
          (Space.Types.space state) =>
            reading (Safe.Region.everywhere context input))
        (Safe.meaningOn_eq_get init Measure.Set.univ initSafe)).symm.trans
      (Safe.Meaning.meaningOn_eq_meaning init initSafe initSafe
        (Safe.Region.everywhere context input))
    exact Subtype.ext (Prod.ext initialEqual (Eq.refl input))
  refine (congrArg (fun law : SFinite.Law (Space.Types.space result) => law.val set)
      (Safe.Meaning.meaning_apply (.fix init body) (reading.fix_safe initSafe) input)).trans
    ?_
  refine (Law.fix_apply (reading.fix_safe initSafe) Measure.Set.univ initSafe (fun _ => trivial)
      reading.fixReads (Safe.Region.everywhere context input) measurable).trans
    ?_
  apply congrArg Real.ENNReal.iSup
  funext fuel
  rw [fixWithin_eq_unroll reading fuel init initSafe bodySafe input]
  exact congrArg
    (fun point =>
      (SFinite.unroll (Law.fixOperator body Measure.Set.univ reading.fixReads) fuel point).val set)
    start

@[trust_claim] theorem fixWithin_mass_le_one
    (reading : Kernel.KernelRead stateOut evidence out Kernel.Built.root body out)
    (preserves : ∀ family,
      SFinite.MassBound family →
        SFinite.MassBound
          ((Law.fixOperator body Measure.Set.univ reading.fixReads).operator family))
    (fuel : Nat) (init : Syntax.Core.Val context state) (initSafe : Safe init Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (input : (Space.Types.environment context).Carrier) :
    Real.ENNReal.le
      ((Safe.Meaning.meaning (Syntax.Core.Code.fixWithin fuel init body)
          (fixWithin_safe initSafe bodySafe fuel) input).val
        Measure.Set.univ)
      Real.ENNReal.one := by
  rw [fixWithin_eq_unroll reading fuel init initSafe bodySafe input]
  exact SFinite.unroll_mass_le_one _ preserves fuel _

@[trust_claim] theorem fixWithin_exact_within
    (reading : Kernel.KernelRead stateOut evidence out Kernel.Built.root body out)
    (depth : (Space.Types.space result).Carrier → Nat) (positive : ∀ value, 0 < depth value)
    (step : ∀ fuel first second,
      SFinite.AgreeWithin depth fuel first second →
        SFinite.AgreeWithin depth (fuel + 1)
          ((Law.fixOperator body Measure.Set.univ reading.fixReads).operator first)
          ((Law.fixOperator body Measure.Set.univ reading.fixReads).operator second))
    (fuel : Nat) (init : Syntax.Core.Val context state) (initSafe : Safe init Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (input : (Space.Types.environment context).Carrier)
    {set : Measure.Set (Space.Types.space result).Carrier}
    (measurable : (Space.Types.space result).toMeasurable.Measurable set)
    (bounded : ∀ value, set value → depth value ≤ fuel) :
    (Safe.Meaning.meaning (Syntax.Core.Code.fixWithin fuel init body)
          (fixWithin_safe initSafe bodySafe fuel) input).val
        set =
      (SFinite.least (Law.fixOperator body Measure.Set.univ reading.fixReads)
          ⟨(Safe.Meaning.meaning init initSafe input, input), trivial⟩).val
        set := by
  rw [fixWithin_eq_unroll reading fuel init initSafe bodySafe input]
  exact SFinite.unroll_exact_within _ depth positive step fuel _ set @measurable bounded

end RePPL.Ch.Meaning.Fix.Within
