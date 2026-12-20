module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.ADEV.Rules
public import RePPL.Inference.ADEV.Built
public import RePPL.Inference.ADEV.Built.At
public import RePPL.Inference.Exact.Enumerate.Superpose
public import RePPL.Ch.Meaning.Fold.Laws
public import RePPL.Distributions.Categorical.Call
public import RePPL.Ch.Meaning.Measurable.Substitution
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! ADEV construct rules for `force`, `foldM`, and finite `superpose`.

- `forceThunk`: `force (thunk body)` shares `body`'s exact kernel
  (`Safe.Substitution.force_thunk_safe`), so `body`'s generated estimator and
  soundness transport unchanged.
- `foldMNil`: `foldM initial step .listNil` shares `initial`'s exact kernel
  (`Fold.Laws.foldM_nil_apply`), so `initial`'s generated estimator and
  soundness transport unchanged.
- `superposeFinite`: a finite nonempty superposition over a key recognized by
  `Exact.Enumerate.Superpose.infer` splits into its `K` finite branch programs;
  uniform categorical index selection draws one branch with probability `1 / K`
  and scales its weight jet by `(K, 0)`, giving an unbiased `.point` estimator
  for both the sum of expectations and the sum of their derivatives without
  exponential branch-weight variance. -/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Rules.Constructs

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open scoped Probability.Real.AC
open Probability.Analysis.Real
open Probability.Inference.Derivative.Continuous (Estimates)
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable
open RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Space
open RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open RePPL.Inference.ADEV RePPL.Inference.ADEV.Plan
open RePPL.Inference.Exact.Enumerate.Superpose

variable {side : Side}

section ForceAndFoldNil

/-- `force (thunk body)` is first-order whenever `body` is. -/
@[trust_claim] theorem forceThunkInterp {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {body : Code context grade ty}
    (interp : FirstOrderInterpretation environment result body) :
    FirstOrderInterpretation environment result (.force (.thunk body)) :=
  ⟨Ch.Meaning.Safe.force (Ch.Meaning.Safe.thunk interp.safe)⟩

/-- `force (thunk body)` has the exact same first-order kernel as `body`. -/
@[trust_claim] theorem kernel_forceThunk_apply {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {body : Code context grade ty}
    (interp : FirstOrderInterpretation environment result body) (ρ : Env base context) :
    (forceThunkInterp interp).kernel ρ = interp.kernel ρ := by
  rw [FirstOrderInterpretation.kernel_apply, FirstOrderInterpretation.kernel_apply]
  congr 1
  obtain ⟨_, eq⟩ := Ch.Meaning.Safe.Substitution.force_thunk_safe body Set.univ
  have h := congrFun (congrArg Probability.QuasiBorel.Hom.toFun (eq interp.safe))
    ⟨Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment ρ, trivial⟩
  exact (Ch.Meaning.Safe.Meaning.meaningOn_eq_meaning (.force (.thunk body))
      (forceThunkInterp interp).safe _ _).symm.trans
    (h.trans (Ch.Meaning.Safe.Meaning.meaningOn_eq_meaning body interp.safe _ _))

/-- Soundness transports unchanged across `force (thunk body)`. -/
@[trust_claim] theorem forceThunkSound {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {body : Code context grade ty}
    {source : FirstOrderInterpretation environment result body}
    {generated : Code.Generated environment result}
    {loss : Rules.Loss context result side}
    (sound : Rules.Sound source generated loss) :
    Rules.Sound (forceThunkInterp source) generated loss :=
  Rules.Sound.transport (fun input => (kernel_forceThunk_apply source input).symm) sound

/-- `foldM initial step .listNil` is first-order whenever `initial` is and `step`
is safe everywhere. -/
@[trust_claim] theorem foldMNilInterp {context : Ctx} {grade : Grade} {row state : Ty}
    {environment : FirstOrderContext context} {stateType : FirstOrder state}
    {initial : Code context grade state}
    {step : Code (row :: state :: context) grade state}
    (interp : FirstOrderInterpretation environment stateType initial)
    (stepSafe : Ch.Meaning.Safe step Set.univ) :
    FirstOrderInterpretation environment stateType (Code.foldM initial step .listNil) :=
  ⟨Ch.Meaning.Safe.foldM interp.safe stepSafe Ch.Meaning.Safe.listNil⟩

/-- `foldM initial step .listNil` has the exact same kernel as `initial`. -/
@[trust_claim] theorem kernel_foldMNil_apply {context : Ctx} {grade : Grade} {row state : Ty}
    {environment : FirstOrderContext context} {stateType : FirstOrder state}
    {initial : Code context grade state}
    {step : Code (row :: state :: context) grade state}
    (interp : FirstOrderInterpretation environment stateType initial)
    (stepSafe : Ch.Meaning.Safe step Set.univ) (ρ : Env base context) :
    (foldMNilInterp interp stepSafe).kernel ρ = interp.kernel ρ := by
  rw [FirstOrderInterpretation.kernel_apply, FirstOrderInterpretation.kernel_apply]
  congr 1
  exact Ch.Meaning.Fold.Laws.foldM_nil_apply initial step (foldMNilInterp interp stepSafe).safe
    interp.safe stepSafe _

/-- Soundness transports unchanged across `foldM initial step .listNil`. -/
@[trust_claim] theorem foldMNilSound {context : Ctx} {grade : Grade} {row state : Ty}
    {environment : FirstOrderContext context} {stateType : FirstOrder state}
    {initial : Code context grade state}
    {step : Code (row :: state :: context) grade state}
    {source : FirstOrderInterpretation environment stateType initial}
    (stepSafe : Ch.Meaning.Safe step Set.univ)
    {generated : Code.Generated environment stateType}
    {loss : Rules.Loss context stateType side}
    (sound : Rules.Sound source generated loss) :
    Rules.Sound (foldMNilInterp source stepSafe) generated loss :=
  Rules.Sound.transport (fun input => (kernel_foldMNil_apply source stepSafe input).symm) sound

end ForceAndFoldNil

section Superpose

/-- Constant jet `(count, 0)` used to compensate for a uniform `count`-way
categorical branch pick. -/
def natJet {context : Ctx} (count : Nat) : context ⊢ Dual.Core.Jet :=
  let value : Rat := count
  ch% (value, 0)

theorem natJet_pure {context : Ctx} (count : Nat) :
    Core.Pure (natJet (context := context) count) := rfl

/-- Scale a generated `.point` program's weight jet by `(count, 0)`. -/
@[trust_claim] noncomputable def scaleByNat {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (count : Nat) (child : Code.Generated environment result) :
    Code.Generated environment result where
  program :=
    ch% do
      let entry ← child.program
      return Code.scaleEntry (natJet count) entry
  interpretation := child.interpretation.bind
    (FirstOrderInterpretation.ret
      (Code.scaleEntry_pure (context := Code.entryTy ty :: Dual.Core.dualCtx context)
        (Dual.Core.dual_firstOrder result).total
        (natJet_pure (context := Code.entryTy ty :: Dual.Core.dualCtx context) count)
        (Code.var_pure (Code.entryTy_total (Dual.Core.dual_firstOrder result).total) .head)))

private theorem scaleByNat_estimates {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (loss : Rules.LossData context result) (dualInput : Env base (Dual.Core.dualCtx context))
    (count : Nat) (child : Code.Generated environment result) {val slope : selection.Carrier}
    (est : Estimates (child.interpretation.kernel dualInput)
      (loss.primalReadout dualInput) (loss.tangentReadout dualInput) val slope) :
    Estimates ((scaleByNat count child).interpretation.kernel dualInput)
      (loss.primalReadout dualInput) (loss.tangentReadout dualInput)
      (mul (base.rat (count : Rat)) val) (mul (base.rat (count : Rat)) slope) := by
  let scaleVal : Val (Code.entryTy ty :: Dual.Core.dualCtx context) (Code.entryTy ty) :=
    Code.scaleEntry (context := Code.entryTy ty :: Dual.Core.dualCtx context) (natJet count)
      (.var .head)
  have scalePure : Core.Pure scaleVal :=
    Code.scaleEntry_pure (context := Code.entryTy ty :: Dual.Core.dualCtx context)
      (Dual.Core.dual_firstOrder result).total
      (natJet_pure (context := Code.entryTy ty :: Dual.Core.dualCtx context) count)
      (Code.var_pure (Code.entryTy_total (Dual.Core.dual_firstOrder result).total) .head)
  have hBind := Rules.bind_return_apply (Code.entry_firstOrder result)
    scaleVal scalePure (scaleByNat count child).interpretation dualInput
  erw [hBind, Estimates.map_iff _ _ _
    (loss.primalReadout_measurable dualInput) (loss.tangentReadout_measurable dualInput)]
  have entryPure : Core.Pure (Phrase.var (context := Code.entryTy ty :: Dual.Core.dualCtx context) .head) :=
    Code.var_pure (Code.entryTy_total (Dual.Core.dual_firstOrder result).total) .head
  have primalEq : ∀ entry,
      loss.primalReadout dualInput (scaleVal.eval base scalePure (entry, dualInput)) =
      mul (base.rat (count : Rat)) (loss.primalReadout dualInput entry) := by
    intro entry
    rw [Rules.scaleEntry_eval (natJet_pure (context := Code.entryTy ty :: Dual.Core.dualCtx context) count)
      entryPure scalePure (entry, dualInput)]
    simp only [phrase_eval, Var.get, natJet, LiteralForm.denote]
    exact loss.primalReadout_scale dualInput _ entry
  have tangentEq : ∀ entry,
      loss.tangentReadout dualInput (scaleVal.eval base scalePure (entry, dualInput)) =
      mul (base.rat (count : Rat)) (loss.tangentReadout dualInput entry) := by
    intro entry
    rw [Rules.scaleEntry_eval (natJet_pure (context := Code.entryTy ty :: Dual.Core.dualCtx context) count)
      entryPure scalePure (entry, dualInput)]
    simp only [phrase_eval, Var.get, natJet, LiteralForm.denote]
    rw [loss.tangentReadout_scale dualInput _ entry]
    change add (mul (base.rat 0) (loss.primalReadout dualInput entry))
        (mul (base.rat (count : Rat)) (loss.tangentReadout dualInput entry)) = _
    rw [show base.rat 0 = zero from ofRat_zero, zero_mul, zero_add]
  refine ⟨(est.primalMean.smul (base.rat (count : Rat))).congr (fun entry => (primalEq entry).symm),
    (est.tangentMean.smul (base.rat (count : Rat))).congr (fun entry => (tangentEq entry).symm)⟩

/-- Uniform all-ones weight tensor for categorical index selection over `count` branches. -/
def uniformWeights {context : Ctx} (count : Nat) :
    Val context (.tensor [count] (.real .nonneg)) := ch% ⟨_ ↦ 1⟩

theorem uniformWeights_pure {context : Ctx} (count : Nat) :
    Core.Pure (uniformWeights (context := context) count) := rfl

private theorem uniformWeights_eval {context : Ctx} (count : Nat) (input : Env base context) :
    (uniformWeights count).eval base (uniformWeights_pure count) input = fun _ => NNReal.one := by
  funext _
  simp only [uniformWeights, phrase_eval, LiteralForm.denote]
  exact NNReal.ofRat_one

private noncomputable def natNN : Nat → NNReal
  | 0 => NNReal.zero
  | n + 1 => NNReal.add NNReal.one (natNN n)

private theorem listSum_ones {α : Type} (items : List α) :
    NNReal.additiveLaws.listSum (items.map fun _ => NNReal.one) = natNN items.length := by
  induction items with
  | nil => rfl
  | cons _ _ ih => exact congrArg (NNReal.add NNReal.one) ih

private theorem natNN_ne_zero (n : Nat) : natNN (n + 1) ≠ NNReal.zero := by
  intro h
  exact NNReal.one_ne_zero (NNReal.add_eq_zero_iff.mp h).1

private theorem nat_rat_succ (n : Nat) : ((n + 1 : Nat) : Rat) = 1 + (n : Rat) := by
  have h : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := Rat.natCast_add n 1
  rw [h, Rat.add_comm]

private theorem natNN_toReal : ∀ n : Nat, (natNN n).toReal = base.rat (n : Rat)
  | 0 => NNReal.toReal_zero.trans ofRat_zero.symm
  | n + 1 => by
      rw [natNN, NNReal.toReal_add, NNReal.toReal_one, natNN_toReal n, ← ofRat_one]
      change add (selection.ofRat 1) (selection.ofRat (n : Rat)) =
        selection.ofRat ((n + 1 : Nat) : Rat)
      rw [← ofRat_add, nat_rat_succ]

private noncomputable def invNatNN (count : Nat) : NNReal :=
  NNReal.div NNReal.one (natNN count)

private theorem nat_mul_invNat (n : Nat) :
    mul (base.rat ((n + 1 : Nat) : Rat)) (invNatNN (n + 1)).toReal = one := by
  rw [← natNN_toReal (n + 1), ← NNReal.toReal_mul, invNatNN,
    NNReal.mul_div_cancel NNReal.one (natNN_ne_zero n), NNReal.toReal_one]

private theorem map_fst_zip_eq {α β : Type} :
    ∀ (left : List α) (right : List β),
      left.length = right.length →
      (left.zip right).map Prod.fst = left
  | [], [], _ => rfl
  | a :: as, _ :: bs, hLen => by
      rw [List.zip_cons_cons, List.map_cons, map_fst_zip_eq as bs (Nat.succ.inj hLen)]

private theorem map_eq_of_zip {α β γ : Type} {f : α → γ} {g : β → γ} :
    ∀ (left : List α) (right : List β),
      left.length = right.length →
      (∀ pair ∈ left.zip right, f pair.1 = g pair.2) →
      left.map f = right.map g
  | [], [], _, _ => rfl
  | a :: as, b :: bs, hLen, hZip => by
      simp only [List.map_cons]
      have hHead : f a = g b := hZip (a, b) (by rw [List.zip_cons_cons]; exact List.mem_cons_self ..)
      have hTail := map_eq_of_zip as bs (Nat.succ.inj hLen)
        (fun pair hp => hZip pair (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hp))
      rw [hHead, hTail]

/-- Scrutinee testing whether the bound categorical index equals `target`. -/
def indexMatchScrutinee {context : Ctx} {count : Nat} (target : Shape.Index [count]) :
    Val (.index [count] :: context) (.sum .unit .unit) :=
  ch% index ⊢ if index == (target : Fin [count]) then inl () else inr ()

theorem indexMatchScrutinee_pure {context : Ctx} {count : Nat} (target : Shape.Index [count]) :
    Core.Pure (indexMatchScrutinee (context := context) target) := rfl

/-- Dispatch a bound categorical lane index to the corresponding branch estimator. -/
noncomputable def dispatchBranches {context : Ctx} {ty : Ty} {count : Nat}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (fallback : Code.Generated environment result) :
    List (Shape.Index [count] × Code.Generated environment result) →
    { program : Code (.index [count] :: Dual.Core.dualCtx context) .prob (Code.entryTy ty) //
      FirstOrderInterpretation
        (FirstOrderContext.cons (.index [count]) (Dual.Core.dual_firstOrderContext environment))
        (Code.entry_firstOrder result) program }
  | [] =>
      let ren : Renaming (Dual.Core.dualCtx context)
          (.index [count] :: Dual.Core.dualCtx context) :=
        Renaming.weaken (.index [count])
      ⟨fallback.program.rename ren,
        ⟨Ch.Meaning.Safe.rename fallback.program ren fallback.interpretation.safe⟩⟩
  | (lane, branch) :: rest =>
      let restDispatched := dispatchBranches fallback rest
      let renBranch : Renaming (Dual.Core.dualCtx context)
          (.unit :: .index [count] :: Dual.Core.dualCtx context) :=
        fun v => .tail (.tail v)
      let renRest : Renaming (.index [count] :: Dual.Core.dualCtx context)
          (.unit :: .index [count] :: Dual.Core.dualCtx context) :=
        Renaming.weaken .unit
      ⟨Phrase.sumCases (indexMatchScrutinee lane)
          (branch.program.rename renBranch)
          (restDispatched.1.rename renRest),
        FirstOrderInterpretation.sumCases .unit .unit (indexMatchScrutinee_pure lane)
          ⟨Ch.Meaning.Safe.rename branch.program renBranch branch.interpretation.safe⟩
          ⟨Ch.Meaning.Safe.rename restDispatched.1 renRest restDispatched.2.safe⟩⟩

private theorem dispatchBranches_kernel_mem {context : Ctx} {ty : Ty} {count : Nat}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (fallback : Code.Generated environment result) :
    ∀ (pairs : List (Shape.Index [count] × Code.Generated environment result)),
      (pairs.map Prod.fst).Nodup →
      ∀ {lane : Shape.Index [count]} {branch : Code.Generated environment result},
        (lane, branch) ∈ pairs →
        ∀ (dualInput : Env base (Dual.Core.dualCtx context)),
          (dispatchBranches fallback pairs).2.kernel (lane, dualInput) =
            branch.interpretation.kernel dualInput
  | [], _, _, _, mem, _ => nomatch mem
  | (headLane, headBranch) :: rest, nodup, lane, branch, mem, dualInput => by
      let restDispatched := dispatchBranches fallback rest
      let renBranch : Renaming (Dual.Core.dualCtx context)
          (.unit :: .index [count] :: Dual.Core.dualCtx context) :=
        fun v => .tail (.tail v)
      let renRest : Renaming (.index [count] :: Dual.Core.dualCtx context)
          (.unit :: .index [count] :: Dual.Core.dualCtx context) :=
        Renaming.weaken .unit
      let leftInterp : FirstOrderInterpretation
          (FirstOrderContext.cons .unit (FirstOrderContext.cons (.index [count])
            (Dual.Core.dual_firstOrderContext environment)))
          (Code.entry_firstOrder result) (headBranch.program.rename renBranch) :=
        ⟨Ch.Meaning.Safe.rename headBranch.program renBranch headBranch.interpretation.safe⟩
      let rightInterp : FirstOrderInterpretation
          (FirstOrderContext.cons .unit (FirstOrderContext.cons (.index [count])
            (Dual.Core.dual_firstOrderContext environment)))
          (Code.entry_firstOrder result) (restDispatched.1.rename renRest) :=
        ⟨Ch.Meaning.Safe.rename restDispatched.1 renRest restDispatched.2.safe⟩
      change (FirstOrderInterpretation.sumCases .unit .unit (indexMatchScrutinee_pure headLane)
          leftInterp rightInterp).kernel (lane, dualInput) = _
      rw [FirstOrderInterpretation.kernel_sumCases_apply .unit .unit _ leftInterp rightInterp
        (indexMatchScrutinee_pure headLane) (lane, dualInput)]
      simp only [indexMatchScrutinee, phrase_eval, Var.get, LiteralForm.denote]
      by_cases hEq : lane = headLane
      · subst hEq
        have hBranch : branch = headBranch := by
          rcases List.mem_cons.mp mem with hHead | hRest
          · exact (Prod.mk.inj hHead).2
          · have hNotMem := (List.nodup_cons.mp nodup).1
            exact absurd (List.mem_map.mpr ⟨(lane, branch), hRest, rfl⟩) hNotMem
        subst hBranch
        rw [Shape.indexEqual_iff.mpr rfl]
        dsimp only [Sum.elim]
        rw [FirstOrderInterpretation.kernel_apply, FirstOrderInterpretation.kernel_apply]
        congr 1
        exact Ch.Meaning.Safe.Meaning.rename_at branch.program branch.interpretation.safe
          renBranch leftInterp.safe _ _ (fun _ => rfl)
      · have hFalse : Shape.indexEqual [count] lane headLane = false := by
          cases hCmp : Shape.indexEqual [count] lane headLane with
          | false => rfl
          | true => exact absurd (Shape.indexEqual_iff.mp hCmp) hEq
        rw [hFalse]
        dsimp only [Sum.elim]
        have hRestMem : (lane, branch) ∈ rest := by
          rcases List.mem_cons.mp mem with hHead | hRest
          · exact absurd (Prod.mk.inj hHead).1 hEq
          · exact hRest
        have hRight : rightInterp.kernel ((), lane, dualInput) =
            restDispatched.2.kernel (lane, dualInput) := by
          rw [FirstOrderInterpretation.kernel_apply, FirstOrderInterpretation.kernel_apply]
          congr 1
          exact Ch.Meaning.Safe.Meaning.rename_at restDispatched.1 restDispatched.2.safe
            renRest rightInterp.safe _ _ (fun _ => rfl)
        rw [hRight]
        exact dispatchBranches_kernel_mem fallback rest (List.nodup_cons.mp nodup).2 hRestMem
          dualInput

/-- Draw a branch index uniformly from `count = tail.length + 1` branches without
rescaling its weight jet. -/
noncomputable def unscaledMix {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (head : Code.Generated environment result)
    (tail : List (Code.Generated environment result)) :
    Code.Generated environment result :=
  let count := tail.length + 1
  letI : NeZero count := ⟨Nat.succ_ne_zero _⟩
  let draw : Code (Dual.Core.dualCtx context) .prob (.index [count]) :=
    RePPL.Distributions.Categorical.Code.code count
      (uniformWeights (context := Dual.Core.dualCtx context) count)
  let drawInterp : FirstOrderInterpretation (Dual.Core.dual_firstOrderContext environment)
      (.index [count]) draw :=
    RePPL.Distributions.Categorical.Call.callInterpretation count
      ⟨uniformWeights_pure count, Evidence.valueMeasurable _ _ _ _⟩
  let pairs := (Shape.enumerate [count]).zip (head :: tail)
  let body := dispatchBranches head pairs
  ⟨Phrase.bind draw body.1, FirstOrderInterpretation.bind drawInterp body.2⟩

private theorem unscaledMix_kernel {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (head : Code.Generated environment result)
    (tail : List (Code.Generated environment result))
    (dualInput : Env base (Dual.Core.dualCtx context)) :
    (unscaledMix head tail).interpretation.kernel dualInput =
      Measure.listSum ((head :: tail).map fun branch =>
        Measure.smul (ENNReal.finite (invNatNN (tail.length + 1)))
          (branch.interpretation.kernel dualInput)) := by
  let count := tail.length + 1
  letI : NeZero count := ⟨Nat.succ_ne_zero _⟩
  let draw : Code (Dual.Core.dualCtx context) .prob (.index [count]) :=
    RePPL.Distributions.Categorical.Code.code count
      (uniformWeights (context := Dual.Core.dualCtx context) count)
  let drawInterp : FirstOrderInterpretation (Dual.Core.dual_firstOrderContext environment)
      (.index [count]) draw :=
    RePPL.Distributions.Categorical.Call.callInterpretation count
      ⟨uniformWeights_pure count, Evidence.valueMeasurable _ _ _ _⟩
  let pairs := (Shape.enumerate [count]).zip (head :: tail)
  let body := dispatchBranches head pairs
  have hLen : (Shape.enumerate [count]).length = (head :: tail).length := by
    rw [RePPL.Distributions.Categorical.Code.enumerate_length, List.length_cons]
  have hNodup : (pairs.map Prod.fst).Nodup := by
    rw [map_fst_zip_eq _ _ hLen]
    exact Ch.Syntax.Shape.enumerate_nodup [count]
  have hDrawLaw : drawInterp.kernel dualInput =
      Probability.Analysis.categorical (Ch.Carrier.Lanes.indexLanes count).list
        (fun _ => NNReal.one) := by
    rw [RePPL.Distributions.Categorical.Law.code_reading (uniformWeights_pure count) drawInterp
        dualInput,
      uniformWeights_eval,
      RePPL.Distributions.Categorical.Law.laneDraw_categorical count (fun _ => NNReal.one)]
    have hWeights : RePPL.Distributions.Categorical.Law.laneWeights count (fun _ => NNReal.one) =
        fun _ => NNReal.one := by
      unfold RePPL.Distributions.Categorical.Law.laneWeights
      split <;> rfl
    rw [hWeights]
  have hShare : ∀ lane : Shape.Index [count],
      Probability.Analysis.categoricalShare (Ch.Carrier.Lanes.indexLanes count).list
        (fun _ => NNReal.one) lane = ENNReal.finite (invNatNN count) := by
    intro lane
    unfold Probability.Analysis.categoricalShare invNatNN
    rw [listSum_ones]
    show ENNReal.finite (NNReal.div NNReal.one (natNN (Shape.enumerate [count]).length)) = _
    rw [RePPL.Distributions.Categorical.Code.enumerate_length]
  apply Measure.ext
  intro set hSet
  have hBind : (unscaledMix head tail).interpretation.kernel dualInput set =
      lintegral (drawInterp.kernel dualInput) (fun lane => body.2.kernel (lane, dualInput) set) := by
    change (FirstOrderInterpretation.bind drawInterp body.2).kernel dualInput set = _
    rw [FirstOrderInterpretation.kernel_bind drawInterp body.2 dualInput,
      Measure.bind_apply _ _ hSet]
    rfl
  rw [hBind, hDrawLaw, Probability.Analysis.lintegral_categorical,
    Measure.listSum_apply _ hSet, List.map_map]
  refine congrArg ENNReal.additiveLaws.listSum ?_
  show (Shape.enumerate [count]).map
      (fun lane => ENNReal.mul
        (Probability.Analysis.categoricalShare (Ch.Carrier.Lanes.indexLanes count).list
          (fun _ => NNReal.one) lane)
        (body.2.kernel (lane, dualInput) set)) =
    (head :: tail).map
      ((fun m => m set) ∘ fun branch =>
        Measure.smul (ENNReal.finite (invNatNN count)) (branch.interpretation.kernel dualInput))
  refine map_eq_of_zip (Shape.enumerate [count]) (head :: tail) hLen fun pair hMem => ?_
  rw [hShare pair.1,
    dispatchBranches_kernel_mem head pairs hNodup hMem dualInput]
  show ENNReal.mul (ENNReal.finite (invNatNN count)) (pair.2.interpretation.kernel dualInput set) =
    Measure.smul (ENNReal.finite (invNatNN count)) (pair.2.interpretation.kernel dualInput) set
  exact (Measure.smul_apply_measurable _ _ hSet).symm

/-- Instantiate a generated program at a pure dual argument bound at the head
of its context. -/
@[trust_claim] noncomputable def instantiateGenerated {context : Ctx} {index ty : Ty}
    (environment : FirstOrderContext context) (indexType : FirstOrder index)
    {result : FirstOrder ty}
    (bodyGen : Code.Generated (FirstOrderContext.cons indexType environment) result)
    (arg : Dual.Core.dualCtx context ⊢ Dual.Core.dualTy index)
    (argPure : Core.Pure arg) : Code.Generated environment result where
  program := bodyGen.program.subst (Substitution.single arg)
  interpretation :=
    ⟨Ch.Meaning.Safe.subst bodyGen.program (Substitution.single arg)
      (fun {t} boundVar => by
        cases boundVar with
        | head => exact Ch.Meaning.Safe.of_pure argPure Set.univ
        | tail inner => exact Ch.Meaning.Safe.var inner)
      bodyGen.interpretation.safe⟩

private theorem instantiateGenerated_kernel {context : Ctx} {index ty : Ty}
    (environment : FirstOrderContext context) (indexType : FirstOrder index)
    {result : FirstOrder ty}
    (bodyGen : Code.Generated (FirstOrderContext.cons indexType environment) result)
    (arg : Dual.Core.dualCtx context ⊢ Dual.Core.dualTy index)
    (argPure : Core.Pure arg) (dualInput : Env base (Dual.Core.dualCtx context)) :
    (instantiateGenerated environment indexType bodyGen arg argPure).interpretation.kernel dualInput =
      bodyGen.interpretation.kernel
        (arg.eval base argPure dualInput, dualInput) := by
  rw [FirstOrderInterpretation.kernel_apply, FirstOrderInterpretation.kernel_apply]
  congr 1
  refine Ch.Meaning.Safe.Meaning.subst_at bodyGen.program bodyGen.interpretation.safe
    (Substitution.single arg)
    (fun {t} boundVar => by
      cases boundVar with
      | head => exact Ch.Meaning.Safe.of_pure argPure Set.univ
      | tail inner => exact Ch.Meaning.Safe.var inner)
    (instantiateGenerated environment indexType bodyGen arg argPure).interpretation.safe _ _ ?_
  intro t boundVar
  cases boundVar with
  | head =>
      have h := Ch.Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic
        (Dual.Core.dual_firstOrderContext environment) (Dual.Core.dual_firstOrder indexType)
        arg argPure (Ch.Meaning.Safe.of_pure argPure Set.univ) dualInput
      have hBack := congrArg
        (Ch.Meaning.Space.Comparison.ofAtomic (Dual.Core.dual_firstOrder indexType)) h
      rw [Ch.Meaning.Space.Comparison.ofAtomic_toAtomic] at hBack
      exact hBack
  | tail inner => exact Ch.Meaning.Safe.Values.var_apply inner _ _

/-- Mix a nonempty list of `K = tail.length + 1` `.point` generated estimators
into one `.point` estimator summing their expectations and tangents via uniform
categorical index selection scaled by weight jet `(K, 0)`. -/
@[trust_claim] noncomputable def mixNonempty {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (head : Code.Generated environment result)
    (tail : List (Code.Generated environment result)) :
    Code.Generated environment result :=
  match tail with
  | [] => head
  | _ :: _ => scaleByNat (tail.length + 1) (unscaledMix head tail)

private theorem finiteKey_quote_admissible {context : Ctx} :
    {index : Ty} → (fk : Ch.Surface.Derived.Memo.FiniteKey index) →
      (value : index.denote base) → (input : Env base context) →
      Dual.Admissibility.Admissible side (FiniteKey.quote (context := context) fk value)
        (FiniteKey.quote_pure fk value) input
  | _, .unit, _, _ => trivial
  | _, .bool, _, _ => trivial
  | _, .index _, _, _ => trivial
  | _, .product left right, value, input =>
      ⟨finiteKey_quote_admissible left value.1 input,
        finiteKey_quote_admissible right value.2 input⟩
  | _, .sum left _, .inl value, input => finiteKey_quote_admissible left value input
  | _, .sum _ right, .inr value, input => finiteKey_quote_admissible right value input

/-- Generated `.point` estimator for a finite nonempty superposition. -/
@[trust_claim] noncomputable def superposeGenerated {context : Ctx} {index ty : Ty}
    (environment : FirstOrderContext context) {result : FirstOrder ty}
    (countable : Key index) (fk : Ch.Surface.Derived.Memo.FiniteKey index)
    (head : index.denote base) (tail : List (index.denote base))
    (bodyGen : Code.Generated (FirstOrderContext.cons countable.firstOrder environment) result) :
    Code.Generated environment result :=
  mixNonempty
    (instantiateGenerated environment countable.firstOrder bodyGen
      (Dual.Core.dualValue (FiniteKey.quote fk head))
      (Dual.Core.dualValue_pure (FiniteKey.quote_pure fk head)))
    (tail.map fun v =>
      instantiateGenerated environment countable.firstOrder bodyGen
        (Dual.Core.dualValue (FiniteKey.quote fk v))
        (Dual.Core.dualValue_pure (FiniteKey.quote_pure fk v)))

/-- Soundness of the finite nonempty superposition ADEV rule. -/
@[trust_claim] theorem superposeFiniteSound {context : Ctx} {index ty : Ty}
    (environment : FirstOrderContext context) {result : FirstOrder ty}
    (countable : Key index) (fk : Ch.Surface.Derived.Memo.FiniteKey index)
    (fkKey : fk.key = countable)
    {body : Code (index :: context) .sfin ty}
    (head : index.denote base) (tail : List (index.denote base))
    (hList : (FiniteKey.finite fk).values = head :: tail)
    {bodySource : FirstOrderInterpretation
      (FirstOrderContext.cons countable.firstOrder environment) result body}
    {bodyGen : Code.Generated (FirstOrderContext.cons countable.firstOrder environment) result}
    (loss : Rules.Loss context result side)
    (bodySound : Rules.Sound bodySource bodyGen (loss.weaken index)) :
    Rules.Sound (FirstOrderInterpretation.superpose (e := environment) countable bodySource)
      (superposeGenerated environment countable fk head tail bodyGen) loss := by
  intro curve dualInput related inside
  let branchGen (v : index.denote base) : Code.Generated environment result :=
    instantiateGenerated environment countable.firstOrder bodyGen
      (Dual.Core.dualValue (FiniteKey.quote fk v))
      (Dual.Core.dualValue_pure (FiniteKey.quote_pure fk v))
  have branchSound : ∀ v : index.denote base,
      ∃ (objective : selection.Carrier → selection.Carrier) (slope : selection.Carrier),
        NearZeroOn side (fun step =>
          HasRealIntegral (bodySource.kernel (v, curve step)) (loss.value (curve step))
            (objective step)) ∧
        HasDerivativeOn side objective zero slope ∧
        Estimates ((branchGen v).interpretation.kernel dualInput)
          (loss.primalReadout dualInput) (loss.tangentReadout dualInput)
          (objective zero) slope := by
    intro v
    have qRel := Dual.dualValue_related (FiniteKey.quote fk v) (FiniteKey.quote_pure fk v)
      related (finiteKey_quote_admissible fk v (curve zero))
    have qEval : (fun step => (FiniteKey.quote fk v).eval base (FiniteKey.quote_pure fk v) (curve step)) =
        fun _ => v := funext fun step => FiniteKey.eval_quote fk v (curve step)
    rw [qEval] at qRel
    obtain ⟨obj, slp, near, deriv, est⟩ :=
      bodySound (fun step => (v, curve step))
        ((Dual.Core.dualValue (FiniteKey.quote fk v)).eval base
          (Dual.Core.dualValue_pure (FiniteKey.quote_pure fk v)) dualInput, dualInput)
        ⟨qRel, related⟩ inside
    refine ⟨obj, slp, near, deriv, ?_⟩
    dsimp only [branchGen]
    rw [instantiateGenerated_kernel]
    exact Rules.LossData.weaken_estimates loss.toLossData index est
  have combine : ∀ (vs : List (index.denote base)),
      ∃ (objective : selection.Carrier → selection.Carrier) (slope : selection.Carrier),
        NearZeroOn side (fun step =>
          HasRealIntegral
            (Measure.listSum (vs.map fun v => bodySource.kernel (v, curve step)))
            (loss.value (curve step)) (objective step)) ∧
        HasDerivativeOn side objective zero slope ∧
        ∀ factor : NNReal,
          Estimates
            (Measure.listSum (vs.map fun v =>
              Measure.smul (ENNReal.finite factor) ((branchGen v).interpretation.kernel dualInput)))
            (loss.primalReadout dualInput) (loss.tangentReadout dualInput)
            (mul factor.toReal (objective zero)) (mul factor.toReal slope) := by
    intro vs
    induction vs with
    | nil =>
        refine ⟨fun _ => zero, zero,
          ⟨one, one_positive, fun step _ =>
            zero_hasRealIntegral (loss.value_measurable (curve (side.along step)))⟩,
          hasDerivativeOn_const zero zero, fun factor => ?_⟩
        rw [mul_zero]
        exact ⟨zero_hasRealIntegral (loss.primalReadout_measurable dualInput),
          zero_hasRealIntegral (loss.tangentReadout_measurable dualInput)⟩
    | cons v rest ih =>
        obtain ⟨obj₁, slp₁, near₁, deriv₁, est₁⟩ := branchSound v
        obtain ⟨obj₂, slp₂, near₂, deriv₂, est₂⟩ := ih
        refine ⟨fun step => add (obj₁ step) (obj₂ step), add slp₁ slp₂, ?_,
          hasDerivativeOn_add deriv₁ deriv₂, fun factor => ?_⟩
        · obtain ⟨radius, pos, holds⟩ := NearZeroOn.and near₁ near₂
          exact ⟨radius, pos, fun step small =>
            add_hasRealIntegral (holds step small).1 (holds step small).2⟩
        · rw [mul_add, mul_add]
          exact ⟨add_hasRealIntegral
              (smul_hasRealIntegral _ _ factor est₁.primalMean) (est₂ factor).primalMean,
            add_hasRealIntegral
              (smul_hasRealIntegral _ _ factor est₁.tangentMean) (est₂ factor).tangentMean⟩
  have sourceEq : ∀ step,
      (FirstOrderInterpretation.superpose (e := environment) countable bodySource).kernel
          (curve step) =
        Measure.listSum ((head :: tail).map fun v => bodySource.kernel (v, curve step)) := by
    intro step
    subst fkKey
    rw [Exact.Enumerate.Superpose.kernel_finite fk.key (FiniteKey.finite fk) _ bodySource
      (curve step), hList]
  cases tail with
  | nil =>
      obtain ⟨objective, slope, near, deriv, est⟩ := branchSound head
      refine ⟨objective, slope, ?_, deriv, est⟩
      obtain ⟨radius, pos, holds⟩ := near
      refine ⟨radius, pos, fun step small => ?_⟩
      dsimp only
      rw [sourceEq (side.along step)]
      show HasRealIntegral (Measure.add (bodySource.kernel (head, curve (side.along step)))
        (Measure.zero _)) (loss.value (curve (side.along step))) (objective (side.along step))
      rw [← add_zero (objective (side.along step))]
      exact add_hasRealIntegral (holds step small)
        (zero_hasRealIntegral (loss.value_measurable (curve (side.along step))))
  | cons next rest =>
      obtain ⟨objective, slope, near, deriv, estScaled⟩ := combine (head :: next :: rest)
      refine ⟨objective, slope, ?_, deriv, ?_⟩
      · obtain ⟨radius, pos, holds⟩ := near
        refine ⟨radius, pos, fun step small => ?_⟩
        dsimp only
        rw [sourceEq (side.along step)]
        exact holds step small
      · let tailGens := (next :: rest).map branchGen
        have hTailLen : tailGens.length = (next :: rest).length := List.length_map _
        have hMixEq :
            (superposeGenerated environment countable fk head (next :: rest) bodyGen).interpretation.kernel
                dualInput =
              (scaleByNat (tailGens.length + 1)
                (unscaledMix (branchGen head) tailGens)).interpretation.kernel dualInput := rfl
        rw [hMixEq]
        have hUnscaled : (unscaledMix (branchGen head) tailGens).interpretation.kernel dualInput =
            Measure.listSum ((head :: next :: rest).map fun v =>
              Measure.smul (ENNReal.finite (invNatNN (tailGens.length + 1)))
                ((branchGen v).interpretation.kernel dualInput)) := by
          rw [unscaledMix_kernel (branchGen head) tailGens dualInput]
          simp only [tailGens, List.map_cons, List.map_map]
          rfl
        have hEst := scaleByNat_estimates loss.toLossData dualInput (tailGens.length + 1)
          (unscaledMix (branchGen head) tailGens)
          (hUnscaled ▸ estScaled (invNatNN (tailGens.length + 1)))
        rw [← mul_assoc, nat_mul_invNat tailGens.length, one_mul,
          ← mul_assoc, nat_mul_invNat tailGens.length, one_mul] at hEst
        exact hEst

end Superpose

section SuperposeAt

open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Space.Monad

private theorem finiteKey_meaning_quote {context : Ctx} :
    {index : Ty} → (fk : Ch.Surface.Derived.Memo.FiniteKey index) →
      (value : index.denote base) →
      (safe : Safe (FiniteKey.quote (context := context) fk value) Measure.Set.univ) →
      (input : (environment context).Carrier) →
      Safe.Meaning.meaning (FiniteKey.quote (context := context) fk value) safe input =
        Space.Comparison.ofAtomic fk.key.firstOrder value
  | _, .unit, _, safe, input => by
      dsimp only [FiniteKey.quote] at safe ⊢
      exact Safe.Rules.unit_apply safe input
  | _, .bool, value, safe, input => by
      dsimp only [FiniteKey.quote] at safe ⊢
      exact (Safe.Rules.literal_apply .bool value safe input).trans rfl
  | _, .index shape, value, safe, input => by
      dsimp only [FiniteKey.quote] at safe ⊢
      exact (Safe.Rules.literal_apply (.index shape) value safe input).trans rfl
  | _, .product left right, value, safe, input => by
      have leftSafe := Safe.of_pure (FiniteKey.quote_pure (context := context) left value.1)
        Measure.Set.univ
      have rightSafe := Safe.of_pure (FiniteKey.quote_pure (context := context) right value.2)
        Measure.Set.univ
      change Safe.Meaning.meaning (.pair _ _) safe input = _
      rw [Safe.Rules.pair_apply _ _ safe leftSafe rightSafe input,
        finiteKey_meaning_quote left value.1 leftSafe input,
        finiteKey_meaning_quote right value.2 rightSafe input]
      rfl
  | _, .sum left _, .inl value, safe, input => by
      have innerSafe := Safe.of_pure (FiniteKey.quote_pure (context := context) left value)
        Measure.Set.univ
      change Safe.Meaning.meaning (.inl _) safe input = _
      rw [Safe.Rules.inl_apply _ safe innerSafe input,
        finiteKey_meaning_quote left value innerSafe input]
      rfl
  | _, .sum _ right, .inr value, safe, input => by
      have innerSafe := Safe.of_pure (FiniteKey.quote_pure (context := context) right value)
        Measure.Set.univ
      change Safe.Meaning.meaning (.inr _) safe input = _
      rw [Safe.Rules.inr_apply _ safe innerSafe input,
        finiteKey_meaning_quote right value innerSafe input]
      rfl

/-- Scale a law-level generated `.point` program's weight jet by `(count, 0)`. -/
@[trust_claim] def scaleByNatAt {context : Ctx} {ty : Ty} (count : Nat)
    (child : Code.GeneratedAt context ty) : Code.GeneratedAt context ty where
  program :=
    ch% do
      let entry ← child.program
      return Code.scaleEntry (natJet count) entry
  safe := Safe.Meaning.bind_safe _ _ child.safe
    (Safe.ret (Code.GeneratedAt.scaleEntry_safe
      (Safe.of_pure (natJet_pure count) Measure.Set.univ) (Safe.var .head)))

private theorem scaleByNatAt_estimates {context : Ctx} {ty : Ty}
    (loss : Rules.LossDataAt context ty)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier)
    (count : Nat) (child : Code.GeneratedAt context ty) {val slope : selection.Carrier}
    (est : Estimates (child.kernel dualInput)
      (loss.primalReadout dualInput) (loss.tangentReadout dualInput) val slope) :
    Estimates ((scaleByNatAt count child).kernel dualInput)
      (loss.primalReadout dualInput) (loss.tangentReadout dualInput)
      (mul (base.rat (count : Rat)) val) (mul (base.rat (count : Rat)) slope) := by
  let scaleVal : Val (Code.entryTy ty :: Dual.Core.dualCtx context) (Code.entryTy ty) :=
    Code.scaleEntry (context := Code.entryTy ty :: Dual.Core.dualCtx context) (natJet count)
      (.var .head)
  have scaleSafe : Safe scaleVal Measure.Set.univ :=
    Code.GeneratedAt.scaleEntry_safe (Safe.of_pure (natJet_pure count) Measure.Set.univ)
      (Safe.var .head)
  let scaleJetVal : Dual.Core.Jet.denote base :=
    (⟨base.rat (count : Rat), trivial⟩, ⟨base.rat 0, trivial⟩)
  have scaleMeaning : ∀ entry : (space (Code.entryTy ty)).Carrier,
      Safe.Meaning.meaning scaleVal scaleSafe (entry, dualInput) =
        (entry.1, Rules.scaleJet scaleJetVal entry.2) := by
    intro entry
    have natSafe : Safe (natJet (context := Code.entryTy ty :: Dual.Core.dualCtx context) count)
        Measure.Set.univ := Safe.of_pure (natJet_pure count) Measure.Set.univ
    refine (Safe.Rules.pair_apply (.projectFirst (.var .head))
        (Dual.Core.binary (Dual.Core.Body.mul (d := .all) (e := .all) (r := .all) rfl)
          (natJet count) (.projectSecond (.var .head)))
        scaleSafe (Safe.projectFirst (Safe.var .head))
        (Code.GeneratedAt.binary_safe (Safe.of_pure (Code.Body.mul_pure rfl) Measure.Set.univ)
          natSafe (Safe.projectSecond (Safe.var .head))) (entry, dualInput)).trans ?_
    rw [Safe.Rules.projectFirst_apply _ _ (Safe.var .head) (entry, dualInput),
      Code.GeneratedAt.mulJet_meaning _ _ _ natSafe (Safe.projectSecond (Safe.var .head))
        (entry, dualInput),
      Safe.Rules.projectSecond_apply _ _ (Safe.var .head) (entry, dualInput),
      Safe.Values.var_apply]
    have natEq : Safe.Meaning.meaning
          (natJet (context := Code.entryTy ty :: Dual.Core.dualCtx context) count)
          natSafe (entry, dualInput) = scaleJetVal := by
      refine (Safe.Rules.pair_apply _ _ natSafe (Safe.literal _ _) (Safe.literal _ _)
          (entry, dualInput)).trans ?_
      rw [Safe.Rules.literal_apply, Safe.Rules.literal_apply]
      rfl
    rw [natEq]
    rfl
  have mapMeas : MeasurableMap (space (Code.entryTy ty)).toMeasurable
      (space (Code.entryTy ty)).toMeasurable
      (fun entry : (space (Code.entryTy ty)).Carrier =>
        (entry.1, Rules.scaleJet scaleJetVal entry.2)) :=
    (funext scaleMeaning) ▸ (Hom.comp (Safe.Meaning.meaning scaleVal scaleSafe)
      (QuasiBorel.Space.pair (Hom.identity _) (Hom.constant _ _ dualInput))).toMeasurable
  have hKernel : (scaleByNatAt count child).kernel dualInput =
      (child.kernel dualInput).map (fun entry => (entry.1, Rules.scaleJet scaleJetVal entry.2))
        mapMeas :=
    Code.kernelAt_bind_ret child.program scaleVal (scaleByNatAt count child).safe child.safe
      scaleSafe dualInput _ scaleMeaning mapMeas
  erw [hKernel, Estimates.map_iff _ _ _
    (loss.primalReadout_measurable dualInput) (loss.tangentReadout_measurable dualInput)]
  have primalEq : ∀ entry,
      loss.primalReadout dualInput (entry.1, Rules.scaleJet scaleJetVal entry.2) =
        mul (base.rat (count : Rat)) (loss.primalReadout dualInput entry) := fun entry =>
    loss.primalReadout_scale dualInput scaleJetVal entry
  have tangentEq : ∀ entry,
      loss.tangentReadout dualInput (entry.1, Rules.scaleJet scaleJetVal entry.2) =
        mul (base.rat (count : Rat)) (loss.tangentReadout dualInput entry) := by
    intro entry
    rw [loss.tangentReadout_scale dualInput scaleJetVal entry]
    change add (mul (base.rat 0) (loss.primalReadout dualInput entry))
        (mul (base.rat (count : Rat)) (loss.tangentReadout dualInput entry)) = _
    rw [show base.rat 0 = zero from ofRat_zero, zero_mul, zero_add]
  refine ⟨(est.primalMean.smul (base.rat (count : Rat))).congr (fun entry => (primalEq entry).symm),
    (est.tangentMean.smul (base.rat (count : Rat))).congr (fun entry => (tangentEq entry).symm)⟩

/-- Dispatch a bound categorical lane index to the corresponding law-level branch
estimator, with no first-order premise on `context` or `ty`. -/
def dispatchBranchesAt {context : Ctx} {ty : Ty} {count : Nat}
    (fallback : Code.GeneratedAt context ty) :
    List (Shape.Index [count] × Code.GeneratedAt context ty) →
    { program : Code (.index [count] :: Dual.Core.dualCtx context) .prob (Code.entryTy ty) //
      Safe program Measure.Set.univ }
  | [] =>
      let ren : Renaming (Dual.Core.dualCtx context)
          (.index [count] :: Dual.Core.dualCtx context) :=
        Renaming.weaken (.index [count])
      ⟨fallback.program.rename ren, Safe.rename fallback.program ren fallback.safe⟩
  | (lane, branch) :: rest =>
      let restDispatched := dispatchBranchesAt fallback rest
      let renBranch : Renaming (Dual.Core.dualCtx context)
          (.unit :: .index [count] :: Dual.Core.dualCtx context) :=
        fun v => .tail (.tail v)
      let renRest : Renaming (.index [count] :: Dual.Core.dualCtx context)
          (.unit :: .index [count] :: Dual.Core.dualCtx context) :=
        Renaming.weaken .unit
      ⟨Phrase.sumCases (indexMatchScrutinee lane)
          (branch.program.rename renBranch)
          (restDispatched.1.rename renRest),
        Safe.sumCases (Safe.of_pure (indexMatchScrutinee_pure lane) Measure.Set.univ)
          (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.rename branch.program renBranch branch.safe))
          (Safe.safe_restrict _ (fun _ _ => trivial)
            (Safe.rename restDispatched.1 renRest restDispatched.2))⟩

private theorem indexMatchScrutinee_meaning {context : Ctx} {count : Nat}
    (target lane : Shape.Index [count])
    (safe : Safe (indexMatchScrutinee (context := context) target) Measure.Set.univ)
    (input : (environment context).Carrier) :
    Safe.Meaning.meaning (indexMatchScrutinee (context := context) target) safe (lane, input) =
      if Shape.indexEqual [count] lane target then .inl () else .inr () := by
  unfold indexMatchScrutinee
  have eqSafe : Safe (Phrase.indexEq (Phrase.var .head)
      (Phrase.literal (.index [count]) target) : Val (.index [count] :: context) .bool)
      Measure.Set.univ :=
    Safe.indexEq (Safe.var .head) (Safe.literal _ _)
  rw [Safe.Values.ite_apply _ _ _ safe eqSafe (Safe.inl Safe.unit) (Safe.inr Safe.unit) (lane, input),
    Safe.Rules.indexEq_apply _ _ eqSafe (Safe.var .head) (Safe.literal _ _) (lane, input),
    Safe.Values.var_apply (context := .index [count] :: context) .head (Safe.var .head) (lane, input),
    Safe.Rules.literal_apply,
    Safe.Rules.inl_apply (context := .index [count] :: context) _ _ Safe.unit (lane, input),
    Safe.Rules.inr_apply (context := .index [count] :: context) _ _ Safe.unit (lane, input),
    Safe.Rules.unit_apply]
  change (bif Shape.indexEqual [count] lane target then Sum.inl () else Sum.inr ()) = _
  cases Shape.indexEqual [count] lane target <;> rfl

private theorem dispatchBranchesAt_kernel_mem {context : Ctx} {ty : Ty} {count : Nat}
    (fallback : Code.GeneratedAt context ty) :
    ∀ (pairs : List (Shape.Index [count] × Code.GeneratedAt context ty)),
      (pairs.map Prod.fst).Nodup →
      ∀ {lane : Shape.Index [count]} {branch : Code.GeneratedAt context ty},
        (lane, branch) ∈ pairs →
        ∀ (dualInput : (environment (Dual.Core.dualCtx context)).Carrier),
          Code.kernelAt (dispatchBranchesAt fallback pairs).1 (dispatchBranchesAt fallback pairs).2
              (lane, dualInput) =
            branch.kernel dualInput
  | [], _, _, _, mem, _ => nomatch mem
  | (headLane, headBranch) :: rest, nodup, lane, branch, mem, dualInput => by
      let restDispatched := dispatchBranchesAt fallback rest
      let renBranch : Renaming (Dual.Core.dualCtx context)
          (.unit :: .index [count] :: Dual.Core.dualCtx context) :=
        fun v => .tail (.tail v)
      let renRest : Renaming (.index [count] :: Dual.Core.dualCtx context)
          (.unit :: .index [count] :: Dual.Core.dualCtx context) :=
        Renaming.weaken .unit
      let leftSafe := Safe.rename headBranch.program renBranch headBranch.safe
      let rightSafe := Safe.rename restDispatched.1 renRest restDispatched.2
      have scrutSafe := Safe.of_pure
        (indexMatchScrutinee_pure (context := Dual.Core.dualCtx context) headLane) Measure.Set.univ
      change Code.kernelAt
          (Phrase.sumCases (indexMatchScrutinee headLane)
            (headBranch.program.rename renBranch) (restDispatched.1.rename renRest)) _
          (lane, dualInput) = _
      erw [Code.kernelAt_sumCases _ _ _ _ scrutSafe leftSafe rightSafe (lane, dualInput),
        indexMatchScrutinee_meaning headLane lane scrutSafe dualInput]
      by_cases hEq : lane = headLane
      · subst hEq
        have hBranch : branch = headBranch := by
          rcases List.mem_cons.mp mem with hHead | hRest
          · exact (Prod.mk.inj hHead).2
          · have hNotMem := (List.nodup_cons.mp nodup).1
            exact absurd (List.mem_map.mpr ⟨(lane, branch), hRest, rfl⟩) hNotMem
        subst hBranch
        rw [Shape.indexEqual_iff.mpr rfl]
        exact Code.kernelAt_rename branch.program renBranch leftSafe branch.safe _ _
          (fun _ => rfl)
      · have hFalse : Shape.indexEqual [count] lane headLane = false := by
          cases hCmp : Shape.indexEqual [count] lane headLane with
          | false => rfl
          | true => exact absurd (Shape.indexEqual_iff.mp hCmp) hEq
        rw [hFalse]
        have hRestMem : (lane, branch) ∈ rest := by
          rcases List.mem_cons.mp mem with hHead | hRest
          · exact absurd (Prod.mk.inj hHead).1 hEq
          · exact hRest
        have hRight : Code.kernelAt (restDispatched.1.rename renRest) rightSafe
            ((), lane, dualInput) =
            Code.kernelAt restDispatched.1 restDispatched.2 (lane, dualInput) :=
          Code.kernelAt_rename restDispatched.1 renRest rightSafe restDispatched.2 _ _
            (fun _ => rfl)
        exact hRight.trans
          (dispatchBranchesAt_kernel_mem fallback rest (List.nodup_cons.mp nodup).2 hRestMem
            dualInput)

/-- Draw a branch index uniformly from `count = tail.length + 1` branches at
arbitrary QBS `context` and `ty`. -/
noncomputable def unscaledMixAt {context : Ctx} {ty : Ty}
    (head : Code.GeneratedAt context ty) (tail : List (Code.GeneratedAt context ty)) :
    Code.GeneratedAt context ty :=
  let count := tail.length + 1
  letI : NeZero count := ⟨Nat.succ_ne_zero _⟩
  let draw : Code (Dual.Core.dualCtx context) .prob (.index [count]) :=
    RePPL.Distributions.Categorical.Code.code count
      (uniformWeights (context := Dual.Core.dualCtx context) count)
  let drawSafe : Safe draw Measure.Set.univ :=
    RePPL.Distributions.Categorical.Law.code_safe
      (Safe.of_pure (uniformWeights_pure count) Measure.Set.univ)
  let pairs := (Shape.enumerate [count]).zip (head :: tail)
  let body := dispatchBranchesAt head pairs
  ⟨Phrase.bind draw body.1, Safe.Meaning.bind_safe _ _ drawSafe body.2⟩

private theorem uniformWeights_meaning {context : Ctx} (count : Nat)
    (safe : Safe (uniformWeights (context := context) count) Measure.Set.univ)
    (input : (environment context).Carrier) (lane : Shape.Index [count]) :
    Safe.Meaning.meaning (uniformWeights (context := context) count) safe input lane =
      NNReal.one := by
  unfold uniformWeights
  rw [Safe.Values.tabulate_apply _ safe (Safe.literal _ _) input lane,
    Safe.Rules.literal_apply]
  exact NNReal.ofRat_one

private theorem unscaledMixAt_kernel {context : Ctx} {ty : Ty}
    (head : Code.GeneratedAt context ty) (tail : List (Code.GeneratedAt context ty))
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier) :
    (unscaledMixAt head tail).kernel dualInput =
      Measure.listSum ((head :: tail).map fun branch =>
        Measure.smul (ENNReal.finite (invNatNN (tail.length + 1))) (branch.kernel dualInput)) := by
  let count := tail.length + 1
  letI : NeZero count := ⟨Nat.succ_ne_zero _⟩
  let draw : Code (Dual.Core.dualCtx context) .prob (.index [count]) :=
    RePPL.Distributions.Categorical.Code.code count
      (uniformWeights (context := Dual.Core.dualCtx context) count)
  let wSafe : Safe (uniformWeights (context := Dual.Core.dualCtx context) count) Measure.Set.univ :=
    Safe.of_pure (uniformWeights_pure count) Measure.Set.univ
  let drawSafe : Safe draw Measure.Set.univ :=
    RePPL.Distributions.Categorical.Law.code_safe wSafe
  let pairs := (Shape.enumerate [count]).zip (head :: tail)
  let body := dispatchBranchesAt head pairs
  have hLen : (Shape.enumerate [count]).length = (head :: tail).length := by
    rw [RePPL.Distributions.Categorical.Code.enumerate_length, List.length_cons]
  have hNodup : (pairs.map Prod.fst).Nodup := by
    rw [map_fst_zip_eq _ _ hLen]
    exact Ch.Syntax.Shape.enumerate_nodup [count]
  have hDrawLaw : (Code.kernelAt draw drawSafe dualInput).map
        (Space.Comparison.toAtomic (.index [count]))
        (FirstOrder.Values.toAtomic_measurable (.index [count])) =
      Probability.Analysis.categorical (Ch.Carrier.Lanes.indexLanes count).list
        (fun _ => NNReal.one) := by
    change (Laws.embed .prob (space (.index [count]))
        (Safe.Meaning.meaning draw drawSafe dualInput)).val.map
        (Space.Comparison.toAtomic (.index [count]))
        (FirstOrder.Values.toAtomic_measurable (.index [count])) = _
    rw [RePPL.Distributions.Categorical.Law.code_law _ wSafe drawSafe dualInput]
    refine (Space.Primitive.categoricalValue_toGiry count _).trans ?_
    have hW : (fun lane => Safe.Meaning.meaning
          (uniformWeights (context := Dual.Core.dualCtx context) count) wSafe dualInput lane) =
        fun _ => NNReal.one :=
      funext (uniformWeights_meaning count wSafe dualInput)
    refine (congrArg (Ch.Carrier.Lanes.laneDraw count) hW).trans ?_
    refine (RePPL.Distributions.Categorical.Law.laneDraw_categorical count
      (fun _ => NNReal.one)).trans ?_
    have hWeights : RePPL.Distributions.Categorical.Law.laneWeights count (fun _ => NNReal.one) =
        fun _ => NNReal.one := by
      unfold RePPL.Distributions.Categorical.Law.laneWeights
      split <;> rfl
    rw [hWeights]
  have hShare : ∀ lane : Shape.Index [count],
      Probability.Analysis.categoricalShare (Ch.Carrier.Lanes.indexLanes count).list
        (fun _ => NNReal.one) lane = ENNReal.finite (invNatNN count) := by
    intro lane
    unfold Probability.Analysis.categoricalShare invNatNN
    rw [listSum_ones]
    show ENNReal.finite (NNReal.div NNReal.one (natNN (Shape.enumerate [count]).length)) = _
    rw [RePPL.Distributions.Categorical.Code.enumerate_length]
  apply Measure.ext
  intro set hSet
  have hBind : (unscaledMixAt head tail).kernel dualInput set =
      lintegral (Code.kernelAt draw drawSafe dualInput)
        (fun lane => Code.kernelAt body.1 body.2 (lane, dualInput) set) := by
    erw [Code.kernelAt_bind draw body.1 (unscaledMixAt head tail).safe drawSafe body.2 dualInput,
      Measure.bind_apply _ _ @hSet]
    rfl
  rw [hBind]
  have hMapL : lintegral (Code.kernelAt draw drawSafe dualInput)
        (fun lane => Code.kernelAt body.1 body.2 (lane, dualInput) set) =
      lintegral
        ((Code.kernelAt draw drawSafe dualInput).map
          (Space.Comparison.toAtomic (.index [count]))
          (FirstOrder.Values.toAtomic_measurable (.index [count])))
        (fun lane => Code.kernelAt body.1 body.2 (lane, dualInput) set) := by
    symm
    exact Measure.lintegral_map _ _ _ (ENNRealMeasurable.of_measurableMap fun _ => trivial)
  rw [hMapL, hDrawLaw, Probability.Analysis.lintegral_categorical,
    Measure.listSum_apply _ @hSet, List.map_map]
  refine congrArg ENNReal.additiveLaws.listSum ?_
  show (Shape.enumerate [count]).map
      (fun lane => ENNReal.mul
        (Probability.Analysis.categoricalShare (Ch.Carrier.Lanes.indexLanes count).list
          (fun _ => NNReal.one) lane)
        (Code.kernelAt body.1 body.2 (lane, dualInput) set)) =
    (head :: tail).map
      ((fun m => m set) ∘ fun branch =>
        Measure.smul (ENNReal.finite (invNatNN count)) (branch.kernel dualInput))
  refine map_eq_of_zip (Shape.enumerate [count]) (head :: tail) hLen fun pair hMem => ?_
  rw [hShare pair.1, dispatchBranchesAt_kernel_mem head pairs hNodup hMem dualInput]
  show ENNReal.mul (ENNReal.finite (invNatNN count)) (pair.2.kernel dualInput set) =
    Measure.smul (ENNReal.finite (invNatNN count)) (pair.2.kernel dualInput) set
  exact (Measure.smul_apply_measurable _ _ @hSet).symm

/-- Instantiate a law-level generated program at a pure dual argument bound at
the head of its context. -/
@[trust_claim] def instantiateGeneratedAt {context : Ctx} {index ty : Ty}
    (bodyGen : Code.GeneratedAt (index :: context) ty)
    (arg : Dual.Core.dualCtx context ⊢ Dual.Core.dualTy index)
    (argPure : Core.Pure arg) : Code.GeneratedAt context ty where
  program := bodyGen.program.subst (Substitution.single arg)
  safe := Safe.subst bodyGen.program (Substitution.single arg)
    (fun {t} boundVar => by
      cases boundVar with
      | head => exact Safe.of_pure argPure Measure.Set.univ
      | tail inner => exact Safe.var inner)
    bodyGen.safe

private theorem instantiateGeneratedAt_kernel {context : Ctx} {index ty : Ty}
    (bodyGen : Code.GeneratedAt (index :: context) ty)
    (arg : Dual.Core.dualCtx context ⊢ Dual.Core.dualTy index)
    (argPure : Core.Pure arg)
    (dualInput : (environment (Dual.Core.dualCtx context)).Carrier) :
    (instantiateGeneratedAt bodyGen arg argPure).kernel dualInput =
      bodyGen.kernel
        (Safe.Meaning.meaning arg (Safe.of_pure argPure Measure.Set.univ) dualInput, dualInput) := by
  change (Laws.embed .prob (space (Code.entryTy ty))
      (Safe.Meaning.meaning (bodyGen.program.subst (Substitution.single arg)) _ dualInput)).val =
    (Laws.embed .prob (space (Code.entryTy ty))
      (Safe.Meaning.meaning bodyGen.program bodyGen.safe _)).val
  congr 2
  refine Safe.Meaning.subst_at bodyGen.program bodyGen.safe (Substitution.single arg)
    (fun {t} boundVar => by
      cases boundVar with
      | head => exact Safe.of_pure argPure Measure.Set.univ
      | tail inner => exact Safe.var inner)
    (instantiateGeneratedAt bodyGen arg argPure).safe _ _ ?_
  intro t boundVar
  cases boundVar with
  | head => rfl
  | tail inner => exact Safe.Values.var_apply inner _ _

/-- Mix a nonempty list of law-level `.point` generated estimators. -/
@[trust_claim] noncomputable def mixNonemptyAt {context : Ctx} {ty : Ty}
    (head : Code.GeneratedAt context ty) (tail : List (Code.GeneratedAt context ty)) :
    Code.GeneratedAt context ty :=
  match tail with
  | [] => head
  | _ :: _ => scaleByNatAt (tail.length + 1) (unscaledMixAt head tail)

/-- Law-level generated `.point` estimator for a finite nonempty superposition. -/
@[trust_claim] noncomputable def superposeGeneratedAt {context : Ctx} {index ty : Ty}
    (fk : Ch.Surface.Derived.Memo.FiniteKey index)
    (head : index.denote base) (tail : List (index.denote base))
    (bodyGen : Code.GeneratedAt (index :: context) ty) :
    Code.GeneratedAt context ty :=
  mixNonemptyAt
    (instantiateGeneratedAt bodyGen
      (Dual.Core.dualValue (FiniteKey.quote fk head))
      (Dual.Core.dualValue_pure (FiniteKey.quote_pure fk head)))
    (tail.map fun v =>
      instantiateGeneratedAt bodyGen
        (Dual.Core.dualValue (FiniteKey.quote fk v))
        (Dual.Core.dualValue_pure (FiniteKey.quote_pure fk v)))

/-- Law-level finite superposition kernel expansion, with no first-order premise
on `context` or result `ty`. -/
@[trust_claim] theorem kernelAt_superpose_finite {context : Ctx} {index ty : Ty}
    (countable : Key index) (finite : Finite index)
    {body : Code (index :: context) .sfin ty}
    (safe : Safe (.superpose countable body) Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ)
    (input : (environment context).Carrier) :
    Code.kernelAt (.superpose countable body) safe input =
      Measure.listSum (finite.values.map fun value =>
        Code.kernelAt body bodySafe (Space.Comparison.ofAtomic countable.firstOrder value, input)) := by
  have superEq : Code.kernelAt (.superpose countable body) safe input =
      Measure.sum fun position =>
        match (countable.enumeration base).decode position with
        | some value =>
            Code.kernelAt body bodySafe (Space.Comparison.ofAtomic countable.firstOrder value, input)
        | none => Measure.zero (space ty).toMeasurable := by
    change (Safe.Meaning.meaning (.superpose countable body) safe input).val = _
    rw [Safe.Meaning.superpose_everywhere countable body safe bodySafe,
      Space.Countable.superposeValue_apply, SFinite.Law.sum_val]
    congr 1
    funext position
    cases (countable.enumeration base).decode position with
    | none => exact SFinite.zero_val _
    | some _ => rfl
  rw [superEq]
  apply Measure.ext
  intro set measurable
  rw [Measure.sum_apply _ @measurable, Measure.listSum_apply _ @measurable, List.map_map]
  have decoded := Exact.Check.Enumeration.tsum_decode (countable.enumeration base) finite.lists
    (fun value =>
      Code.kernelAt body bodySafe (Space.Comparison.ofAtomic countable.firstOrder value, input) set)
  refine (ENNReal.tsum_congr fun position => ?_).trans (decoded.trans (listSum_eq _))
  cases (countable.enumeration base).decode position with
  | none => exact Measure.zero_apply set
  | some _ => rfl

/-- Law-level soundness of the finite nonempty superposition ADEV rule at
arbitrary QBS `context` and result type `ty`. -/
@[trust_claim] theorem superposeFiniteSoundAt {context : Ctx} {index ty : Ty}
    (countable : Key index) (fk : Ch.Surface.Derived.Memo.FiniteKey index)
    (fkKey : fk.key = countable)
    {body : Code (index :: context) .sfin ty}
    (head : index.denote base) (tail : List (index.denote base))
    (hList : (FiniteKey.finite fk).values = head :: tail)
    {bodySafe : Safe body Measure.Set.univ}
    {bodyGen : Code.GeneratedAt (index :: context) ty}
    (loss : Rules.LossAt context ty side)
    (bodySound : Rules.SoundAt bodySafe bodyGen (loss.weaken index)) :
    Rules.SoundAt (Safe.superpose countable (Safe.safe_restrict body (fun _ _ => trivial) bodySafe))
      (superposeGeneratedAt fk head tail bodyGen) loss := by
  intro curve dualInput related inside
  let branchGen (v : index.denote base) : Code.GeneratedAt context ty :=
    instantiateGeneratedAt bodyGen
      (Dual.Core.dualValue (FiniteKey.quote fk v))
      (Dual.Core.dualValue_pure (FiniteKey.quote_pure fk v))
  have branchSound : ∀ v : index.denote base,
      ∃ (objective : selection.Carrier → selection.Carrier) (slope : selection.Carrier),
        NearZeroOn side (fun step =>
          HasRealIntegral
            (Code.kernelAt body bodySafe (Space.Comparison.ofAtomic fk.key.firstOrder v, curve step))
            (loss.value (curve step)) (objective step)) ∧
        HasDerivativeOn side objective zero slope ∧
        Estimates ((branchGen v).kernel dualInput)
          (loss.primalReadout dualInput) (loss.tangentReadout dualInput)
          (objective zero) slope := by
    intro v
    have qRel := Rules.meaning_outcomeRelated (side := side)
      (FiniteKey.quote fk v) (FiniteKey.quote_pure fk v) related
      (fun raw _ => finiteKey_quote_admissible fk v raw)
    have qSafe := Safe.of_pure (FiniteKey.quote_pure (context := context) fk v) Measure.Set.univ
    have qEq : (fun step => Safe.Meaning.meaning (FiniteKey.quote (context := context) fk v)
          qSafe (curve step)) =
        fun _ => Space.Comparison.ofAtomic fk.key.firstOrder v :=
      funext fun step => finiteKey_meaning_quote fk v qSafe (curve step)
    rw [qEq] at qRel
    have qdSafe := Safe.of_pure
      (Dual.Core.dualValue_pure (FiniteKey.quote_pure (context := context) fk v)) Measure.Set.univ
    obtain ⟨obj, slp, near, deriv, est⟩ :=
      bodySound (fun step => (Space.Comparison.ofAtomic fk.key.firstOrder v, curve step))
        (Safe.Meaning.meaning (Dual.Core.dualValue (FiniteKey.quote (context := context) fk v))
          qdSafe dualInput, dualInput)
        (Rules.CurveRelated.cons qRel related) inside
    refine ⟨obj, slp, near, deriv, ?_⟩
    dsimp only [branchGen]
    rw [instantiateGeneratedAt_kernel]
    exact Rules.LossDataAt.weaken_estimates loss.toLossDataAt index est
  have combine : ∀ (vs : List (index.denote base)),
      ∃ (objective : selection.Carrier → selection.Carrier) (slope : selection.Carrier),
        NearZeroOn side (fun step =>
          HasRealIntegral
            (Measure.listSum (vs.map fun v =>
              Code.kernelAt body bodySafe
                (Space.Comparison.ofAtomic fk.key.firstOrder v, curve step)))
            (loss.value (curve step)) (objective step)) ∧
        HasDerivativeOn side objective zero slope ∧
        ∀ factor : NNReal,
          Estimates
            (Measure.listSum (vs.map fun v =>
              Measure.smul (ENNReal.finite factor) ((branchGen v).kernel dualInput)))
            (loss.primalReadout dualInput) (loss.tangentReadout dualInput)
            (mul factor.toReal (objective zero)) (mul factor.toReal slope) := by
    intro vs
    induction vs with
    | nil =>
        refine ⟨fun _ => zero, zero,
          ⟨one, one_positive, fun step _ =>
            zero_hasRealIntegral (loss.value_measurable (curve (side.along step)))⟩,
          hasDerivativeOn_const zero zero, fun factor => ?_⟩
        rw [mul_zero]
        exact ⟨zero_hasRealIntegral (loss.primalReadout_measurable dualInput),
          zero_hasRealIntegral (loss.tangentReadout_measurable dualInput)⟩
    | cons v rest ih =>
        obtain ⟨obj₁, slp₁, near₁, deriv₁, est₁⟩ := branchSound v
        obtain ⟨obj₂, slp₂, near₂, deriv₂, est₂⟩ := ih
        refine ⟨fun step => add (obj₁ step) (obj₂ step), add slp₁ slp₂, ?_,
          hasDerivativeOn_add deriv₁ deriv₂, fun factor => ?_⟩
        · obtain ⟨radius, pos, holds⟩ := NearZeroOn.and near₁ near₂
          exact ⟨radius, pos, fun step small =>
            add_hasRealIntegral (holds step small).1 (holds step small).2⟩
        · rw [mul_add, mul_add]
          exact ⟨add_hasRealIntegral
              (smul_hasRealIntegral _ _ factor est₁.primalMean) (est₂ factor).primalMean,
            add_hasRealIntegral
              (smul_hasRealIntegral _ _ factor est₁.tangentMean) (est₂ factor).tangentMean⟩
  have sourceEq : ∀ step,
      Code.kernelAt (.superpose countable body)
          (Safe.superpose countable (Safe.safe_restrict body (fun _ _ => trivial) bodySafe))
          (curve step) =
        Measure.listSum ((head :: tail).map fun v =>
          Code.kernelAt body bodySafe
            (Space.Comparison.ofAtomic fk.key.firstOrder v, curve step)) := by
    intro step
    subst fkKey
    rw [kernelAt_superpose_finite fk.key (FiniteKey.finite fk) _ bodySafe (curve step), hList]
  cases tail with
  | nil =>
      obtain ⟨objective, slope, near, deriv, est⟩ := branchSound head
      refine ⟨objective, slope, ?_, deriv, est⟩
      obtain ⟨radius, pos, holds⟩ := near
      refine ⟨radius, pos, fun step small => ?_⟩
      dsimp only
      rw [sourceEq (side.along step)]
      show HasRealIntegral
        (Measure.add
          (Code.kernelAt body bodySafe
            (Space.Comparison.ofAtomic fk.key.firstOrder head, curve (side.along step)))
          (Measure.zero _))
        (loss.value (curve (side.along step))) (objective (side.along step))
      rw [← add_zero (objective (side.along step))]
      exact add_hasRealIntegral (holds step small)
        (zero_hasRealIntegral (loss.value_measurable (curve (side.along step))))
  | cons next rest =>
      obtain ⟨objective, slope, near, deriv, estScaled⟩ := combine (head :: next :: rest)
      refine ⟨objective, slope, ?_, deriv, ?_⟩
      · obtain ⟨radius, pos, holds⟩ := near
        refine ⟨radius, pos, fun step small => ?_⟩
        dsimp only
        rw [sourceEq (side.along step)]
        exact holds step small
      · let tailGens := (next :: rest).map branchGen
        have hMixEq :
            (superposeGeneratedAt fk head (next :: rest) bodyGen).kernel dualInput =
              (scaleByNatAt (tailGens.length + 1)
                (unscaledMixAt (branchGen head) tailGens)).kernel dualInput := rfl
        rw [hMixEq]
        have hUnscaled : (unscaledMixAt (branchGen head) tailGens).kernel dualInput =
            Measure.listSum ((head :: next :: rest).map fun v =>
              Measure.smul (ENNReal.finite (invNatNN (tailGens.length + 1)))
                ((branchGen v).kernel dualInput)) := by
          rw [unscaledMixAt_kernel (branchGen head) tailGens dualInput]
          simp only [tailGens, List.map_cons, List.map_map]
          rfl
        have hEst := scaleByNatAt_estimates loss.toLossDataAt dualInput (tailGens.length + 1)
          (unscaledMixAt (branchGen head) tailGens)
          (hUnscaled ▸ estScaled (invNatNN (tailGens.length + 1)))
        rw [← mul_assoc, nat_mul_invNat tailGens.length, one_mul,
          ← mul_assoc, nat_mul_invNat tailGens.length, one_mul] at hEst
        exact hEst

end SuperposeAt

end RePPL.Inference.ADEV.Rules.Constructs

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
