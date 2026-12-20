module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.ADEV.Reverse.Unzip.Value
meta import Trust.Claim

@[expose] public section

/-! Structural pure-value splits: `unit`, literals, nullary ops, equality tests,
pairs, projections, and conditional `ite`. -/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Reverse.Unzip

open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space
open RePPL.Inference.ADEV.Reverse.Interface
open RePPL.Inference.ADEV.Reverse.Linear
open RePPL.Inference.ADEV.Reverse.Linear.Phrase
open RePPL.Inference.ADEV.Reverse.Staging

/-! ### Constants, literals, and discrete comparisons -/

/-- Split `Phrase.unit`. -/
noncomputable def ValueSplit.unit {context : Ctx} (tracked : TrackedCtx context)
    (ctxFree : SumFree (ctxTy context)) :
    ValueSplit tracked (trivial : Tracked .unit) (Phrase.unit : Val context .unit) rfl :=
  ValueSplit.zeroTangent tracked trivial ctxFree .unit .unit Phrase.unit rfl (fun _ _ => rfl)

private theorem literalJet_denote {place : LiteralPlace} :
    {ty : Ty} → (form : LiteralForm place ty) → (h : place = .entry) →
    (tr : Tracked ty) → (val : form.Carrier) →
    (form.dualAt h).denote base (form.jetAt h val) =
      zip tr (form.denote base val) (Fiber.zero ty (form.denote base val))
  | _, .bool, _, _, _ => rfl
  | _, .nat, _, _, _ => rfl
  | _, .real .all, _, _, _ => Prod.ext rfl (Subtype.ext Dedekind.ofRat_zero)
  | _, .real .nonneg, _, _, _ => Prod.ext rfl (Subtype.ext Dedekind.ofRat_zero)
  | _, .real .positive, _, _, _ => Prod.ext rfl (Subtype.ext Dedekind.ofRat_zero)
  | _, .real .nonzero, _, _, _ => Prod.ext rfl (Subtype.ext Dedekind.ofRat_zero)
  | _, .real .aboveMinusOne, _, _, _ => Prod.ext rfl (Subtype.ext Dedekind.ofRat_zero)
  | _, .real .unitInterval, _, _, _ => rfl
  | _, .index _, _, _, _ => rfl
  | _, .product l r, _, tr, pair =>
      Interface.congrBoth Prod.mk (literalJet_denote l rfl tr.1 pair.1) (literalJet_denote r rfl tr.2 pair.2)
  | _, .tensor shape elem, _, tr, tbl => funext fun idx => by
      have hMap : ∀ {s : Shape} (f : elem.Carrier → (elem.dualAt rfl).Carrier)
          (c : Shape.Curried s elem.Carrier) (i : Shape.Index s),
          Shape.Curried.apply (Shape.Curried.map f c) i = f (Shape.Curried.apply c i) := by
        intro s f c i
        induction s with
        | nil => rfl
        | cons _ _ ih => exact ih (c i.1) i.2
      change (elem.dualAt rfl).denote base (Shape.Curried.apply (Shape.Curried.map (elem.jetAt rfl) tbl) idx) = _
      rw [hMap]
      exact literalJet_denote elem rfl tr (Shape.Curried.apply tbl idx)
  | _, .atom, h, _, _ => nomatch h

theorem literalForm_sumFree {place : LiteralPlace} :
    {ty : Ty} → LiteralForm place ty → SumFree ty
  | _, .bool => .bool
  | _, .nat => .nat
  | _, .atom => .atom
  | _, .real d => .real d
  | _, .index s => .index s
  | _, .product l r => .product (literalForm_sumFree l) (literalForm_sumFree r)
  | _, .tensor s e => .tensor s (literalForm_sumFree e)

theorem literalForm_firstOrder {place : LiteralPlace} :
    {ty : Ty} → LiteralForm place ty → FirstOrder ty
  | _, .bool => .bool
  | _, .nat => .nat
  | _, .atom => .atom
  | _, .real d => .real d
  | _, .index s => .index s
  | _, .product l r => .product (literalForm_firstOrder l) (literalForm_firstOrder r)
  | _, .tensor s e => .tensor s (literalForm_firstOrder e)

theorem literalTop_denote {context : Ctx} :
    {ty : Ty} → (form : LiteralForm .top ty) → (tr : Tracked ty) → (val : form.Carrier) →
    (env : Env base (Dual.Core.dualCtx context)) →
    (Dual.Core.dualValue (Phrase.literal form val : Val context ty)).eval base
        (Dual.Core.dualValue_pure rfl) env =
      zip tr (form.denote base val) (Fiber.zero ty (form.denote base val))
  | _, .bool, _, _, _ => by
      simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, LiteralForm.dualValue,
        phrase_eval, zip, ty_walk, zipAlgebra]
  | _, .nat, _, _, _ => by
      simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, LiteralForm.dualValue,
        phrase_eval, zip, ty_walk, zipAlgebra]
  | _, .atom, _, _, _ => by
      simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, LiteralForm.dualValue,
        phrase_eval, zip, ty_walk, zipAlgebra]
  | _, .index _, _, _, _ => by
      simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, LiteralForm.dualValue,
        phrase_eval, zip, ty_walk, zipAlgebra]
  | _, .real .unitInterval, _, _, _ => by
      simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, LiteralForm.dualValue,
        phrase_eval, zip, ty_walk, zipAlgebra, zipLane]
  | _, .real .all, _, _, _ => by
      simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, LiteralForm.dualValue,
        phrase_eval, zip, ty_walk, zipAlgebra, zipLane]
      exact Prod.ext rfl (Subtype.ext Dedekind.ofRat_zero)
  | _, .real .nonneg, _, _, _ => by
      simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, LiteralForm.dualValue,
        phrase_eval, zip, ty_walk, zipAlgebra, zipLane]
      exact Prod.ext rfl (Subtype.ext Dedekind.ofRat_zero)
  | _, .real .positive, _, _, _ => by
      simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, LiteralForm.dualValue,
        phrase_eval, zip, ty_walk, zipAlgebra, zipLane]
      exact Prod.ext rfl (Subtype.ext Dedekind.ofRat_zero)
  | _, .real .nonzero, _, _, _ => by
      simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, LiteralForm.dualValue,
        phrase_eval, zip, ty_walk, zipAlgebra, zipLane]
      exact Prod.ext rfl (Subtype.ext Dedekind.ofRat_zero)
  | _, .real .aboveMinusOne, _, _, _ => by
      simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, LiteralForm.dualValue,
        phrase_eval, zip, ty_walk, zipAlgebra, zipLane]
      exact Prod.ext rfl (Subtype.ext Dedekind.ofRat_zero)
  | .tensor shape element, .tensor _ elem, tr, tbl, _ => funext fun idx => by
      have hMap : ∀ {s : Shape} (f : elem.Carrier → (elem.dualAt rfl).Carrier)
          (c : Shape.Curried s elem.Carrier) (i : Shape.Index s),
          Shape.Curried.apply (Shape.Curried.map f c) i = f (Shape.Curried.apply c i) := by
        intro s f c i
        induction s with
        | nil => rfl
        | cons _ _ ih => exact ih (c i.1) i.2
      simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, LiteralForm.dualValue,
        phrase_eval, LiteralForm.denote]
      change (elem.dualAt rfl).denote base
          (Shape.Curried.apply (Shape.Curried.map (elem.jetAt rfl) tbl) idx) =
        zip (ty := element) tr (elem.denote base (Shape.Curried.apply tbl idx))
          (Fiber.zero element (elem.denote base (Shape.Curried.apply tbl idx)))
      rw [hMap]
      exact literalJet_denote elem rfl tr (Shape.Curried.apply tbl idx)

/-- Split any Church literal `Phrase.literal form val`. -/
noncomputable def ValueSplit.literal {context : Ctx} {ty : Ty}
    (tracked : TrackedCtx context) (resultTracked : Tracked ty)
    (ctxFree : SumFree (ctxTy context))
    (form : LiteralForm .top ty) (val : form.Carrier) :
    ValueSplit tracked resultTracked (Phrase.literal form val : Val context ty) rfl :=
  ValueSplit.zeroTangent tracked resultTracked ctxFree
    (literalForm_sumFree form) (literalForm_firstOrder form)
    (Phrase.literal form val) rfl fun env dir => by
      have hLit : (Phrase.literal form val : Val context ty).eval base rfl env =
          form.denote base val := literal_eval form val rfl env
      rw [hLit]
      exact literalTop_denote form resultTracked val (zipEnv tracked env dir)

/-- Split a nullary primitive (`pi`). -/
noncomputable def ValueSplit.nullary {context : Ctx} {ty : Ty}
    (tracked : TrackedCtx context) (resultTracked : Tracked ty)
    (ctxFree : SumFree (ctxTy context)) (free : SumFree ty) (op : NullaryOp ty) :
    ValueSplit tracked resultTracked (Phrase.nullary op : Val context ty) rfl :=
  ValueSplit.zeroTangent tracked resultTracked ctxFree
    free op.firstOrder (Phrase.nullary op) rfl fun _ _ => by
      cases op with
      | pi =>
          simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.NullaryOp.dual,
            phrase_eval, zip, ty_walk, zipAlgebra, zipLane]
          exact Prod.ext rfl (Subtype.ext Dedekind.ofRat_zero)
      | positions _ => exact False.elim resultTracked

/-- Split `atomEq`. -/
noncomputable def ValueSplit.atomEq {context : Ctx}
    (tracked : TrackedCtx context) (ctxFree : SumFree (ctxTy context))
    {left right : Val context .atom} {leftPure : Pure left} {rightPure : Pure right}
    (sLeft : ValueSplit tracked trivial left leftPure)
    (sRight : ValueSplit tracked trivial right rightPure) :
    ValueSplit tracked (trivial : Tracked .bool)
      (Phrase.atomEq left right) (pair_pure_val leftPure rightPure) :=
  ValueSplit.zeroTangent tracked trivial ctxFree .bool .bool
    (Phrase.atomEq left right) (pair_pure_val leftPure rightPure) fun env dir => by
      simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, phrase_eval, zip, ty_walk, zipAlgebra]
      have hL := sLeft.dual_root env dir
      have hR := sRight.dual_root env dir
      simp only [zip, ty_walk, zipAlgebra] at hL hR
      rw [hL, hR]

/-- Split `indexEq`. -/
noncomputable def ValueSplit.indexEq {context : Ctx} {shape : Shape}
    (tracked : TrackedCtx context) (ctxFree : SumFree (ctxTy context))
    {left right : Val context (.index shape)} {leftPure : Pure left} {rightPure : Pure right}
    (sLeft : ValueSplit tracked trivial left leftPure)
    (sRight : ValueSplit tracked trivial right rightPure) :
    ValueSplit tracked (trivial : Tracked .bool)
      (Phrase.indexEq left right) (pair_pure_val leftPure rightPure) :=
  ValueSplit.zeroTangent tracked trivial ctxFree .bool .bool
    (Phrase.indexEq left right) (pair_pure_val leftPure rightPure) fun env dir => by
      simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, phrase_eval, zip, ty_walk, zipAlgebra]
      have hL := sLeft.dual_root env dir
      have hR := sRight.dual_root env dir
      simp only [zip, ty_walk, zipAlgebra] at hL hR
      rw [hL, hR]

/-! ### Pairs and projections -/

/-- Split `Phrase.pair left right`, evaluating each operand once and combining
their saved tapes. -/
noncomputable def ValueSplit.pair {context : Ctx} {left right : Ty}
    {tracked : TrackedCtx context} {leftTracked : Tracked left} {rightTracked : Tracked right}
    (ctxFree : SumFree (ctxTy context))
    {lVal : Val context left} {lPure : Pure lVal}
    {rVal : Val context right} {rPure : Pure rVal}
    (sLeft : ValueSplit tracked leftTracked lVal lPure)
    (sRight : ValueSplit tracked rightTracked rVal rPure) :
    ValueSplit tracked (⟨leftTracked, rightTracked⟩ : Tracked (.product left right))
      (Phrase.pair lVal rVal) (pair_pure_val lPure rPure) :=
  let lTape := Ty.product left sLeft.saved
  let rTape := Ty.product right sRight.saved
  let primal : Val context (.product (.product left right) (.product sLeft.saved sRight.saved)) :=
    Linear.Phrase.letIn sLeft.primalAndTape
      (Linear.Phrase.letIn (sRight.primalAndTape.weaken lTape)
        (Phrase.pair
          (Phrase.pair (Phrase.projectFirst (Phrase.var (.tail .head)))
            (Phrase.projectFirst (Phrase.var .head)))
          (Phrase.pair (Phrase.projectSecond (Phrase.var (.tail .head)))
            (Phrase.projectSecond (Phrase.var .head)))))
  let primalPure : Pure primal :=
    letIn_pure_val sLeft.primalAndTape_pure
      (letIn_pure_val (rename_pure_val sRight.primalAndTape_pure _)
        (pair_pure_val
          (pair_pure_val
            (projectFirst_pure_val (Inference.ADEV.Code.var_pure sLeft.tape_total _))
            (projectFirst_pure_val (Inference.ADEV.Code.var_pure sRight.tape_total _)))
          (pair_pure_val
            (projectSecond_pure_val (Inference.ADEV.Code.var_pure sLeft.tape_total _))
            (projectSecond_pure_val (Inference.ADEV.Code.var_pure sRight.tape_total _)))))
  let hPrimalEval : ∀ env,
      primal.eval base primalPure env =
        (((sLeft.primalAndTape.eval base sLeft.primalAndTape_pure env).1,
          (sRight.primalAndTape.eval base sRight.primalAndTape_pure env).1),
         ((sLeft.primalAndTape.eval base sLeft.primalAndTape_pure env).2,
          (sRight.primalAndTape.eval base sRight.primalAndTape_pure env).2)) := fun env => by
    refine letIn_eval_of _ _ primalPure env
      (code := sLeft.primalAndTape.eval base sLeft.primalAndTape_pure env) rfl ?_
    refine letIn_eval_of _ _ _ _
      (code := sRight.primalAndTape.eval base sRight.primalAndTape_pure env)
      (Val.eval_weakened sRight.primalAndTape lTape _ sRight.primalAndTape_pure _ env) ?_
    simp only [phrase_eval, Var.get]
  { free := .product sLeft.free sRight.free
    firstOrder := .product sLeft.firstOrder sRight.firstOrder
    saved := .product sLeft.saved sRight.saved
    savedType := .product sLeft.savedType sRight.savedType
    primalAndTape := primal
    primalAndTape_pure := primalPure
    primal_eq := fun env => by
      rw [hPrimalEval env]
      exact (Interface.congrBoth Prod.mk (sLeft.primal_eq env) (sRight.primal_eq env)).trans
        (pair_eval lVal rVal (pair_pure_val lPure rPure) env).symm
    residual := fun {tapeContext} env envSubst tape =>
      let fullTy := Ty.product (.product left right) (.product sLeft.saved sRight.saved)
      let fullTotal : fullTy.total = true := Phrase.admitted_total _ tape.pure
      let t := TapeRead.head (context := tapeContext) fullTotal
      let env' := fun (st : Env base (fullTy :: tapeContext)) => env st.2
      let subst' := envSubst.weaken fullTy
      let readL : TapeRead (fullTy :: tapeContext) lTape :=
        ⟨.pair (.projectFirst (.projectFirst t.value))
            (.projectFirst (.projectSecond t.value)),
          pair_pure_val (projectFirst_pure_val (projectFirst_pure_val t.pure))
            (projectFirst_pure_val (projectSecond_pure_val t.pure))⟩
      let readR : TapeRead (fullTy :: tapeContext) rTape :=
        ⟨.pair (.projectSecond (.projectFirst t.value))
            (.projectSecond (.projectSecond t.value)),
          pair_pure_val (projectSecond_pure_val (projectFirst_pure_val t.pure))
            (projectSecond_pure_val (projectSecond_pure_val t.pure))⟩
      .withLocal
        (sourcePoint := fun (st : Env base (fullTy :: tapeContext)) => Env.toTy (env st.2))
        (targetPoint := fun (st : Env base (fullTy :: tapeContext)) =>
          (Phrase.pair lVal rVal).eval base (pair_pure_val lPure rPure) (env st.2))
        tape
        (.compose
          (.transport (ty := .product left right)
            (sourcePoint := fun (st : Env base (fullTy :: tapeContext)) =>
              (lVal.eval base lPure (env' st), rVal.eval base rPure (env' st)))
            (targetPoint := fun (st : Env base (fullTy :: tapeContext)) =>
              (Phrase.pair lVal rVal).eval base (pair_pure_val lPure rPure) (env' st))
            (.product sLeft.free sRight.free))
          (.pair (sLeft.residual env' subst' readL) (sRight.residual env' subst' readR)))
    reads := fun env envSubst tape =>
      ⟨freeEnds ctxFree (.product sLeft.free sRight.free),
        freeEnds ctxFree (.product sLeft.free sRight.free),
        freeEnds (.product sLeft.free sRight.free) (.product sLeft.free sRight.free),
        freeEnds ctxFree (.product sLeft.free sRight.free),
        sLeft.reads _ _ _, sRight.reads _ _ _⟩
    dual_eq := fun {tapeContext} env envSubst tape recorded dir envAgrees consistent => by
      let fullTy := Ty.product (.product left right) (.product sLeft.saved sRight.saved)
      let fullTotal : fullTy.total = true := Phrase.admitted_total _ tape.pure
      let t := TapeRead.head (context := tapeContext) fullTotal
      let env' := fun (st : Env base (fullTy :: tapeContext)) => env st.2
      let subst' := envSubst.weaken fullTy
      let st : Env base (fullTy :: tapeContext) := (tape.at recorded, recorded)
      let readL : TapeRead (fullTy :: tapeContext) lTape :=
        ⟨.pair (.projectFirst (.projectFirst t.value))
            (.projectFirst (.projectSecond t.value)),
          pair_pure_val (projectFirst_pure_val (projectFirst_pure_val t.pure))
            (projectFirst_pure_val (projectSecond_pure_val t.pure))⟩
      let readR : TapeRead (fullTy :: tapeContext) rTape :=
        ⟨.pair (.projectSecond (.projectFirst t.value))
            (.projectSecond (.projectSecond t.value)),
          pair_pure_val (projectSecond_pure_val (projectFirst_pure_val t.pure))
            (projectSecond_pure_val (projectSecond_pure_val t.pure))⟩
      have hTape := consistent.trans (hPrimalEval (env recorded))
      have hAgrees' : Substitution.Agrees base subst'.subst (env recorded) st :=
        TapeSubst.weaken_agrees fullTy envSubst envAgrees (tape.at recorded)
      have hL := sLeft.dual_eq env' subst' readL st dir hAgrees' (by
        simp only [readL, TapeRead.at, phrase_eval, t, TapeRead.head, Var.get, st]
        change ((tape.at recorded).1.1, (tape.at recorded).2.1) = _
        rw [hTape]
        rfl)
      have hR := sRight.dual_eq env' subst' readR st dir hAgrees' (by
        simp only [readR, TapeRead.at, phrase_eval, t, TapeRead.head, Var.get, st]
        change ((tape.at recorded).1.2, (tape.at recorded).2.2) = _
        rw [hTape]
        rfl)
      have hDualPair :
          (Dual.Core.dualValue (Phrase.pair lVal rVal)).eval base
              (Dual.Core.dualValue_pure (pair_pure_val lPure rPure))
              (zipEnv tracked (env recorded) dir) =
            ((Dual.Core.dualValue lVal).eval base (Dual.Core.dualValue_pure lPure)
                (zipEnv tracked (env recorded) dir),
             (Dual.Core.dualValue rVal).eval base (Dual.Core.dualValue_pure rPure)
                (zipEnv tracked (env recorded) dir)) := by
        simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, phrase_eval]
      refine hDualPair.trans ?_
      rw [hL, hR]
      let fPair : Fiber (.product left right)
          (lVal.eval base lPure (env recorded), rVal.eval base rPure (env recorded)) :=
        ((sLeft.residual env' subst' readL).denote st dir,
         (sRight.residual env' subst' readR).denote st dir)
      exact (zip_transport (.product sLeft.free sRight.free)
        (⟨leftTracked, rightTracked⟩ : Tracked (.product left right))
        (pair_eval lVal rVal (pair_pure_val lPure rPure) (env recorded)).symm fPair).symm }

/-- Split `Phrase.projectFirst pairVal`. -/
noncomputable def ValueSplit.projectFirst {context : Ctx} {left right : Ty}
    {tracked : TrackedCtx context} {leftTracked : Tracked left} {rightTracked : Tracked right}
    (ctxFree : SumFree (ctxTy context))
    {pairVal : Val context (.product left right)} {pairPure : Pure pairVal}
    (sPair : ValueSplit tracked (⟨leftTracked, rightTracked⟩ : Tracked (.product left right))
      pairVal pairPure) :
    ValueSplit tracked leftTracked (Phrase.projectFirst pairVal) (projectFirst_pure_val pairPure) :=
  let pairTape := Ty.product (.product left right) sPair.saved
  let primal : Val context (.product left (.product right sPair.saved)) :=
    Linear.Phrase.letIn sPair.primalAndTape
      (Phrase.pair (Phrase.projectFirst (Phrase.projectFirst (Phrase.var .head)))
        (Phrase.pair (Phrase.projectSecond (Phrase.projectFirst (Phrase.var .head)))
          (Phrase.projectSecond (Phrase.var .head))))
  let primalPure : Pure primal :=
    letIn_pure_val sPair.primalAndTape_pure
      (pair_pure_val
        (projectFirst_pure_val (projectFirst_pure_val (Inference.ADEV.Code.var_pure sPair.tape_total _)))
        (pair_pure_val
          (projectSecond_pure_val (projectFirst_pure_val (Inference.ADEV.Code.var_pure sPair.tape_total _)))
          (projectSecond_pure_val (Inference.ADEV.Code.var_pure sPair.tape_total _))))
  let hPrimalEval : ∀ env,
      primal.eval base primalPure env =
        ((sPair.primalAndTape.eval base sPair.primalAndTape_pure env).1.1,
         ((sPair.primalAndTape.eval base sPair.primalAndTape_pure env).1.2,
          (sPair.primalAndTape.eval base sPair.primalAndTape_pure env).2)) := fun env => by
    refine letIn_eval_of _ _ primalPure env
      (code := sPair.primalAndTape.eval base sPair.primalAndTape_pure env) rfl ?_
    simp only [phrase_eval, Var.get]
  { free := sPair.free.left
    firstOrder := sPair.firstOrder.product_left
    saved := .product right sPair.saved
    savedType := .product sPair.firstOrder.product_right sPair.savedType
    primalAndTape := primal
    primalAndTape_pure := primalPure
    primal_eq := fun env => by
      rw [hPrimalEval env]
      exact (congrArg Prod.fst (sPair.primal_eq env)).trans
        (projectFirst_eval pairVal (projectFirst_pure_val pairPure) env).symm
    residual := fun {tapeContext} env envSubst tape =>
      let readPair : TapeRead tapeContext pairTape :=
        ⟨.pair (.pair (.projectFirst tape.value) (.projectFirst (.projectSecond tape.value)))
            (.projectSecond (.projectSecond tape.value)),
          pair_pure_val
            (pair_pure_val (projectFirst_pure_val tape.pure)
              (projectFirst_pure_val (projectSecond_pure_val tape.pure)))
            (projectSecond_pure_val (projectSecond_pure_val tape.pure))⟩
      .compose
        (.transport (sourcePoint := fun t => (pairVal.eval base pairPure (env t)).1)
          (targetPoint := fun t =>
            (Phrase.projectFirst pairVal).eval base (projectFirst_pure_val pairPure) (env t))
          sPair.free.left)
        (.compose .fst (sPair.residual env envSubst readPair))
    reads := fun env envSubst tape =>
      ⟨freeEnds ctxFree sPair.free.left,
        freeEnds sPair.free.left sPair.free.left,
        freeEnds ctxFree sPair.free.left,
        freeEnds sPair.free sPair.free.left,
        sPair.reads _ _ _⟩
    dual_eq := fun {tapeContext} env envSubst tape recorded dir envAgrees consistent => by
      let readPair : TapeRead tapeContext pairTape :=
        ⟨.pair (.pair (.projectFirst tape.value) (.projectFirst (.projectSecond tape.value)))
            (.projectSecond (.projectSecond tape.value)),
          pair_pure_val
            (pair_pure_val (projectFirst_pure_val tape.pure)
              (projectFirst_pure_val (projectSecond_pure_val tape.pure)))
            (projectSecond_pure_val (projectSecond_pure_val tape.pure))⟩
      have hTape := consistent.trans (hPrimalEval (env recorded))
      have hP := sPair.dual_eq env envSubst readPair recorded dir envAgrees (by
        simp only [readPair, TapeRead.at, phrase_eval]
        change (((tape.at recorded).1, (tape.at recorded).2.1), (tape.at recorded).2.2) = _
        rw [hTape]
        rfl)
      have hDualFst :
          (Dual.Core.dualValue (Phrase.projectFirst pairVal)).eval base
              (Dual.Core.dualValue_pure (projectFirst_pure_val pairPure))
              (zipEnv tracked (env recorded) dir) =
            ((Dual.Core.dualValue pairVal).eval base (Dual.Core.dualValue_pure pairPure)
                (zipEnv tracked (env recorded) dir)).1 := by
        simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, phrase_eval]
      refine hDualFst.trans ?_
      rw [hP]
      exact (zip_transport sPair.free.left leftTracked
        (projectFirst_eval pairVal (projectFirst_pure_val pairPure) (env recorded)).symm _).symm }

/-- Split `Phrase.projectSecond pairVal`. -/
noncomputable def ValueSplit.projectSecond {context : Ctx} {left right : Ty}
    {tracked : TrackedCtx context} {leftTracked : Tracked left} {rightTracked : Tracked right}
    (ctxFree : SumFree (ctxTy context))
    {pairVal : Val context (.product left right)} {pairPure : Pure pairVal}
    (sPair : ValueSplit tracked (⟨leftTracked, rightTracked⟩ : Tracked (.product left right))
      pairVal pairPure) :
    ValueSplit tracked rightTracked (Phrase.projectSecond pairVal) (projectSecond_pure_val pairPure) :=
  let pairTape := Ty.product (.product left right) sPair.saved
  let primal : Val context (.product right (.product left sPair.saved)) :=
    Linear.Phrase.letIn sPair.primalAndTape
      (Phrase.pair (Phrase.projectSecond (Phrase.projectFirst (Phrase.var .head)))
        (Phrase.pair (Phrase.projectFirst (Phrase.projectFirst (Phrase.var .head)))
          (Phrase.projectSecond (Phrase.var .head))))
  let primalPure : Pure primal :=
    letIn_pure_val sPair.primalAndTape_pure
      (pair_pure_val
        (projectSecond_pure_val (projectFirst_pure_val (Inference.ADEV.Code.var_pure sPair.tape_total _)))
        (pair_pure_val
          (projectFirst_pure_val (projectFirst_pure_val (Inference.ADEV.Code.var_pure sPair.tape_total _)))
          (projectSecond_pure_val (Inference.ADEV.Code.var_pure sPair.tape_total _))))
  let hPrimalEval : ∀ env,
      primal.eval base primalPure env =
        ((sPair.primalAndTape.eval base sPair.primalAndTape_pure env).1.2,
         ((sPair.primalAndTape.eval base sPair.primalAndTape_pure env).1.1,
          (sPair.primalAndTape.eval base sPair.primalAndTape_pure env).2)) := fun env => by
    refine letIn_eval_of _ _ primalPure env
      (code := sPair.primalAndTape.eval base sPair.primalAndTape_pure env) rfl ?_
    simp only [phrase_eval, Var.get]
  { free := sPair.free.right
    firstOrder := sPair.firstOrder.product_right
    saved := .product left sPair.saved
    savedType := .product sPair.firstOrder.product_left sPair.savedType
    primalAndTape := primal
    primalAndTape_pure := primalPure
    primal_eq := fun env => by
      rw [hPrimalEval env]
      exact (congrArg Prod.snd (sPair.primal_eq env)).trans
        (projectSecond_eval pairVal (projectSecond_pure_val pairPure) env).symm
    residual := fun {tapeContext} env envSubst tape =>
      let readPair : TapeRead tapeContext pairTape :=
        ⟨.pair (.pair (.projectFirst (.projectSecond tape.value)) (.projectFirst tape.value))
            (.projectSecond (.projectSecond tape.value)),
          pair_pure_val
            (pair_pure_val (projectFirst_pure_val (projectSecond_pure_val tape.pure))
              (projectFirst_pure_val tape.pure))
            (projectSecond_pure_val (projectSecond_pure_val tape.pure))⟩
      .compose
        (.transport (sourcePoint := fun t => (pairVal.eval base pairPure (env t)).2)
          (targetPoint := fun t =>
            (Phrase.projectSecond pairVal).eval base (projectSecond_pure_val pairPure) (env t))
          sPair.free.right)
        (.compose .snd (sPair.residual env envSubst readPair))
    reads := fun env envSubst tape =>
      ⟨freeEnds ctxFree sPair.free.right,
        freeEnds sPair.free.right sPair.free.right,
        freeEnds ctxFree sPair.free.right,
        freeEnds sPair.free sPair.free.right,
        sPair.reads _ _ _⟩
    dual_eq := fun {tapeContext} env envSubst tape recorded dir envAgrees consistent => by
      let readPair : TapeRead tapeContext pairTape :=
        ⟨.pair (.pair (.projectFirst (.projectSecond tape.value)) (.projectFirst tape.value))
            (.projectSecond (.projectSecond tape.value)),
          pair_pure_val
            (pair_pure_val (projectFirst_pure_val (projectSecond_pure_val tape.pure))
              (projectFirst_pure_val tape.pure))
            (projectSecond_pure_val (projectSecond_pure_val tape.pure))⟩
      have hTape := consistent.trans (hPrimalEval (env recorded))
      have hP := sPair.dual_eq env envSubst readPair recorded dir envAgrees (by
        simp only [readPair, TapeRead.at, phrase_eval]
        change (((tape.at recorded).2.1, (tape.at recorded).1), (tape.at recorded).2.2) = _
        rw [hTape]
        rfl)
      have hDualSnd :
          (Dual.Core.dualValue (Phrase.projectSecond pairVal)).eval base
              (Dual.Core.dualValue_pure (projectSecond_pure_val pairPure))
              (zipEnv tracked (env recorded) dir) =
            ((Dual.Core.dualValue pairVal).eval base (Dual.Core.dualValue_pure pairPure)
                (zipEnv tracked (env recorded) dir)).2 := by
        simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, phrase_eval]
      refine hDualSnd.trans ?_
      rw [hP]
      exact (zip_transport sPair.free.right rightTracked
        (projectSecond_eval pairVal (projectSecond_pure_val pairPure) (env recorded)).symm _).symm }

/-! ### Conditional branching (`ite`) -/

/-- Split `Phrase.ite cond onTrue onFalse` using `Lin.select`. -/
noncomputable def ValueSplit.ite {context : Ctx} {ty : Ty}
    {tracked : TrackedCtx context} {resultTracked : Tracked ty}
    (ctxFree : SumFree (ctxTy context))
    {condVal : Val context .bool} {condPure : Pure condVal}
    {onTrue onFalse : Val context ty} {truePure : Pure onTrue} {falsePure : Pure onFalse}
    (sCond : ValueSplit tracked trivial condVal condPure)
    (sTrue : ValueSplit tracked resultTracked onTrue truePure)
    (sFalse : ValueSplit tracked resultTracked onFalse falsePure) :
    ValueSplit tracked resultTracked (Phrase.ite condVal onTrue onFalse)
      (ite_pure_val condPure truePure falsePure) :=
  let tTape := Ty.product ty sTrue.saved
  let fTape := Ty.product ty sFalse.saved
  let savedTy := Ty.product .bool (.product tTape fTape)
  let primal : Val context (.product ty savedTy) :=
    Linear.Phrase.letIn condVal
      (Linear.Phrase.letIn (sTrue.primalAndTape.weaken .bool)
        (Linear.Phrase.letIn ((sFalse.primalAndTape.weaken .bool).weaken tTape)
          (Phrase.pair
            (Phrase.ite (Phrase.var (.tail (.tail .head)))
              (Phrase.projectFirst (Phrase.var (.tail .head)))
              (Phrase.projectFirst (Phrase.var .head)))
            (Phrase.pair (Phrase.var (.tail (.tail .head)))
              (Phrase.pair (Phrase.var (.tail .head)) (Phrase.var .head))))))
  let primalPure : Pure primal :=
    letIn_pure_val condPure
      (letIn_pure_val (rename_pure_val sTrue.primalAndTape_pure _)
        (letIn_pure_val (rename_pure_val (rename_pure_val sFalse.primalAndTape_pure _) _)
          (pair_pure_val
            (ite_pure_val rfl
              (projectFirst_pure_val (Inference.ADEV.Code.var_pure sTrue.tape_total _))
              (projectFirst_pure_val (Inference.ADEV.Code.var_pure sFalse.tape_total _)))
            (pair_pure_val rfl
              (pair_pure_val (Inference.ADEV.Code.var_pure sTrue.tape_total _)
                (Inference.ADEV.Code.var_pure sFalse.tape_total _))))))
  let hPrimalEval : ∀ env,
      primal.eval base primalPure env =
        (cond (condVal.eval base condPure env)
            (sTrue.primalAndTape.eval base sTrue.primalAndTape_pure env).1
            (sFalse.primalAndTape.eval base sFalse.primalAndTape_pure env).1,
         (condVal.eval base condPure env,
          (sTrue.primalAndTape.eval base sTrue.primalAndTape_pure env,
           sFalse.primalAndTape.eval base sFalse.primalAndTape_pure env))) := fun env => by
    refine letIn_eval_of _ _ primalPure env (code := condVal.eval base condPure env) rfl ?_
    refine letIn_eval_of _ _ _ _
      (code := sTrue.primalAndTape.eval base sTrue.primalAndTape_pure env)
      (Val.eval_weakened sTrue.primalAndTape .bool _ sTrue.primalAndTape_pure _ env) ?_
    refine letIn_eval_of _ _ _ _
      (code := sFalse.primalAndTape.eval base sFalse.primalAndTape_pure env)
      ((Val.eval_weakened (sFalse.primalAndTape.weaken .bool) tTape _
          (rename_pure_val sFalse.primalAndTape_pure _) _ _).trans
        (Val.eval_weakened sFalse.primalAndTape .bool _ sFalse.primalAndTape_pure _ env)) ?_
    simp only [phrase_eval, Var.get]
    cases condVal.eval base condPure env <;> rfl
  { free := sTrue.free
    firstOrder := sTrue.firstOrder
    saved := savedTy
    savedType := .product .bool (.product sTrue.tapeType sFalse.tapeType)
    primalAndTape := primal
    primalAndTape_pure := primalPure
    primal_eq := fun env => by
      rw [hPrimalEval env, sTrue.primal_eq env, sFalse.primal_eq env]
      simp only [phrase_eval]
      cases condVal.eval base condPure env <;> rfl
    residual := fun {tapeContext} env envSubst tape =>
      let fullTy := Ty.product ty savedTy
      let fullTotal : fullTy.total = true := Phrase.admitted_total _ tape.pure
      let t := TapeRead.head (context := tapeContext) fullTotal
      let env' := fun (st : Env base (fullTy :: tapeContext)) => env st.2
      let subst' := envSubst.weaken fullTy
      let readCond : TapeRead (fullTy :: tapeContext) .bool := t.second.first
      let readTrue : TapeRead (fullTy :: tapeContext) tTape := t.second.second.first
      let readFalse : TapeRead (fullTy :: tapeContext) fTape := t.second.second.second
      .withLocal
        (sourcePoint := fun (st : Env base (fullTy :: tapeContext)) => Env.toTy (env st.2))
        (targetPoint := fun (st : Env base (fullTy :: tapeContext)) =>
          (Phrase.ite condVal onTrue onFalse).eval base
            (ite_pure_val condPure truePure falsePure) (env st.2))
        tape
        (.compose
          (.transport
            (sourcePoint := fun (st : Env base (fullTy :: tapeContext)) =>
              cond (readCond.at st) (onTrue.eval base truePure (env' st))
                (onFalse.eval base falsePure (env' st)))
            (targetPoint := fun (st : Env base (fullTy :: tapeContext)) =>
              (Phrase.ite condVal onTrue onFalse).eval base
                (ite_pure_val condPure truePure falsePure) (env' st))
            sTrue.free)
          (.compose
            (.select readCond
              (sTrue.residual env' subst' readTrue)
              (sFalse.residual env' subst' readFalse))
            (.transport
              (sourcePoint := fun (st : Env base (fullTy :: tapeContext)) => Env.toTy (env' st))
              (targetPoint := fun (st : Env base (fullTy :: tapeContext)) =>
                cond (readCond.at st) (Env.toTy (env' st)) (Env.toTy (env' st)))
              ctxFree)))
    reads := fun env envSubst tape =>
      ⟨freeEnds ctxFree sTrue.free,
        freeEnds ctxFree sTrue.free,
        freeEnds sTrue.free sTrue.free,
        freeEnds ctxFree sTrue.free,
        ⟨freeEnds ctxFree sTrue.free, sTrue.reads _ _ _, sFalse.reads _ _ _⟩,
        freeEnds ctxFree ctxFree⟩
    dual_eq := fun {tapeContext} env envSubst tape recorded dir envAgrees consistent => by
      let fullTy := Ty.product ty savedTy
      let fullTotal : fullTy.total = true := Phrase.admitted_total _ tape.pure
      let t := TapeRead.head (context := tapeContext) fullTotal
      let env' := fun (st : Env base (fullTy :: tapeContext)) => env st.2
      let subst' := envSubst.weaken fullTy
      let st : Env base (fullTy :: tapeContext) := (tape.at recorded, recorded)
      let readCond : TapeRead (fullTy :: tapeContext) .bool := t.second.first
      let readTrue : TapeRead (fullTy :: tapeContext) tTape := t.second.second.first
      let readFalse : TapeRead (fullTy :: tapeContext) fTape := t.second.second.second
      have hTape := consistent.trans (hPrimalEval (env recorded))
      have hAgrees' : Substitution.Agrees base subst'.subst (env recorded) st :=
        TapeSubst.weaken_agrees fullTy envSubst envAgrees (tape.at recorded)
      have hCondDual := sCond.dual_root (env recorded) dir
      simp only [zip, ty_walk, zipAlgebra] at hCondDual
      have hReadCond : readCond.at st = condVal.eval base condPure (env recorded) := by
        rw [TapeRead.first_at, TapeRead.second_at, TapeRead.head_at, hTape]
      have hReadTrue : readTrue.at st =
          sTrue.primalAndTape.eval base sTrue.primalAndTape_pure (env recorded) := by
        rw [TapeRead.first_at, TapeRead.second_at, TapeRead.second_at, TapeRead.head_at, hTape]
      have hReadFalse : readFalse.at st =
          sFalse.primalAndTape.eval base sFalse.primalAndTape_pure (env recorded) := by
        rw [TapeRead.second_at, TapeRead.second_at, TapeRead.second_at, TapeRead.head_at, hTape]
      have hIteDual :
          (Dual.Core.dualValue (Phrase.ite condVal onTrue onFalse)).eval base
              (Dual.Core.dualValue_pure (ite_pure_val condPure truePure falsePure))
              (zipEnv tracked (env recorded) dir) =
            cond (condVal.eval base condPure (env recorded))
              ((Dual.Core.dualValue onTrue).eval base (Dual.Core.dualValue_pure truePure)
                (zipEnv tracked (env recorded) dir))
              ((Dual.Core.dualValue onFalse).eval base (Dual.Core.dualValue_pure falsePure)
                (zipEnv tracked (env recorded) dir)) := by
        simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, phrase_eval, hCondDual]
        cases condVal.eval base condPure (env recorded) <;> rfl
      have hIteVal :
          (Phrase.ite condVal onTrue onFalse).eval base
              (ite_pure_val condPure truePure falsePure) (env recorded) =
            cond (condVal.eval base condPure (env recorded))
              (onTrue.eval base truePure (env recorded))
              (onFalse.eval base falsePure (env recorded)) := by
        simp only [phrase_eval]
        cases condVal.eval base condPure (env recorded) <;> rfl
      refine hIteDual.trans ?_
      cases hC : condVal.eval base condPure (env recorded) with
      | true =>
          have hRC : readCond.at st = true := hReadCond.trans hC
          have hT := sTrue.dual_eq env' subst' readTrue st dir hAgrees' hReadTrue
          simp only [hC, Bool.cond_true] at hIteVal ⊢
          refine hT.trans ?_
          show zip resultTracked (onTrue.eval base truePure (env recorded))
              ((sTrue.residual env' subst' readTrue).denote st dir) =
            zip resultTracked _
              (Fiber.transport sTrue.free _
                (selectApply
                  ((sTrue.residual env' subst' readTrue).denote st)
                  ((sFalse.residual env' subst' readFalse).denote st)
                  (readCond.at st)
                  (Fiber.transport ctxFree _ dir)))
          generalize hE : readCond.at st = b at hRC ⊢
          subst hRC
          dsimp only [selectApply, Bool.cond_true]
          rw [Fiber.transport_self ctxFree dir]
          exact (zip_transport sTrue.free resultTracked hIteVal.symm _).symm
      | false =>
          have hRC : readCond.at st = false := hReadCond.trans hC
          have hF := sFalse.dual_eq env' subst' readFalse st dir hAgrees' hReadFalse
          simp only [hC, Bool.cond_false] at hIteVal ⊢
          refine hF.trans ?_
          show zip resultTracked (onFalse.eval base falsePure (env recorded))
              ((sFalse.residual env' subst' readFalse).denote st dir) =
            zip resultTracked _
              (Fiber.transport sTrue.free _
                (selectApply
                  ((sTrue.residual env' subst' readTrue).denote st)
                  ((sFalse.residual env' subst' readFalse).denote st)
                  (readCond.at st)
                  (Fiber.transport ctxFree _ dir)))
          generalize hE : readCond.at st = b at hRC ⊢
          subst hRC
          dsimp only [selectApply, Bool.cond_false]
          rw [Fiber.transport_self ctxFree dir]
          exact (zip_transport sTrue.free resultTracked hIteVal.symm _).symm }

end RePPL.Inference.ADEV.Reverse.Unzip
