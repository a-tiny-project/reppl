module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.ADEV.Reverse.Unzip.Value
meta import Trust.Claim

@[expose] public section

/-! Tensor pure-value splits: indexing (`Lin.lane` / `scatterAdd`-backed
`Lin.write`), general `tabulate`, bulk `tabulateGather` (`Lin.gather` /
`Lin.scatterAddUpdates`), sum reduction (`Lin.sum` / `Lin.broadcast`),
`dotGeneral` contractions (`Lin.dotGeneralLeft` / `Lin.dotGeneralRight`), and
`scatterAdd` updates. -/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Reverse.Unzip

open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space
open RePPL.Inference.ADEV.Reverse.Interface
open RePPL.Inference.ADEV.Reverse.Linear
open RePPL.Inference.ADEV.Reverse.Linear.Phrase
open RePPL.Inference.ADEV.Reverse.Staging

private theorem eval_dualCast {context : Ctx} {ty other : Ty} (same : ty = other)
    (value : Val context ty) (pure : Pure (Dual.Core.dualCast same value))
    (valuePure : Pure value) (env : Env base context) :
    (Dual.Core.dualCast same value).eval base pure env =
      same ▸ (value.eval base valuePure env) := by
  subst same
  rfl

/-! ### Tensor indexing (`Lin.lane` whose transpose `Lin.write` lowers to `scatterAdd`) -/

/-- Split `Phrase.tensorIndex tensor index`, saving the index on the tape and
emitting `Lin.lane` (whose transpose `Lin.write` lowers to `Phrase.scatterAdd`
for real elements). -/
noncomputable def ValueSplit.tensorIndex {context : Ctx} {shape : Shape} {element : Ty}
    {tracked : TrackedCtx context} {elemTracked : Tracked element}
    (ctxFree : SumFree (ctxTy context))
    {tensor : Val context (.tensor shape element)} {tensorPure : Pure tensor}
    {index : Val context (.index shape)} {indexPure : Pure index}
    (sTensor : ValueSplit (ty := .tensor shape element) tracked elemTracked tensor tensorPure)
    (sIndex : ValueSplit tracked trivial index indexPure) :
    ValueSplit tracked elemTracked (Phrase.tensorIndex tensor index)
      (Bool.and_eq_true_iff.mpr ⟨tensorPure, indexPure⟩) :=
  let tenTape := Ty.product (.tensor shape element) sTensor.saved
  let savedTy := Ty.product (.index shape) tenTape
  let primal : Val context (.product element savedTy) :=
    Linear.Phrase.letIn sTensor.primalAndTape
      (Linear.Phrase.letIn (index.weaken tenTape)
        (Phrase.pair (Phrase.tensorIndex (Phrase.projectFirst (Phrase.var (.tail .head))) (Phrase.var .head))
          (Phrase.pair (Phrase.var .head) (Phrase.var (.tail .head)))))
  let primalPure : Pure primal :=
    letIn_pure_val sTensor.primalAndTape_pure
      (letIn_pure_val (rename_pure_val indexPure _)
        (pair_pure_val
          (Bool.and_eq_true_iff.mpr
            ⟨projectFirst_pure_val (Inference.ADEV.Code.var_pure sTensor.tape_total _), rfl⟩)
          (pair_pure_val rfl (Inference.ADEV.Code.var_pure sTensor.tape_total _))))
  let hPrimalEval : ∀ env,
      primal.eval base primalPure env =
        ((sTensor.primalAndTape.eval base sTensor.primalAndTape_pure env).1 (index.eval base indexPure env),
         (index.eval base indexPure env,
          sTensor.primalAndTape.eval base sTensor.primalAndTape_pure env)) := fun env => by
    refine letIn_eval_of _ _ primalPure env
      (code := sTensor.primalAndTape.eval base sTensor.primalAndTape_pure env) rfl ?_
    refine letIn_eval_of _ _ _ _
      (code := index.eval base indexPure env)
      (Val.eval_weakened index tenTape _ indexPure _ env) ?_
    simp only [phrase_eval, Var.get]
  { free := sTensor.free.element
    firstOrder := sTensor.firstOrder.tensor_element
    saved := savedTy
    savedType := .product (.index shape) sTensor.tapeType
    primalAndTape := primal
    primalAndTape_pure := primalPure
    primal_eq := fun env => by
      rw [hPrimalEval env, sTensor.primal_eq env]
      exact (tensorIndex_eval tensor index (Bool.and_eq_true_iff.mpr ⟨tensorPure, indexPure⟩) env).symm
    residual := fun {tapeContext} env envSubst tape =>
      let readIdx : TapeRead tapeContext (.index shape) := tape.second.first
      let readTen : TapeRead tapeContext tenTape := tape.second.second
      .compose
        (.transport
          (sourcePoint := fun t => tensor.eval base tensorPure (env t) (readIdx.at t))
          (targetPoint := fun t =>
            (Phrase.tensorIndex tensor index).eval base (Bool.and_eq_true_iff.mpr ⟨tensorPure, indexPure⟩) (env t))
          sTensor.free.element)
        (.compose (.lane readIdx) (sTensor.residual env envSubst readTen))
    reads := fun env envSubst tape =>
      ⟨freeEnds ctxFree sTensor.free.element,
        freeEnds sTensor.free.element sTensor.free.element,
        freeEnds ctxFree sTensor.free.element,
        freeEnds sTensor.free sTensor.free.element,
        sTensor.reads _ _ _⟩
    dual_eq := fun {tapeContext} env envSubst tape recorded dir envAgrees consistent => by
      let readIdx : TapeRead tapeContext (.index shape) := tape.second.first
      let readTen : TapeRead tapeContext tenTape := tape.second.second
      have hTape := consistent.trans (hPrimalEval (env recorded))
      have hIdx : readIdx.at recorded = index.eval base indexPure (env recorded) := by
        rw [TapeRead.first_at, TapeRead.second_at, hTape]
      have hTen := sTensor.dual_eq env envSubst readTen recorded dir envAgrees (by
        rw [TapeRead.second_at, TapeRead.second_at, hTape])
      have hIdxDual := sIndex.dual_root (env recorded) dir
      simp only [zip, ty_walk, zipAlgebra] at hIdxDual
      have hDualTI :
          (Dual.Core.dualValue (Phrase.tensorIndex tensor index)).eval base
              (Dual.Core.dualValue_pure (Bool.and_eq_true_iff.mpr ⟨tensorPure, indexPure⟩))
              (zipEnv tracked (env recorded) dir) =
            (Dual.Core.dualValue tensor).eval base (Dual.Core.dualValue_pure tensorPure)
              (zipEnv tracked (env recorded) dir)
              ((Dual.Core.dualValue index).eval base (Dual.Core.dualValue_pure indexPure)
                (zipEnv tracked (env recorded) dir)) := by
        simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, phrase_eval]
      refine hDualTI.trans ?_
      rw [hTen, hIdxDual]
      have hPt : tensor.eval base tensorPure (env recorded) (readIdx.at recorded) =
          (Phrase.tensorIndex tensor index).eval base (Bool.and_eq_true_iff.mpr ⟨tensorPure, indexPure⟩) (env recorded) := by
        rw [hIdx, tensorIndex_eval]
      refine (congrArg (fun i =>
        zip elemTracked (tensor.eval base tensorPure (env recorded) i)
          ((sTensor.residual env envSubst readTen).denote recorded dir i)) hIdx.symm).trans ?_
      exact (zip_transport sTensor.free.element elemTracked hPt _).symm }

/-! ### Tensor tabulation (`Lin.map` composed with `Lin.broadcast`) -/

/-- Split `Phrase.tabulate body`, storing per-lane saved tapes in a tensor. -/
noncomputable def ValueSplit.tabulate {context : Ctx} {shape : Shape} {element : Ty}
    {tracked : TrackedCtx context} {elemTracked : Tracked element}
    (ctxFree : SumFree (ctxTy context))
    {body : Val (.index shape :: context) element} {bodyPure : Pure body}
    (sBody : ValueSplit (⟨trivial, tracked⟩ : TrackedCtx (.index shape :: context))
      elemTracked body bodyPure) :
    ValueSplit (ty := .tensor shape element) tracked elemTracked (Phrase.tabulate body) bodyPure :=
  let rowsTy := Ty.tensor shape (.product element sBody.saved)
  let primal : Val context (.product (.tensor shape element) (.tensor shape sBody.saved)) :=
    Linear.Phrase.letIn (Phrase.tabulate sBody.primalAndTape)
      (Phrase.pair
        (Phrase.tabulate (Phrase.projectFirst (Phrase.tensorIndex (Phrase.var (.tail .head)) (Phrase.var .head))))
        (Phrase.tabulate (Phrase.projectSecond (Phrase.tensorIndex (Phrase.var (.tail .head)) (Phrase.var .head)))))
  let rowsTotal : rowsTy.total = true := sBody.tape_total
  let primalPure : Pure primal :=
    letIn_pure_val sBody.primalAndTape_pure
      (pair_pure_val
        (projectFirst_pure_val (Bool.and_eq_true_iff.mpr ⟨Inference.ADEV.Code.var_pure rowsTotal _, rfl⟩))
        (projectSecond_pure_val (Bool.and_eq_true_iff.mpr ⟨Inference.ADEV.Code.var_pure rowsTotal _, rfl⟩)))
  let hPrimalEval : ∀ env,
      primal.eval base primalPure env =
        (fun idx => (sBody.primalAndTape.eval base sBody.primalAndTape_pure (idx, env)).1,
         fun idx => (sBody.primalAndTape.eval base sBody.primalAndTape_pure (idx, env)).2) := fun env => by
    refine letIn_eval_of _ _ primalPure env
      (code := fun idx => sBody.primalAndTape.eval base sBody.primalAndTape_pure (idx, env))
      (by simp only [phrase_eval]) ?_
    simp only [phrase_eval, Var.get]
    rfl
  { free := .tensor shape sBody.free
    firstOrder := .tensor shape sBody.firstOrder
    saved := .tensor shape sBody.saved
    savedType := .tensor shape sBody.savedType
    primalAndTape := primal
    primalAndTape_pure := primalPure
    primal_eq := fun env => by
      rw [hPrimalEval env]
      exact (funext fun idx => sBody.primal_eq (idx, env)).trans (tabulate_eval body bodyPure env).symm
    residual := fun {tapeContext} env envSubst tape =>
      let laneTape : TapeRead (.index shape :: tapeContext) (.product element sBody.saved) :=
        ⟨.pair
            (.tensorIndex ((Phrase.projectFirst tape.value).weaken (.index shape)) (.var .head))
            (.tensorIndex ((Phrase.projectSecond tape.value).weaken (.index shape)) (.var .head)),
          pair_pure_val
            (Bool.and_eq_true_iff.mpr ⟨rename_pure_val (projectFirst_pure_val tape.pure) _, rfl⟩)
            (Bool.and_eq_true_iff.mpr ⟨rename_pure_val (projectSecond_pure_val tape.pure) _, rfl⟩)⟩
      .compose
        (.transport (ty := .tensor shape element)
          (sourcePoint := fun t idx => body.eval base bodyPure (idx, env t))
          (targetPoint := fun t => (Phrase.tabulate body).eval base bodyPure (env t))
          (.tensor shape sBody.free))
        (.compose
          (.map (sourcePoint := fun t (_ : Shape.Index shape) => Env.toTy (env t))
            (targetPoint := fun t idx => body.eval base bodyPure (idx, env t))
            (.compose
              (sBody.residual (fun (st : Env base (.index shape :: tapeContext)) => (st.1, env st.2))
                (envSubst.lift (.index shape)) laneTape)
              (.injectSecond (point := fun (st : Env base (.index shape :: tapeContext)) => (st.1, Env.toTy (env st.2))))))
          (.broadcast (point := fun t (_ : Shape.Index shape) => Env.toTy (env t)) ctxFree))
    reads := fun env envSubst tape =>
      ⟨freeEnds ctxFree (.tensor shape sBody.free),
        freeEnds (.tensor shape sBody.free) (.tensor shape sBody.free),
        freeEnds ctxFree (.tensor shape sBody.free),
        ⟨freeEnds (.tensor shape ctxFree) (.tensor shape sBody.free),
          ⟨freeEnds ctxFree sBody.free, sBody.reads _ _ _,
            freeEnds ctxFree (.product (.index shape) ctxFree)⟩⟩,
        freeEnds ctxFree (.tensor shape ctxFree)⟩
    dual_eq := fun {tapeContext} env envSubst tape recorded dir envAgrees consistent => by
      let laneTape : TapeRead (.index shape :: tapeContext) (.product element sBody.saved) :=
        ⟨.pair
            (.tensorIndex ((Phrase.projectFirst tape.value).weaken (.index shape)) (.var .head))
            (.tensorIndex ((Phrase.projectSecond tape.value).weaken (.index shape)) (.var .head)),
          pair_pure_val
            (Bool.and_eq_true_iff.mpr ⟨rename_pure_val (projectFirst_pure_val tape.pure) _, rfl⟩)
            (Bool.and_eq_true_iff.mpr ⟨rename_pure_val (projectSecond_pure_val tape.pure) _, rfl⟩)⟩
      have hTape := consistent.trans (hPrimalEval (env recorded))
      have hDualTab :
          (Dual.Core.dualValue (Phrase.tabulate body)).eval base (Dual.Core.dualValue_pure bodyPure)
              (zipEnv tracked (env recorded) dir) =
            fun idx =>
              (Dual.Core.dualValue body).eval base (Dual.Core.dualValue_pure bodyPure)
                (idx, zipEnv tracked (env recorded) dir) := by
        simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, phrase_eval]
        rfl
      refine hDualTab.trans ?_
      have hLanes :
          (fun idx =>
            (Dual.Core.dualValue body).eval base (Dual.Core.dualValue_pure bodyPure)
              (idx, zipEnv tracked (env recorded) dir)) =
          zip (ty := .tensor shape element) elemTracked
            (fun idx => body.eval base bodyPure (idx, env recorded))
            (fun idx =>
              (sBody.residual
                (fun (st : Env base (.index shape :: tapeContext)) => (st.1, env st.2))
                (envSubst.lift (.index shape)) laneTape).denote
                (idx, recorded) ((), Fiber.transport ctxFree (Env.toTy (env recorded)) dir)) := by
        funext (idx : Shape.Index shape)
        have hLaneAt : laneTape.at (idx, recorded) =
            sBody.primalAndTape.eval base sBody.primalAndTape_pure (idx, env recorded) := by
          refine (pair_eval _ _ laneTape.pure (idx, recorded)).trans ?_
          have h1 : (Phrase.tensorIndex ((Phrase.projectFirst tape.value).weaken (.index shape))
              (.var .head)).eval base
              (Bool.and_eq_true_iff.mpr ⟨rename_pure_val (projectFirst_pure_val tape.pure) _, rfl⟩)
              (idx, recorded) = (tape.at recorded).1 idx := by
            rw [tensorIndex_eval, var_eval,
              Val.eval_weakened _ (.index shape) _ (projectFirst_pure_val tape.pure) idx recorded,
              projectFirst_eval]
            rfl
          have h2 : (Phrase.tensorIndex ((Phrase.projectSecond tape.value).weaken (.index shape))
              (.var .head)).eval base
              (Bool.and_eq_true_iff.mpr ⟨rename_pure_val (projectSecond_pure_val tape.pure) _, rfl⟩)
              (idx, recorded) = (tape.at recorded).2 idx := by
            rw [tensorIndex_eval, var_eval,
              Val.eval_weakened _ (.index shape) _ (projectSecond_pure_val tape.pure) idx recorded,
              projectSecond_eval]
            rfl
          rw [h1, h2, hTape]
          rfl
        have hB := sBody.dual_eq
          (fun (st : Env base (.index shape :: tapeContext)) => (st.1, env st.2))
          (envSubst.lift (.index shape))
          laneTape (idx, recorded) ((), dir)
          (TapeSubst.lift_agrees (.index shape) envSubst envAgrees idx)
          hLaneAt
        rw [Fiber.transport_self ctxFree dir]
        exact hB
      refine hLanes.trans ?_
      exact (zip_transport (.tensor shape sBody.free) elemTracked
        (tabulate_eval body bodyPure (env recorded)).symm _).symm }

/-! ### Bulk batched gather (`tabulate fun u => table[idx(u)]` -> `Lin.gather` / `Lin.scatterAddUpdates`) -/

/-- Split a batched gather `tabulate fun u => table[idxExpr(u)]` using
`Lin.gather`, whose transpose `Lin.scatterAddUpdates` emits a single bulk
`Phrase.scatterAdd` over the whole update shape. -/
noncomputable def ValueSplit.tabulateGather {context : Ctx} {targetShape updateShape : Shape}
    {domain : Domain} (row : domain.numericRow = true)
    {tracked : TrackedCtx context}
    (ctxFree : SumFree (ctxTy context))
    {table : Val context (.tensor targetShape (.real domain))} {tablePure : Pure table}
    {idxExpr : Val (.index updateShape :: context) (.index targetShape)} {idxPure : Pure idxExpr}
    (sTable : ValueSplit tracked trivial table tablePure)
    (hIdxDual : ∀ (env : Env base context) (dir : EnvFiber context env)
      (u : Shape.Index updateShape),
      (Dual.Core.dualValue idxExpr).eval base (Dual.Core.dualValue_pure idxPure)
          (u, zipEnv tracked env dir) =
        idxExpr.eval base idxPure (u, env)) :
    ValueSplit tracked (trivial : Tracked (.tensor updateShape (.real domain)))
      (Phrase.tabulate (Phrase.tensorIndex (table.weaken (.index updateShape)) idxExpr))
      (Bool.and_eq_true_iff.mpr ⟨rename_pure_val tablePure _, idxPure⟩) :=
  let tabTape := Ty.product (.tensor targetShape (.real domain)) sTable.saved
  let idxTenTy := Ty.tensor updateShape (.index targetShape)
  let savedTy := Ty.product idxTenTy tabTape
  let primal : Val context (.product (.tensor updateShape (.real domain)) savedTy) :=
    Linear.Phrase.letIn sTable.primalAndTape
      (Linear.Phrase.letIn ((Phrase.tabulate idxExpr).weaken tabTape)
        (Phrase.pair
          (Phrase.tabulate
            (Phrase.tensorIndex
              (Phrase.projectFirst (Phrase.var (.tail (.tail .head))))
              (Phrase.tensorIndex (Phrase.var (.tail .head)) (Phrase.var .head))))
          (Phrase.pair (Phrase.var .head) (Phrase.var (.tail .head)))))
  let primalPure : Pure primal :=
    letIn_pure_val sTable.primalAndTape_pure
      (letIn_pure_val (rename_pure_val idxPure _)
        (pair_pure_val
          (Bool.and_eq_true_iff.mpr
            ⟨projectFirst_pure_val (Inference.ADEV.Code.var_pure sTable.tape_total _),
              Bool.and_eq_true_iff.mpr ⟨rfl, rfl⟩⟩)
          (pair_pure_val rfl (Inference.ADEV.Code.var_pure sTable.tape_total _))))
  let hPrimalEval : ∀ env,
      primal.eval base primalPure env =
        (fun u =>
          (sTable.primalAndTape.eval base sTable.primalAndTape_pure env).1
            (idxExpr.eval base idxPure (u, env)),
         (fun u => idxExpr.eval base idxPure (u, env),
          sTable.primalAndTape.eval base sTable.primalAndTape_pure env)) := fun env => by
    refine letIn_eval_of _ _ primalPure env
      (code := sTable.primalAndTape.eval base sTable.primalAndTape_pure env) rfl ?_
    refine letIn_eval_of (bound := idxTenTy) _ _ _ _
      (code := (fun u => idxExpr.eval base idxPure (u, env) : idxTenTy.denote base))
      ((Val.eval_weakened (Phrase.tabulate idxExpr) tabTape _ idxPure _ env).trans
        (tabulate_eval idxExpr idxPure env)) ?_
    simp only [phrase_eval, Var.get]
    rfl
  have hBodyEval : ∀ env,
      (Phrase.tabulate (Phrase.tensorIndex (table.weaken (.index updateShape)) idxExpr)).eval
          base (Bool.and_eq_true_iff.mpr ⟨rename_pure_val tablePure _, idxPure⟩) env =
        fun u => table.eval base tablePure env (idxExpr.eval base idxPure (u, env)) := fun env => by
    refine (tabulate_eval _ _ env).trans (funext fun u => ?_)
    rw [tensorIndex_eval, Val.eval_weakened table (.index updateShape) _ tablePure u env]
  { free := .tensor updateShape (.real domain)
    firstOrder := .tensor updateShape (.real domain)
    saved := savedTy
    savedType := .product (.tensor updateShape (.index targetShape)) sTable.tapeType
    primalAndTape := primal
    primalAndTape_pure := primalPure
    primal_eq := fun env => by
      rw [hPrimalEval env, hBodyEval env]
      exact funext fun u => congrFun (sTable.primal_eq env) (idxExpr.eval base idxPure (u, env))
    residual := fun {tapeContext} env envSubst tape =>
      let readIdx : TapeRead tapeContext idxTenTy := tape.second.first
      let readTab : TapeRead tapeContext tabTape := tape.second.second
      .compose
        (.transport (ty := .tensor updateShape (.real domain))
          (sourcePoint := fun t u => table.eval base tablePure (env t) (readIdx.at t u))
          (targetPoint := fun t =>
            (Phrase.tabulate (Phrase.tensorIndex (table.weaken (.index updateShape)) idxExpr)).eval
              base (Bool.and_eq_true_iff.mpr ⟨rename_pure_val tablePure _, idxPure⟩) (env t))
          (.tensor updateShape (.real domain)))
        (.compose (.gather row readIdx) (sTable.residual env envSubst readTab))
    reads := fun env envSubst tape =>
      ⟨freeEnds ctxFree (.tensor updateShape (.real domain)),
        freeEnds (.tensor updateShape (.real domain)) (.tensor updateShape (.real domain)),
        freeEnds ctxFree (.tensor updateShape (.real domain)),
        freeEnds (.tensor targetShape (.real domain)) (.tensor updateShape (.real domain)),
        sTable.reads _ _ _⟩
    dual_eq := fun {tapeContext} env envSubst tape recorded dir envAgrees consistent => by
      let readIdx : TapeRead tapeContext idxTenTy := tape.second.first
      let readTab : TapeRead tapeContext tabTape := tape.second.second
      have hTape := consistent.trans (hPrimalEval (env recorded))
      have hIdx : readIdx.at recorded = fun u => idxExpr.eval base idxPure (u, env recorded) := by
        rw [TapeRead.first_at, TapeRead.second_at, hTape]; rfl
      have hTab := sTable.dual_eq env envSubst readTab recorded dir envAgrees (by
        rw [TapeRead.second_at, TapeRead.second_at, hTape])
      have hDualGather :
          (Dual.Core.dualValue
            (Phrase.tabulate (Phrase.tensorIndex (table.weaken (.index updateShape)) idxExpr))).eval
            base (Dual.Core.dualValue_pure (Bool.and_eq_true_iff.mpr ⟨rename_pure_val tablePure _, idxPure⟩))
            (zipEnv tracked (env recorded) dir) =
          fun u =>
            (Dual.Core.dualValue table).eval base (Dual.Core.dualValue_pure tablePure)
              (zipEnv tracked (env recorded) dir)
              (idxExpr.eval base idxPure (u, env recorded)) := by
        dsimp only [Dual.Core.dualValue, Dual.Core.dualPhrase]
        refine (tabulate_eval _ _ _).trans (funext fun u => ?_)
        simp only [phrase_eval, Val.tensorIndex]
        have hI : (Dual.Core.dualValue idxExpr).eval base (Dual.Core.dualValue_pure idxPure)
            (u, zipEnv tracked (env recorded) dir) = idxExpr.eval base idxPure (u, env recorded) :=
          hIdxDual (env recorded) dir u
        rw [show (Dual.Core.dualPhrase idxExpr).eval base _ (u, zipEnv tracked (env recorded) dir) =
          idxExpr.eval base idxPure (u, env recorded) from hI]
        have hW :
            (Dual.Core.dualPhrase (table.weaken (.index updateShape))).eval base
              (Dual.Core.dualValue_pure (rename_pure_val tablePure _))
              (u, zipEnv tracked (env recorded) dir) =
            (Dual.Core.dualValue table).eval base (Dual.Core.dualValue_pure tablePure)
              (zipEnv tracked (env recorded) dir) := by
          have hRen :
              Dual.Core.dualPhrase (table.rename (Renaming.weaken (context := context) (.index updateShape))) =
                Phrase.rename (Dual.Core.dualValue table)
                  (Dual.Core.dualRenaming (Renaming.weaken (context := context) (.index updateShape))) :=
            Dual.Core.dualPhrase_rename table (Renaming.weaken (context := context) (.index updateShape))
          have hDualTail : ∀ (ctx : Ctx) {target : Ctx} (bound : Ty) (r : Renaming ctx target)
              {ty : Ty} (v : Var (Dual.Core.dualCtx ctx) ty),
              Dual.Core.dualRenaming
                  (fun {t} (w : Var ctx t) => @Var.tail target t bound (r w)) v =
                @Var.tail (Dual.Core.dualCtx target) ty (Dual.Core.dualTy bound)
                  (Dual.Core.dualRenaming r v) := by
            intro ctx
            induction ctx with
            | nil => intro _ _ _ _ v; nomatch v
            | cons _ _ ih =>
                intro _ bound r _ v
                cases v with
                | head => rfl
                | tail v => exact ih bound (fun w => r (.tail w)) v
          have hDualId : ∀ (ctx : Ctx) {ty : Ty} (v : Var (Dual.Core.dualCtx ctx) ty),
              Dual.Core.dualRenaming (fun {t} (w : Var ctx t) => w) v = v := by
            intro ctx
            induction ctx with
            | nil => intro _ v; nomatch v
            | cons head _ ih =>
                intro _ v
                cases v with
                | head => rfl
                | tail v =>
                    exact (hDualTail _ head (fun w => w) v).trans (congrArg Var.tail (ih v))
          have hDualWeaken :
              (Dual.Core.dualRenaming (Renaming.weaken (context := context) (.index updateShape)) :
                Renaming (Dual.Core.dualCtx context) (Dual.Core.dualCtx (.index updateShape :: context))) =
              (Renaming.weaken (context := Dual.Core.dualCtx context) (.index updateShape) :
                Renaming (Dual.Core.dualCtx context) (Dual.Core.dualCtx (.index updateShape :: context))) := by
            funext ty v
            exact (hDualTail context (.index updateShape) (fun w => w) v).trans
              (congrArg Var.tail (hDualId context v))
          have hWeaken :
              (Phrase.rename (Dual.Core.dualValue table)
                (Dual.Core.dualRenaming (Renaming.weaken (context := context) (.index updateShape)))).eval base
                (rename_pure_val (Dual.Core.dualValue_pure tablePure) _)
                (u, zipEnv tracked (env recorded) dir) =
              (Dual.Core.dualValue table).eval base (Dual.Core.dualValue_pure tablePure)
                (zipEnv tracked (env recorded) dir) := by
            refine (Val.eval_renamed _ _ _ (Dual.Core.dualValue_pure tablePure) _).trans ?_
            rw [hDualWeaken, Renaming.eval_weaken]
          have hEvalEq : ∀ {p q : Val (.index updateShape :: Dual.Core.dualCtx context)
              (Dual.Core.dualTy (.tensor targetShape (.real domain)))}
              (hp : Pure p) (hq : Pure q) (_ : p = q)
              (e : Env base (.index updateShape :: Dual.Core.dualCtx context)),
              p.eval base hp e = q.eval base hq e := by
            intro _ _ _ _ h _; subst h; rfl
          exact (hEvalEq _ _ hRen _).trans hWeaken
        rw [hW]
      refine hDualGather.trans ?_
      rw [hTab]
      have hPt : (fun u => table.eval base tablePure (env recorded) (readIdx.at recorded u)) =
          (Phrase.tabulate (Phrase.tensorIndex (table.weaken (.index updateShape)) idxExpr)).eval
            base (Bool.and_eq_true_iff.mpr ⟨rename_pure_val tablePure _, idxPure⟩) (env recorded) := by
        rw [hIdx, hBodyEval]
        rfl
      cases domain with
      | all | nonneg =>
          refine Eq.trans ?_ (zip_transport (.tensor updateShape (.real _)) trivial hPt _).symm
          funext u
          dsimp only [Lin.denote, Fiber.transport, Fiber.ofReal, Fiber.toReal, Lane.ofReal,
            Lane.toReal, RealLeaf.numericRow, Carrier.Stock.Real.realLift, zip, ty_walk,
            zipAlgebra, zipLane]
          rw [hIdx]
          rfl
      | positive | nonzero | aboveMinusOne | unitInterval => exact nomatch row }

/-! ### Sum reduction (`Lin.sum` whose transpose is `Lin.broadcast`) -/

private theorem laneSum_all_val {shape : Shape}
    {point : (Ty.tensor shape (.real .all)).denote base} (total : (Ty.real .all).denote base)
    (input : Fiber (.tensor shape (.real .all)) point) :
    (laneSum (.real .all) total input).val =
      Shape.fold Dedekind.add Dedekind.zero fun i => (input i).val := by
  have aux : ∀ (xs : List (Shape.Index shape)),
      (xs.foldr (fun lane sum => Fiber.add (Fiber.transport (.real .all) total (input lane)) sum)
        (Fiber.zero (.real .all) total)).val =
      xs.foldr (fun lane sum => Dedekind.add (input lane).val sum) Dedekind.zero := by
    intro xs
    induction xs with
    | nil => rfl
    | cons i rest ih =>
        show Dedekind.add (input i).val _ = Dedekind.add (input i).val _
        exact congrArg (Dedekind.add (input i).val) ih
  exact aux (Shape.enumerate shape)

private theorem laneSum_nonneg_val {shape : Shape}
    {point : (Ty.tensor shape (.real .nonneg)).denote base} (total : (Ty.real .nonneg).denote base)
    (input : Fiber (.tensor shape (.real .nonneg)) point) :
    (laneSum (.real .nonneg) total input).val =
      Shape.fold Dedekind.add Dedekind.zero fun i => (input i).val := by
  have aux : ∀ (xs : List (Shape.Index shape)),
      (xs.foldr (fun lane sum => Fiber.add (Fiber.transport (.real .nonneg) total (input lane)) sum)
        (Fiber.zero (.real .nonneg) total)).val =
      xs.foldr (fun lane sum => Dedekind.add (input lane).val sum) Dedekind.zero := by
    intro xs
    induction xs with
    | nil => rfl
    | cons i rest ih =>
        show Dedekind.add (input i).val _ = Dedekind.add (input i).val _
        exact congrArg (Dedekind.add (input i).val) ih
  exact aux (Shape.enumerate shape)

/-- Split `Phrase.reduce .sum (.real domain row) tensor` using `Lin.sum`. -/
noncomputable def ValueSplit.reduceSum {context : Ctx} {shape : Shape}
    {domain : Domain} (row : domain.numericRow = true)
    {tracked : TrackedCtx context}
    (ctxFree : SumFree (ctxTy context))
    {tensor : Val context (.tensor shape (.real domain))} {tensorPure : Pure tensor}
    (sTensor : ValueSplit tracked trivial tensor tensorPure) :
    ValueSplit tracked (trivial : Tracked (.real domain))
      (Phrase.reduce .sum (.real domain row) tensor) tensorPure :=
  let tenTape := Ty.product (.tensor shape (.real domain)) sTensor.saved
  let primal : Val context (.product (.real domain) tenTape) :=
    Linear.Phrase.letIn sTensor.primalAndTape
      (Phrase.pair (Phrase.reduce .sum (.real domain row) (Phrase.projectFirst (Phrase.var .head)))
        (Phrase.var .head))
  let primalPure : Pure primal :=
    letIn_pure_val sTensor.primalAndTape_pure
      (pair_pure_val
        (projectFirst_pure_val (Inference.ADEV.Code.var_pure sTensor.tape_total _))
        (Inference.ADEV.Code.var_pure sTensor.tape_total _))
  let hPrimalEval : ∀ env,
      primal.eval base primalPure env =
        (base.reduce .sum (.real domain row)
            (sTensor.primalAndTape.eval base sTensor.primalAndTape_pure env).1,
         sTensor.primalAndTape.eval base sTensor.primalAndTape_pure env) := fun env => by
    refine letIn_eval_of _ _ primalPure env
      (code := sTensor.primalAndTape.eval base sTensor.primalAndTape_pure env) rfl ?_
    simp only [phrase_eval, Var.get]
  { free := .real domain
    firstOrder := .real domain
    saved := tenTape
    savedType := sTensor.tapeType
    primalAndTape := primal
    primalAndTape_pure := primalPure
    primal_eq := fun env => by
      rw [hPrimalEval env, sTensor.primal_eq env]
      simp only [phrase_eval]
    residual := fun {tapeContext} env envSubst tape =>
      let readTen : TapeRead tapeContext tenTape := tape.second
      .compose
        (.sum (point := fun t => tensor.eval base tensorPure (env t))
          (total := fun t =>
            (Phrase.reduce .sum (.real domain row) tensor).eval base tensorPure (env t))
          (.real domain))
        (sTensor.residual env envSubst readTen)
    reads := fun env envSubst tape =>
      ⟨freeEnds ctxFree (.real domain),
        freeEnds (.tensor shape (.real domain)) (.real domain),
        sTensor.reads _ _ _⟩
    dual_eq := fun {tapeContext} env envSubst tape recorded dir envAgrees consistent => by
      let readTen : TapeRead tapeContext tenTape := tape.second
      have hTape := consistent.trans (hPrimalEval (env recorded))
      have hTen := sTensor.dual_eq env envSubst readTen recorded dir envAgrees (by
        rw [TapeRead.second_at, hTape])
      cases domain with
      | all =>
          simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.Numeric.dualReduce,
            Dual.Core.unary, Dual.Core.Body.reduce,
            Phrase.weaken, phrase_walk, Renaming.weaken, phrase_eval, Var.get, Base.reduce,
            zip, ty_walk, zipAlgebra, zipLane, hTen]
          refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
          dsimp only [Lin.denote]
          exact (TensorAdjoint.reduceAt_all_eq_fold _).trans (laneSum_all_val _ _).symm
      | nonneg =>
          simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.Numeric.dualReduce,
            Dual.Core.unary, Dual.Core.Body.reduce,
            Phrase.weaken, phrase_walk, Renaming.weaken, phrase_eval, Var.get, Base.reduce,
            zip, ty_walk, zipAlgebra, zipLane, hTen]
          refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
          dsimp only [Lin.denote]
          exact (TensorAdjoint.reduceAt_all_eq_fold _).trans (laneSum_nonneg_val _ _).symm
      | positive | nonzero | aboveMinusOne | unitInterval => exact nomatch row }

/-! ### Bulk tensor contraction (`dotGeneral`) -/

/-- Split `Phrase.dotGeneral spec (.real domain row) valid lhs rhs`, reading
primal `lhs` and `rhs` directly from the primal tape (never recomputed) and
emitting `Lin.dotGeneralLeft` and `Lin.dotGeneralRight`. -/
@[trust_claim] noncomputable def ValueSplit.dotGeneral {context : Ctx}
    {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) {domain : Domain} (row : domain.numericRow = true)
    (valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape))
    {tracked : TrackedCtx context}
    (ctxFree : SumFree (ctxTy context))
    {lhs : Val context (.tensor lhsShape (.real domain))} {lhsPure : Pure lhs}
    {rhs : Val context (.tensor rhsShape (.real domain))} {rhsPure : Pure rhs}
    (sLhs : ValueSplit tracked trivial lhs lhsPure)
    (sRhs : ValueSplit tracked trivial rhs rhsPure) :
    ValueSplit tracked (trivial : Tracked (.tensor outShape (.real domain)))
      (Phrase.dotGeneral spec (.real domain row) valid lhs rhs)
      (Bool.and_eq_true_iff.mpr ⟨lhsPure, rhsPure⟩) :=
  let lTape := Ty.product (.tensor lhsShape (.real domain)) sLhs.saved
  let rTape := Ty.product (.tensor rhsShape (.real domain)) sRhs.saved
  let savedTy := Ty.product lTape rTape
  let primal : Val context (.product (.tensor outShape (.real domain)) savedTy) :=
    Linear.Phrase.letIn sLhs.primalAndTape
      (Linear.Phrase.letIn (sRhs.primalAndTape.weaken lTape)
        (Phrase.pair
          (Phrase.dotGeneral spec (.real domain row) valid
            (Phrase.projectFirst (Phrase.var (.tail .head)))
            (Phrase.projectFirst (Phrase.var .head)))
          (Phrase.pair (Phrase.var (.tail .head)) (Phrase.var .head))))
  let primalPure : Pure primal :=
    letIn_pure_val sLhs.primalAndTape_pure
      (letIn_pure_val (rename_pure_val sRhs.primalAndTape_pure _)
        (pair_pure_val
          (Bool.and_eq_true_iff.mpr
            ⟨projectFirst_pure_val (Inference.ADEV.Code.var_pure sLhs.tape_total _),
              projectFirst_pure_val (Inference.ADEV.Code.var_pure sRhs.tape_total _)⟩)
          (pair_pure_val
            (Inference.ADEV.Code.var_pure sLhs.tape_total _)
            (Inference.ADEV.Code.var_pure sRhs.tape_total _))))
  let hPrimalEval : ∀ env,
      primal.eval base primalPure env =
        (base.dotGeneral spec (.real domain row) valid.down
            (sLhs.primalAndTape.eval base sLhs.primalAndTape_pure env).1
            (sRhs.primalAndTape.eval base sRhs.primalAndTape_pure env).1,
         (sLhs.primalAndTape.eval base sLhs.primalAndTape_pure env,
          sRhs.primalAndTape.eval base sRhs.primalAndTape_pure env)) := fun env => by
    refine letIn_eval_of _ _ primalPure env
      (code := sLhs.primalAndTape.eval base sLhs.primalAndTape_pure env) rfl ?_
    refine letIn_eval_of _ _ _ _
      (code := sRhs.primalAndTape.eval base sRhs.primalAndTape_pure env)
      (Val.eval_weakened sRhs.primalAndTape lTape _ sRhs.primalAndTape_pure _ env) ?_
    simp only [phrase_eval, Var.get]
  { free := .tensor outShape (.real domain)
    firstOrder := .tensor outShape (.real domain)
    saved := savedTy
    savedType := .product sLhs.tapeType sRhs.tapeType
    primalAndTape := primal
    primalAndTape_pure := primalPure
    primal_eq := fun env => by
      rw [hPrimalEval env, sLhs.primal_eq env, sRhs.primal_eq env]
      exact (dotGeneral_eval spec (.real domain row) valid lhs rhs
        (Bool.and_eq_true_iff.mpr ⟨lhsPure, rhsPure⟩) env).symm
    residual := fun {tapeContext} env envSubst tape =>
      let fullTy := Ty.product (.tensor outShape (.real domain)) savedTy
      let fullTotal : fullTy.total = true := Phrase.admitted_total _ tape.pure
      let t := TapeRead.head (context := tapeContext) fullTotal
      let env' := fun (st : Env base (fullTy :: tapeContext)) => env st.2
      let subst' := envSubst.weaken fullTy
      let readL : TapeRead (fullTy :: tapeContext) lTape := t.second.first
      let readR : TapeRead (fullTy :: tapeContext) rTape := t.second.second
      .withLocal
        (sourcePoint := fun (st : Env base (fullTy :: tapeContext)) => Env.toTy (env st.2))
        (targetPoint := fun (st : Env base (fullTy :: tapeContext)) =>
          (Phrase.dotGeneral spec (.real domain row) valid lhs rhs).eval base
            (Bool.and_eq_true_iff.mpr ⟨lhsPure, rhsPure⟩) (env st.2))
        tape
        (.add
          (.compose
            (.dotGeneralLeft spec valid.down row readR.first)
            (sLhs.residual env' subst' readL))
          (.compose
            (.dotGeneralRight spec valid.down row readL.first)
            (sRhs.residual env' subst' readR)))
    reads := fun env envSubst tape =>
      ⟨freeEnds ctxFree (.tensor outShape (.real domain)),
        freeEnds ctxFree (.tensor outShape (.real domain)),
        ⟨freeEnds ctxFree (.tensor outShape (.real domain)),
          freeEnds (.tensor lhsShape (.real domain)) (.tensor outShape (.real domain)),
          sLhs.reads _ _ _⟩,
        ⟨freeEnds ctxFree (.tensor outShape (.real domain)),
          freeEnds (.tensor rhsShape (.real domain)) (.tensor outShape (.real domain)),
          sRhs.reads _ _ _⟩⟩
    dual_eq := fun {tapeContext} env envSubst tape recorded dir envAgrees consistent => by
      let fullTy := Ty.product (.tensor outShape (.real domain)) savedTy
      let fullTotal : fullTy.total = true := Phrase.admitted_total _ tape.pure
      let t := TapeRead.head (context := tapeContext) fullTotal
      let env' := fun (st : Env base (fullTy :: tapeContext)) => env st.2
      let subst' := envSubst.weaken fullTy
      let st : Env base (fullTy :: tapeContext) := (tape.at recorded, recorded)
      let readL : TapeRead (fullTy :: tapeContext) lTape := t.second.first
      let readR : TapeRead (fullTy :: tapeContext) rTape := t.second.second
      have hTape := consistent.trans (hPrimalEval (env recorded))
      have hAgrees' : Substitution.Agrees base subst'.subst (env recorded) st :=
        TapeSubst.weaken_agrees fullTy envSubst envAgrees (tape.at recorded)
      have hL := sLhs.dual_eq env' subst' readL st dir hAgrees' (by
        rw [TapeRead.first_at, TapeRead.second_at, TapeRead.head_at, hTape])
      have hR := sRhs.dual_eq env' subst' readR st dir hAgrees' (by
        rw [TapeRead.second_at, TapeRead.second_at, TapeRead.head_at, hTape])
      have hLVal : readL.first.at st = lhs.eval base lhsPure (env recorded) := by
        rw [TapeRead.first_at, TapeRead.first_at, TapeRead.second_at, TapeRead.head_at, hTape, sLhs.primal_eq]
      have hRVal : readR.first.at st = rhs.eval base rhsPure (env recorded) := by
        rw [TapeRead.first_at, TapeRead.second_at, TapeRead.second_at, TapeRead.head_at, hTape, sRhs.primal_eq]
      cases domain with
      | all | nonneg =>
          funext outIdx
          simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.Numeric.dualDotGeneral,
            Dual.Core.dualCast, Dual.Core.binary, Dual.Core.Body.dotGeneral,
            Dual.Core.Body.realPrimals, Phrase.weaken, phrase_walk, Renaming.weaken,
            Ty.share, phrase_eval, Var.get, BinaryOp.eval,
            zip, ty_walk, zipAlgebra, zipLane] at hL hR ⊢
          rw [hL, hR]
          refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
          dsimp only [Lin.denote, Fiber.add, Fiber.ofReal, Fiber.toReal, Lane.ofReal, Lane.toReal,
            RealLeaf.numericRow, Carrier.Stock.Real.realLift]
          simp only [Base.dotGeneral, Base.dotGeneralAt, TensorAdjoint.reduceAt_all_eq_fold,
            Dual.Core.widenValue_eval_val base, phrase_eval, Var.get]
          rw [show (TapeRead.head (context := tapeContext) fullTotal).second.second.first.at st =
              rhs.eval base rhsPure (env recorded) from hRVal,
            show (TapeRead.head (context := tapeContext) fullTotal).second.first.first.at st =
              lhs.eval base lhsPure (env recorded) from hLVal]
          rfl
      | positive | nonzero | aboveMinusOne | unitInterval => exact nomatch row }

/-! ### Bulk sparse update (`scatterAdd`) -/

/-- Split `Phrase.scatterAdd (.real domain row) baseTen indices updates`, linear
in both `baseTen` (identity transpose) and `updates` (whose transpose is
`Lin.gather` at the taped `indices`). -/
@[trust_claim] noncomputable def ValueSplit.scatterAdd {context : Ctx}
    {targetShape updateShape : Shape}
    {domain : Domain} (row : domain.numericRow = true)
    {tracked : TrackedCtx context}
    (ctxFree : SumFree (ctxTy context))
    {baseTen : Val context (.tensor targetShape (.real domain))} {basePure : Pure baseTen}
    {indices : Val context (.tensor updateShape (.index targetShape))} {indicesPure : Pure indices}
    {updates : Val context (.tensor updateShape (.real domain))} {updatesPure : Pure updates}
    (sBase : ValueSplit tracked trivial baseTen basePure)
    (sIndices : ValueSplit tracked trivial indices indicesPure)
    (sUpdates : ValueSplit tracked trivial updates updatesPure) :
    ValueSplit tracked (trivial : Tracked (.tensor targetShape (.real domain)))
      (Phrase.scatterAdd (.real domain row) baseTen indices updates)
      (Bool.and_eq_true_iff.mpr ⟨basePure, Bool.and_eq_true_iff.mpr ⟨indicesPure, updatesPure⟩⟩) :=
  let bTape := Ty.product (.tensor targetShape (.real domain)) sBase.saved
  let uTape := Ty.product (.tensor updateShape (.real domain)) sUpdates.saved
  let idxTenTy := Ty.tensor updateShape (.index targetShape)
  let savedTy := Ty.product idxTenTy (.product bTape uTape)
  let primal : Val context (.product (.tensor targetShape (.real domain)) savedTy) :=
    Linear.Phrase.letIn indices
      (Linear.Phrase.letIn (sBase.primalAndTape.weaken idxTenTy)
        (Linear.Phrase.letIn ((sUpdates.primalAndTape.weaken idxTenTy).weaken bTape)
          (Phrase.pair
            (Phrase.scatterAdd (.real domain row)
              (Phrase.projectFirst (Phrase.var (.tail .head)))
              (Phrase.var (.tail (.tail .head)))
              (Phrase.projectFirst (Phrase.var .head)))
            (Phrase.pair (Phrase.var (.tail (.tail .head)))
              (Phrase.pair (Phrase.var (.tail .head)) (Phrase.var .head))))))
  let primalPure : Pure primal :=
    letIn_pure_val indicesPure
      (letIn_pure_val (rename_pure_val sBase.primalAndTape_pure _)
        (letIn_pure_val (rename_pure_val (rename_pure_val sUpdates.primalAndTape_pure _) _)
          (pair_pure_val
            (Bool.and_eq_true_iff.mpr
              ⟨projectFirst_pure_val (Inference.ADEV.Code.var_pure sBase.tape_total _),
                Bool.and_eq_true_iff.mpr
                  ⟨rfl, projectFirst_pure_val (Inference.ADEV.Code.var_pure sUpdates.tape_total _)⟩⟩)
            (pair_pure_val rfl
              (pair_pure_val
                (Inference.ADEV.Code.var_pure sBase.tape_total _)
                (Inference.ADEV.Code.var_pure sUpdates.tape_total _))))))
  let hPrimalEval : ∀ env,
      primal.eval base primalPure env =
        (base.scatterAdd (.real domain row)
            (sBase.primalAndTape.eval base sBase.primalAndTape_pure env).1
            (indices.eval base indicesPure env)
            (sUpdates.primalAndTape.eval base sUpdates.primalAndTape_pure env).1,
         (indices.eval base indicesPure env,
          (sBase.primalAndTape.eval base sBase.primalAndTape_pure env,
           sUpdates.primalAndTape.eval base sUpdates.primalAndTape_pure env))) := fun env => by
    refine letIn_eval_of _ _ primalPure env (code := indices.eval base indicesPure env) rfl ?_
    refine letIn_eval_of _ _ _ _
      (code := sBase.primalAndTape.eval base sBase.primalAndTape_pure env)
      (Val.eval_weakened sBase.primalAndTape idxTenTy _ sBase.primalAndTape_pure _ env) ?_
    refine letIn_eval_of _ _ _ _
      (code := sUpdates.primalAndTape.eval base sUpdates.primalAndTape_pure env)
      ((Val.eval_weakened (sUpdates.primalAndTape.weaken idxTenTy) bTape _
          (rename_pure_val sUpdates.primalAndTape_pure _) _ _).trans
        (Val.eval_weakened sUpdates.primalAndTape idxTenTy _ sUpdates.primalAndTape_pure _ env)) ?_
    simp only [phrase_eval, Var.get]
  { free := .tensor targetShape (.real domain)
    firstOrder := .tensor targetShape (.real domain)
    saved := savedTy
    savedType := .product (.tensor updateShape (.index targetShape))
      (.product sBase.tapeType sUpdates.tapeType)
    primalAndTape := primal
    primalAndTape_pure := primalPure
    primal_eq := fun env => by
      rw [hPrimalEval env, sBase.primal_eq env, sUpdates.primal_eq env]
      exact (scatterAdd_eval (.real domain row) baseTen indices updates
        (Bool.and_eq_true_iff.mpr ⟨basePure, Bool.and_eq_true_iff.mpr ⟨indicesPure, updatesPure⟩⟩) env).symm
    residual := fun {tapeContext} env envSubst tape =>
      let fullTy := Ty.product (.tensor targetShape (.real domain)) savedTy
      let fullTotal : fullTy.total = true := Phrase.admitted_total _ tape.pure
      let t := TapeRead.head (context := tapeContext) fullTotal
      let env' := fun (st : Env base (fullTy :: tapeContext)) => env st.2
      let subst' := envSubst.weaken fullTy
      let readIdx : TapeRead (fullTy :: tapeContext) idxTenTy := t.second.first
      let readBase : TapeRead (fullTy :: tapeContext) bTape := t.second.second.first
      let readUpd : TapeRead (fullTy :: tapeContext) uTape := t.second.second.second
      .withLocal
        (sourcePoint := fun (st : Env base (fullTy :: tapeContext)) => Env.toTy (env st.2))
        (targetPoint := fun (st : Env base (fullTy :: tapeContext)) =>
          (Phrase.scatterAdd (.real domain row) baseTen indices updates).eval base
            (Bool.and_eq_true_iff.mpr ⟨basePure, Bool.and_eq_true_iff.mpr ⟨indicesPure, updatesPure⟩⟩)
            (env st.2))
        tape
        (.add
          (.compose
            (.transport (.tensor targetShape (.real domain)))
            (sBase.residual env' subst' readBase))
          (.compose
            (.scatterAddUpdates row readIdx)
            (sUpdates.residual env' subst' readUpd)))
    reads := fun env envSubst tape =>
      ⟨freeEnds ctxFree (.tensor targetShape (.real domain)),
        freeEnds ctxFree (.tensor targetShape (.real domain)),
        ⟨freeEnds ctxFree (.tensor targetShape (.real domain)),
          freeEnds (.tensor targetShape (.real domain)) (.tensor targetShape (.real domain)),
          sBase.reads _ _ _⟩,
        ⟨freeEnds ctxFree (.tensor targetShape (.real domain)),
          freeEnds (.tensor updateShape (.real domain)) (.tensor targetShape (.real domain)),
          sUpdates.reads _ _ _⟩⟩
    dual_eq := fun {tapeContext} env envSubst tape recorded dir envAgrees consistent => by
      let fullTy := Ty.product (.tensor targetShape (.real domain)) savedTy
      let fullTotal : fullTy.total = true := Phrase.admitted_total _ tape.pure
      let t := TapeRead.head (context := tapeContext) fullTotal
      let env' := fun (st : Env base (fullTy :: tapeContext)) => env st.2
      let subst' := envSubst.weaken fullTy
      let st : Env base (fullTy :: tapeContext) := (tape.at recorded, recorded)
      let readIdx : TapeRead (fullTy :: tapeContext) idxTenTy := t.second.first
      let readBase : TapeRead (fullTy :: tapeContext) bTape := t.second.second.first
      let readUpd : TapeRead (fullTy :: tapeContext) uTape := t.second.second.second
      have hTape := consistent.trans (hPrimalEval (env recorded))
      have hAgrees' : Substitution.Agrees base subst'.subst (env recorded) st :=
        TapeSubst.weaken_agrees fullTy envSubst envAgrees (tape.at recorded)
      have hIdx : readIdx.at st = indices.eval base indicesPure (env recorded) := by
        rw [TapeRead.first_at, TapeRead.second_at, TapeRead.head_at, hTape]
      have hB := sBase.dual_eq env' subst' readBase st dir hAgrees' (by
        rw [TapeRead.first_at, TapeRead.second_at, TapeRead.second_at, TapeRead.head_at, hTape])
      have hU := sUpdates.dual_eq env' subst' readUpd st dir hAgrees' (by
        rw [TapeRead.second_at, TapeRead.second_at, TapeRead.second_at, TapeRead.head_at, hTape])
      have hIdxDual := sIndices.dual_root (env recorded) dir
      simp only [zip, ty_walk, zipAlgebra] at hIdxDual
      cases domain with
      | all | nonneg =>
          funext pos
          simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.Numeric.dualScatterAdd,
            Dual.Core.dualCast, Dual.Core.unary, Dual.Core.Body.scatterAdd,
            Phrase.weaken, phrase_walk, Renaming.weaken, Ty.share,
            phrase_eval, Var.get, zip, ty_walk, zipAlgebra, zipLane] at hB hU ⊢
          rw [hB, hU, hIdxDual]
          refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
          dsimp only [Lin.denote, Fiber.add, Fiber.transport, Fiber.ofReal, Fiber.toReal,
            Lane.ofReal, Lane.toReal, RealLeaf.numericRow, Carrier.Stock.Real.realLift]
          simp only [Base.scatterAdd, Base.scatterAddAt, TensorAdjoint.reduceAt_all_eq_fold]
          rw [show (TapeRead.head (context := tapeContext) fullTotal).second.first.at st =
              indices.eval base indicesPure (env recorded) from hIdx]
          refine congrArg (Dedekind.add _) (TensorAdjoint.fold_congr fun u => ?_)
          by_cases hit : Shape.indexEqual targetShape (indices.eval base indicesPure (env recorded) u) pos = true
          · simp only [hit, ↓reduceIte]; rfl
          · simp only [hit]
            exact Dedekind.ofRat_zero
      | positive | nonzero | aboveMinusOne | unitInterval => exact nomatch row }

end RePPL.Inference.ADEV.Reverse.Unzip
