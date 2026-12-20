module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.ADEV.Reverse.Linear
public import RePPL.Inference.ADEV.Reverse.Linear.Phrase
public import RePPL.Inference.ADEV.Reverse.Staging
public import RePPL.Ch.Surface.Derived.Recompute
meta import Trust.Claim

@[expose] public section

/-! Splitting a pure value into a primal with a tape and a linear residual.

A `ValueSplit` of a pure value `value : Val context ty` computes the value
beside a first-order tape of saved intermediates in one pure expression,
`primalAndTape`, where every saved intermediate is bound once. Its residual is
a family of linear programs, one for every tape context: given how a tape
context sees the source environment (`env` semantically and `envSubst`
syntactically) and where it keeps this value's tape (a `TapeRead`), it maps the
environment's tangent to the value's tangent. Because `env` is parameterized
directly, child and parent residual endpoints match by definition without
renaming casts, while `envSubst` lets `recompute` checkpoint boundaries
re-evaluate interior forward expressions inside the backward pass without
saving interior intermediates on the primal tape. -/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Reverse.Unzip

open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space
open RePPL.Ch.Surface.Derived.Recompute
open RePPL.Inference.ADEV.Reverse.Interface
open RePPL.Inference.ADEV.Reverse.Linear
open RePPL.Inference.ADEV.Reverse.Linear.Phrase
open RePPL.Inference.ADEV.Reverse.Staging

/-! ### Purity -/

theorem pair_pure_val {context : Ctx} {left right : Ty}
    {first : Val context left} {second : Val context right}
    (firstPure : Pure first) (secondPure : Pure second) :
    Pure (Phrase.pair first second) :=
  Bool.and_eq_true_iff.mpr ⟨firstPure, secondPure⟩

theorem projectFirst_pure_val {context : Ctx} {left right : Ty}
    {pair : Val context (.product left right)} (pure : Pure pair) :
    Pure (Phrase.projectFirst pair) := by
  have total : (left.total && right.total) = true := Phrase.admitted_total pair pure
  have both := Bool.and_eq_true_iff.mp total
  exact Bool.and_eq_true_iff.mpr ⟨both.1, Bool.and_eq_true_iff.mpr ⟨both.2, pure⟩⟩

theorem projectSecond_pure_val {context : Ctx} {left right : Ty}
    {pair : Val context (.product left right)} (pure : Pure pair) :
    Pure (Phrase.projectSecond pair) := by
  have total : (left.total && right.total) = true := Phrase.admitted_total pair pure
  have both := Bool.and_eq_true_iff.mp total
  exact Bool.and_eq_true_iff.mpr ⟨both.1, Bool.and_eq_true_iff.mpr ⟨both.2, pure⟩⟩

theorem letIn_pure_val {context : Ctx} {bound result : Ty} {value : Val context bound}
    {body : Val (bound :: context) result} (valuePure : Pure value) (bodyPure : Pure body) :
    Pure (Linear.Phrase.letIn value body) :=
  Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr
        ⟨Phrase.admitted_total value valuePure,
          Bool.and_eq_true_iff.mpr ⟨Phrase.admitted_total body bodyPure, bodyPure⟩⟩,
      valuePure⟩

theorem rename_pure_val {source target : Ctx} {ty : Ty} {value : Val source ty}
    (pure : Pure value) (rename : Renaming source target) : Pure (value.rename rename) :=
  (Phrase.admitted_rename value rename).trans pure

theorem ite_pure_val {context : Ctx} {ty : Ty} {cond : Val context .bool}
    {onTrue onFalse : Val context ty} (condPure : Pure cond) (truePure : Pure onTrue)
    (falsePure : Pure onFalse) : Pure (Phrase.ite cond onTrue onFalse) :=
  Bool.and_eq_true_iff.mpr ⟨condPure, Bool.and_eq_true_iff.mpr ⟨truePure, falsePure⟩⟩

/-! ### Tape reads of a tape -/

/-- The first component of a tape read. -/
def _root_.RePPL.Inference.ADEV.Reverse.Linear.TapeRead.first {context : Ctx} {left right : Ty}
    (read : TapeRead context (.product left right)) : TapeRead context left :=
  ⟨.projectFirst read.value, projectFirst_pure_val read.pure⟩

/-- The second component of a tape read. -/
def _root_.RePPL.Inference.ADEV.Reverse.Linear.TapeRead.second {context : Ctx} {left right : Ty}
    (read : TapeRead context (.product left right)) : TapeRead context right :=
  ⟨.projectSecond read.value, projectSecond_pure_val read.pure⟩

/-- The head of a tape context, read as its tape. -/
def _root_.RePPL.Inference.ADEV.Reverse.Linear.TapeRead.head {context : Ctx} {ty : Ty}
    (total : ty.total = true) : TapeRead (ty :: context) ty :=
  ⟨.var .head, total⟩

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.TapeRead.first_at {context : Ctx}
    {left right : Ty} (read : TapeRead context (.product left right)) (tape : Env base context) :
    read.first.at tape = (read.at tape).1 :=
  projectFirst_eval _ _ tape

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.TapeRead.second_at {context : Ctx}
    {left right : Ty} (read : TapeRead context (.product left right)) (tape : Env base context) :
    read.second.at tape = (read.at tape).2 :=
  projectSecond_eval _ _ tape

theorem _root_.RePPL.Inference.ADEV.Reverse.Linear.TapeRead.head_at {context : Ctx} {ty : Ty}
    (total : ty.total = true) (head : ty.denote base) (rest : Env base context) :
    (TapeRead.head (context := context) total).at (head, rest) = head :=
  var_eval _ _ _

/-! ### Syntactic environment substitutions into a tape context -/

/-- A pure substitution reading every variable of `context` inside `tapeContext`. -/
structure TapeSubst (context tapeContext : Ctx) where
  subst : Substitution context tapeContext
  admits : Substitution.Admits subst

namespace TapeSubst

/-- Read `context` beneath one extra tape binder. -/
def root (bound : Ty) (context : Ctx) : TapeSubst context (bound :: context) where
  subst v := .var (.tail v)
  admits _ total := total

theorem root_agrees (bound : Ty) (context : Ctx) (tape : Env base (bound :: context)) :
    Substitution.Agrees base (root bound context).subst tape.2 tape := by
  intro _ v _
  exact var_eval (.tail v) _ tape

/-- Weaken a substitution beneath one additional binder. -/
def weaken {context tapeContext : Ctx} (bound : Ty) (s : TapeSubst context tapeContext) :
    TapeSubst context (bound :: tapeContext) where
  subst v := (s.subst v).weaken bound
  admits v total := rename_pure_val (s.admits v total) (Renaming.weaken bound)

theorem weaken_agrees {context tapeContext : Ctx} (bound : Ty) (s : TapeSubst context tapeContext)
    {env : Env base context} {tape : Env base tapeContext}
    (agrees : Substitution.Agrees base s.subst env tape) (head : bound.denote base) :
    Substitution.Agrees base (s.weaken bound).subst env (head, tape) := by
  intro _ v pure
  have basePure : Pure (s.subst v) := by
    change ((s.subst v).rename (Renaming.weaken bound)).admitted = true at pure
    rwa [Phrase.admitted_rename] at pure
  exact (Val.eval_weakened (s.subst v) bound pure basePure head tape).trans (agrees v basePure)

/-- Extend a substitution with a tape read for a newly bound variable. -/
def cons {context tapeContext : Ctx} {bound : Ty} (read : TapeRead tapeContext bound)
    (s : TapeSubst context tapeContext) : TapeSubst (bound :: context) tapeContext where
  subst
    | .head => read.value
    | .tail v => s.subst v
  admits
    | .head, _ => read.pure
    | .tail v, total => s.admits v total

theorem cons_agrees {context tapeContext : Ctx} {bound : Ty} (read : TapeRead tapeContext bound)
    (s : TapeSubst context tapeContext) {headVal : bound.denote base} {env : Env base context}
    {tape : Env base tapeContext} (headEq : read.at tape = headVal)
    (agrees : Substitution.Agrees base s.subst env tape) :
    Substitution.Agrees base (cons read s).subst (headVal, env) tape := by
  intro _ v pure
  cases v with
  | head => exact headEq
  | tail v => exact agrees v pure

/-- Lift a substitution beneath a matching binder (such as a `tabulate` index). -/
def lift {context tapeContext : Ctx} (bound : Ty) (s : TapeSubst context tapeContext) :
    TapeSubst (bound :: context) (bound :: tapeContext) where
  subst := Substitution.lift s.subst
  admits
    | .head, total => total
    | .tail v, total => rename_pure_val (s.admits v total) (Renaming.weaken bound)

theorem lift_agrees {context tapeContext : Ctx} (bound : Ty) (s : TapeSubst context tapeContext)
    {env : Env base context} {tape : Env base tapeContext}
    (agrees : Substitution.Agrees base s.subst env tape) (head : bound.denote base) :
    Substitution.Agrees base (s.lift bound).subst (head, env) (head, tape) :=
  Substitution.Agrees.lift base agrees head

/-- Apply a tape substitution to a pure value to obtain a `TapeRead`. -/
def applyVal {context tapeContext : Ctx} {ty : Ty} (s : TapeSubst context tapeContext)
    (val : Val context ty) (pure : Pure val) : TapeRead tapeContext ty where
  value := val.subst s.subst
  pure := Phrase.admitted_subst val s.admits pure

theorem applyVal_at {context tapeContext : Ctx} {ty : Ty} (s : TapeSubst context tapeContext)
    (val : Val context ty) (pure : Pure val) {env : Env base context}
    {tape : Env base tapeContext} (agrees : Substitution.Agrees base s.subst env tape) :
    (s.applyVal val pure).at tape = val.eval base pure env :=
  Phrase.eval_subst base val s.subst env tape agrees pure (s.applyVal val pure).pure

end TapeSubst

/-! ### Sum-free contexts -/

theorem varFree : {context : Ctx} → {ty : Ty} → SumFree (ctxTy context) → Var context ty → SumFree ty
  | _ :: _, _, free, .head => free.left
  | _ :: _, _, free, .tail v => varFree free.right v

theorem trackedVar : {context : Ctx} → {ty : Ty} → TrackedCtx context → Var context ty → Tracked ty
  | _ :: _, _, tracked, .head => tracked.1
  | _ :: _, _, tracked, .tail v => trackedVar tracked.2 v

theorem firstOrderVar : {context : Ctx} → {ty : Ty} → FirstOrderContext context → Var context ty → FirstOrder ty
  | _ :: _, _, ⟨head, _⟩, .head => head
  | _ :: _, _, ⟨_, tail⟩, .tail v => firstOrderVar tail v

/-- Every binder in a context has a total type. -/
def CtxTotal : Ctx → Bool
  | [] => true
  | ty :: rest => ty.total && CtxTotal rest

theorem FirstOrderContext.ctxTotal : {context : Ctx} → FirstOrderContext context → CtxTotal context = true
  | [], _ => rfl
  | _ :: _, ⟨head, tail⟩ => by
      simp only [CtxTotal, head.total, FirstOrderContext.ctxTotal tail, Bool.and_true]

theorem totalVar : {context : Ctx} → {ty : Ty} → CtxTotal context = true → Var context ty → ty.total = true
  | _ :: _, _, h, .head => (Bool.and_eq_true_iff.mp h).1
  | _ :: _, _, h, .tail v => totalVar (Bool.and_eq_true_iff.mp h).2 v

/-- The ends of a node whose types are sum-free: no tape read. -/
abbrev freeEnds {context : Ctx} {source target : Ty}
    {sourcePoint : Env base context → source.denote base}
    {targetPoint : Env base context → target.denote base}
    (sourceFree : SumFree source) (targetFree : SumFree target) :
    PointReads sourcePoint ×' PointReads targetPoint :=
  ⟨.inl sourceFree, .inl targetFree⟩

/-! ### Projecting a variable -/

/-- A variable's fiber in an environment's fiber. -/
def varFiber : {context : Ctx} → {ty : Ty} → (v : Var context ty) →
    (env : Env base context) → EnvFiber context env → Fiber ty (v.get base env)
  | _ :: _, _, .head, _, dir => dir.1
  | _ :: _, _, .tail v, env, dir => varFiber v env.2 dir.2

/-- The dual of a variable in a zipped environment is the variable zipped with
its fiber. -/
theorem dualVar_zipEnv : {context : Ctx} → {ty : Ty} →
    (tracked : TrackedCtx context) → (v : Var context ty) →
    (env : Env base context) → (dir : EnvFiber context env) →
    (Dual.Core.dualVar v).get base (zipEnv tracked env dir) =
      zip (trackedVar tracked v) (v.get base env) (varFiber v env dir)
  | _ :: _, _, _, .head, _, _ => rfl
  | _ :: _, _, tracked, .tail v, env, dir => dualVar_zipEnv tracked.2 v env.2 dir.2

/-- The projection of an environment's fiber onto a variable's. -/
noncomputable def ctxProj {tapeContext : Ctx} : {context : Ctx} → {ty : Ty} → (v : Var context ty) →
    (env : Env base tapeContext → Env base context) →
    Lin tapeContext (ctxTy context) (fun tape => Env.toTy (env tape)) ty
      (fun tape => v.get base (env tape))
  | _ :: _, _, .head, _ => .fst
  | _ :: _, _, .tail v, env => .compose (ctxProj v (fun tape => (env tape).2)) .snd

noncomputable def ctxProj_reads {tapeContext : Ctx} : {context : Ctx} → {ty : Ty} →
    (v : Var context ty) → (env : Env base tapeContext → Env base context) →
    SumFree (ctxTy context) → (ctxProj v env).Reads
  | _ :: _, _, .head, _, free => freeEnds free free.left
  | _ :: _, _, .tail v, env, free =>
      ⟨freeEnds free (varFree free.right v), ctxProj_reads v (fun tape => (env tape).2) free.right,
        freeEnds free free.right⟩

theorem ctxProj_denote {tapeContext : Ctx} : {context : Ctx} → {ty : Ty} → (v : Var context ty) →
    (env : Env base tapeContext → Env base context) → (tape : Env base tapeContext) →
    (dir : EnvFiber context (env tape)) →
    (ctxProj v env).denote tape dir = varFiber v (env tape) dir
  | _ :: _, _, .head, _, _, _ => rfl
  | _ :: _, _, .tail v, env, tape, dir => ctxProj_denote v (fun tape => (env tape).2) tape dir.2

/-! ### Points carried by transport -/

/-- Zipping a value with a fiber carried to it from an equal value. -/
theorem zip_transport {ty : Ty} (free : SumFree ty) (tracked : Tracked ty)
    {first second : ty.denote base} (same : first = second) (fiber : Fiber ty first) :
    zip tracked second (Fiber.transport free second fiber) = zip tracked first fiber := by
  subst same
  rw [Fiber.transport_self]

/-! ### `ValueSplit` -/

/-- A split of a pure value into a primal with a tape and a linear residual. -/
structure ValueSplit {context : Ctx} {ty : Ty} (tracked : TrackedCtx context)
    (resultTracked : Tracked ty) (value : Val context ty) (pure : Pure value) where
  free : SumFree ty
  firstOrder : FirstOrder ty
  saved : Ty
  savedType : FirstOrder saved
  primalAndTape : Val context (.product ty saved)
  primalAndTape_pure : Pure primalAndTape
  primal_eq : ∀ env, (primalAndTape.eval base primalAndTape_pure env).1 = value.eval base pure env
  residual : {tapeContext : Ctx} → (env : Env base tapeContext → Env base context) →
    TapeSubst context tapeContext →
    TapeRead tapeContext (.product ty saved) →
    Lin tapeContext (ctxTy context) (fun tape => Env.toTy (env tape)) ty
      (fun tape => value.eval base pure (env tape))
  reads : ∀ {tapeContext : Ctx} (env : Env base tapeContext → Env base context)
    (envSubst : TapeSubst context tapeContext)
    (tape : TapeRead tapeContext (.product ty saved)), (residual env envSubst tape).Reads
  dual_eq : ∀ {tapeContext : Ctx} (env : Env base tapeContext → Env base context)
    (envSubst : TapeSubst context tapeContext)
    (tape : TapeRead tapeContext (.product ty saved)) (recorded : Env base tapeContext)
    (dir : EnvFiber context (env recorded)),
    Substitution.Agrees base envSubst.subst (env recorded) recorded →
    tape.at recorded = primalAndTape.eval base primalAndTape_pure (env recorded) →
    (Dual.Core.dualValue value).eval base (Dual.Core.dualValue_pure pure)
        (zipEnv tracked (env recorded) dir) =
      zip resultTracked (value.eval base pure (env recorded))
        ((residual env envSubst tape).denote recorded dir)

namespace ValueSplit

variable {context : Ctx} {ty : Ty} {tracked : TrackedCtx context} {resultTracked : Tracked ty}
  {value : Val context ty} {pure : Pure value}

/-- A split's tape type is total. -/
theorem tape_total (split : ValueSplit tracked resultTracked value pure) :
    (Ty.product ty split.saved).total = true :=
  Phrase.admitted_total _ split.primalAndTape_pure

/-- The tape type is first order. -/
theorem tapeType (split : ValueSplit tracked resultTracked value pure) :
    FirstOrder (.product ty split.saved) :=
  .product split.firstOrder split.savedType

/-- The residual at the tape context that holds the tape beside the source
environment. -/
abbrev rootResidual (split : ValueSplit tracked resultTracked value pure) :
    Lin (.product ty split.saved :: context) (ctxTy context)
      (fun (tape : Env base (.product ty split.saved :: context)) => Env.toTy tape.2) ty
      (fun (tape : Env base (.product ty split.saved :: context)) => value.eval base pure tape.2) :=
  split.residual (fun (tape : Env base (.product ty split.saved :: context)) => tape.2)
    (TapeSubst.root (.product ty split.saved) context)
    (TapeRead.head split.tape_total)

/-- The root residual agrees with the dual on a recorded tape. -/
theorem dual_root (split : ValueSplit tracked resultTracked value pure) (env : Env base context)
    (dir : EnvFiber context env) :
    (Dual.Core.dualValue value).eval base (Dual.Core.dualValue_pure pure) (zipEnv tracked env dir) =
      zip resultTracked (value.eval base pure env)
        (split.rootResidual.denote (split.primalAndTape.eval base split.primalAndTape_pure env, env) dir) :=
  split.dual_eq (fun (tape : Env base (.product ty split.saved :: context)) => tape.2)
    (TapeSubst.root (.product ty split.saved) context)
    (TapeRead.head split.tape_total)
    (split.primalAndTape.eval base split.primalAndTape_pure env, env) dir
    (TapeSubst.root_agrees _ _ _)
    (TapeRead.head_at _ _ _)

/-- Every split stages its value. -/
@[trust_claim] noncomputable def toValueStaging (split : ValueSplit tracked resultTracked value pure) :
    ValueStaging tracked resultTracked value pure (Dual.Core.dualValue_pure pure) where
  tangent env dir :=
    split.rootResidual.denote (split.primalAndTape.eval base split.primalAndTape_pure env, env) dir
  linear env :=
    split.rootResidual.denote_linear (split.primalAndTape.eval base split.primalAndTape_pure env, env)
  dual env dir := split.dual_root env dir

end ValueSplit

/-! ### Variables and constants -/

/-- A variable keeps no tape: its residual projects the environment's fiber. -/
noncomputable def ValueSplit.var {context : Ctx} {ty : Ty} (tracked : TrackedCtx context)
    (ctxFree : SumFree (ctxTy context)) (v : Var context ty) (firstOrder : FirstOrder ty)
    (total : ty.total = true) :
    ValueSplit tracked (trackedVar tracked v) (Phrase.var v) total where
  free := varFree ctxFree v
  firstOrder := firstOrder
  saved := .unit
  savedType := .unit
  primalAndTape := .pair (.var v) .unit
  primalAndTape_pure := pair_pure_val total rfl
  primal_eq env := by simp only [phrase_eval]
  residual env _ _ :=
    .compose (.transport (varFree ctxFree v)) (ctxProj v env)
  reads env _ _ :=
    ⟨freeEnds ctxFree (varFree ctxFree v), freeEnds (varFree ctxFree v) (varFree ctxFree v),
      ctxProj_reads v env ctxFree⟩
  dual_eq env _ _ recorded dir _ _ := by
    show _ = zip (trackedVar tracked v) _
      (Fiber.transport (varFree ctxFree v) _ ((ctxProj v env).denote recorded dir))
    rw [zip_transport (varFree ctxFree v) (trackedVar tracked v) (by simp only [phrase_eval]),
      ctxProj_denote]
    simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, phrase_eval]
    exact dualVar_zipEnv tracked v (env recorded) dir

/-- A value whose dual carries the zero tangent keeps no tape. -/
noncomputable def ValueSplit.zeroTangent {context : Ctx} {ty : Ty} (tracked : TrackedCtx context)
    (resultTracked : Tracked ty) (ctxFree : SumFree (ctxTy context)) (free : SumFree ty)
    (firstOrder : FirstOrder ty) (value : Val context ty) (pure : Pure value)
    (dualZero : ∀ env dir,
      (Dual.Core.dualValue value).eval base (Dual.Core.dualValue_pure pure) (zipEnv tracked env dir) =
        zip resultTracked (value.eval base pure env) (Fiber.zero ty (value.eval base pure env))) :
    ValueSplit tracked resultTracked value pure where
  free := free
  firstOrder := firstOrder
  saved := .unit
  savedType := .unit
  primalAndTape := .pair value .unit
  primalAndTape_pure := pair_pure_val pure rfl
  primal_eq env := by simp only [phrase_eval]
  residual _ _ _ := .zero
  reads _ _ _ := freeEnds ctxFree free
  dual_eq env _ _ recorded dir _ _ := dualZero (env recorded) dir

/-! ### Shared bindings -/

/-- The renaming that reads a body's context beneath its bound value's tape. -/
abbrev bodyRenaming (bound boundTape : Ty) (context : Ctx) :
    Renaming (bound :: context) (bound :: boundTape :: context) :=
  Renaming.lift (Renaming.weaken boundTape)

section LetIn

variable {context : Ctx} {bound ty : Ty} {tracked : TrackedCtx context}
  {boundTracked : Tracked bound} {resultTracked : Tracked ty}
  {value : Val context bound} {valuePure : Pure value}
  {body : Val (bound :: context) ty} {bodyPure : Pure body}

/-- A `let`'s primal: the bound value's primal and tape once, then the body's
primal at the bound value, keeping the body's result, the value's tape and the
body's tape. -/
def letInPrimal (valueSplit : ValueSplit tracked boundTracked value valuePure)
    (bodySplit : ValueSplit (⟨boundTracked, tracked⟩ : TrackedCtx (bound :: context)) resultTracked
      body bodyPure) :
    Val context (.product ty (.product (.product bound valueSplit.saved) bodySplit.saved)) :=
  Linear.Phrase.letIn valueSplit.primalAndTape
    (Linear.Phrase.letIn (Phrase.projectFirst (Phrase.var .head))
      (Linear.Phrase.letIn
        (bodySplit.primalAndTape.rename
          (bodyRenaming bound (.product bound valueSplit.saved) context))
        (Phrase.pair (Phrase.projectFirst (Phrase.var .head))
          (Phrase.pair (Phrase.var (.tail (.tail .head))) (Phrase.projectSecond (Phrase.var .head))))))

theorem letInPrimal_pure (valueSplit : ValueSplit tracked boundTracked value valuePure)
    (bodySplit : ValueSplit (⟨boundTracked, tracked⟩ : TrackedCtx (bound :: context)) resultTracked
      body bodyPure) : Pure (letInPrimal valueSplit bodySplit) :=
  letIn_pure_val valueSplit.primalAndTape_pure
    (letIn_pure_val (projectFirst_pure_val (Inference.ADEV.Code.var_pure valueSplit.tape_total _))
      (letIn_pure_val (rename_pure_val bodySplit.primalAndTape_pure _)
        (pair_pure_val (projectFirst_pure_val (Inference.ADEV.Code.var_pure bodySplit.tape_total _))
          (pair_pure_val (Inference.ADEV.Code.var_pure valueSplit.tape_total _)
            (projectSecond_pure_val (Inference.ADEV.Code.var_pure bodySplit.tape_total _))))))

theorem letInPrimal_eval (valueSplit : ValueSplit tracked boundTracked value valuePure)
    (bodySplit : ValueSplit (⟨boundTracked, tracked⟩ : TrackedCtx (bound :: context)) resultTracked
      body bodyPure) (env : Env base context) :
    (letInPrimal valueSplit bodySplit).eval base (letInPrimal_pure valueSplit bodySplit) env =
      ((bodySplit.primalAndTape.eval base bodySplit.primalAndTape_pure
          ((valueSplit.primalAndTape.eval base valueSplit.primalAndTape_pure env).1, env)).1,
        (valueSplit.primalAndTape.eval base valueSplit.primalAndTape_pure env,
          (bodySplit.primalAndTape.eval base bodySplit.primalAndTape_pure
            ((valueSplit.primalAndTape.eval base valueSplit.primalAndTape_pure env).1, env)).2)) := by
  refine letIn_eval_of _ _ _ env
    (code := valueSplit.primalAndTape.eval base valueSplit.primalAndTape_pure env) rfl ?_
  refine letIn_eval_of _ _ _ _
    (code := (valueSplit.primalAndTape.eval base valueSplit.primalAndTape_pure env).1)
    (by simp only [phrase_eval, Var.get]) ?_
  refine letIn_eval_of _ _ _ _
    (code := bodySplit.primalAndTape.eval base bodySplit.primalAndTape_pure
      ((valueSplit.primalAndTape.eval base valueSplit.primalAndTape_pure env).1, env)) ?_ ?_
  · refine (Val.eval_renamed _ _ _ bodySplit.primalAndTape_pure _).trans ?_
    rw [Renaming.eval_lift, Renaming.eval_weaken]
  · simp only [phrase_eval, Var.get]

/-- A `let`'s value is its body at the bound value. -/
theorem eval_letIn (pure : Pure (Linear.Phrase.letIn value body)) (env : Env base context) :
    (Linear.Phrase.letIn value body).eval base pure env =
      body.eval base bodyPure (value.eval base valuePure env, env) :=
  letIn_eval_of _ _ pure env rfl rfl

/-- The dual of a `let` evaluates its body's dual at the bound value's dual. -/
theorem dualValue_letIn (pure : Pure (Linear.Phrase.letIn value body))
    (env : Env base (Dual.Core.dualCtx context)) :
    (Dual.Core.dualValue (Linear.Phrase.letIn value body)).eval base (Dual.Core.dualValue_pure pure) env =
      (Dual.Core.dualValue body).eval base (Dual.Core.dualValue_pure bodyPure)
        ((Dual.Core.dualValue value).eval base (Dual.Core.dualValue_pure valuePure) env, env) :=
  letIn_eval_of _ _ (Dual.Core.dualValue_pure pure) env rfl rfl

end LetIn

/-- A `let` binds its value once on the primal and keeps the value's tape and
the body's tape. The residual binds both tapes once and runs the body's
residual after lifting the environment's tangent by the value's. -/
noncomputable def ValueSplit.letIn {context : Ctx} {bound ty : Ty} {tracked : TrackedCtx context}
    {boundTracked : Tracked bound} {resultTracked : Tracked ty}
    (ctxFree : SumFree (ctxTy context))
    {value : Val context bound} {valuePure : Pure value}
    {body : Val (bound :: context) ty} {bodyPure : Pure body}
    (valueSplit : ValueSplit tracked boundTracked value valuePure)
    (bodySplit : ValueSplit (⟨boundTracked, tracked⟩ : TrackedCtx (bound :: context)) resultTracked
      body bodyPure)
    (pure : Pure (Linear.Phrase.letIn value body) := letIn_pure_val valuePure bodyPure) :
    ValueSplit tracked resultTracked (Linear.Phrase.letIn value body) pure :=
  let boundTape := Ty.product bound valueSplit.saved
  let bodyTape := Ty.product ty bodySplit.saved
  let bothTotal : (Ty.product bodyTape boundTape).total = true :=
    Bool.and_eq_true_iff.mpr ⟨bodySplit.tape_total, valueSplit.tape_total⟩
  { free := bodySplit.free
    firstOrder := bodySplit.firstOrder
    saved := .product boundTape bodySplit.saved
    savedType := .product valueSplit.tapeType bodySplit.savedType
    primalAndTape := letInPrimal valueSplit bodySplit
    primalAndTape_pure := letInPrimal_pure valueSplit bodySplit
    primal_eq := fun env => by
      rw [letInPrimal_eval, eval_letIn (bodyPure := bodyPure) (valuePure := valuePure),
        ← valueSplit.primal_eq env]
      exact bodySplit.primal_eq _
    residual := fun {tapeContext} env envSubst tape =>
      let both : TapeRead tapeContext (.product bodyTape boundTape) :=
        ⟨.pair (.pair (.projectFirst tape.value) (.projectSecond (.projectSecond tape.value)))
            (.projectFirst (.projectSecond tape.value)),
          pair_pure_val
            (pair_pure_val (projectFirst_pure_val tape.pure)
              (projectSecond_pure_val (projectSecond_pure_val tape.pure)))
            (projectFirst_pure_val (projectSecond_pure_val tape.pure))⟩
      let valSubst : TapeSubst context (.product bodyTape boundTape :: tapeContext) :=
        envSubst.weaken (.product bodyTape boundTape)
      let bodySubst : TapeSubst (bound :: context) (.product bodyTape boundTape :: tapeContext) :=
        TapeSubst.cons (TapeRead.head bothTotal).second.first valSubst
      .withLocal both
        (.compose
          (.transport (sourcePoint := fun (inner : Env base (.product bodyTape boundTape :: tapeContext)) =>
              body.eval base bodyPure (value.eval base valuePure (env inner.2), env inner.2))
            (targetPoint := fun (inner : Env base (.product bodyTape boundTape :: tapeContext)) =>
              (Linear.Phrase.letIn value body).eval base pure (env inner.2))
            bodySplit.free)
          (.compose
            (bodySplit.residual
              (fun (inner : Env base (.product bodyTape boundTape :: tapeContext)) =>
                (value.eval base valuePure (env inner.2), env inner.2))
              bodySubst
              (TapeRead.head bothTotal).first)
            (.pair
              (valueSplit.residual
                (fun (inner : Env base (.product bodyTape boundTape :: tapeContext)) => env inner.2)
                valSubst
                (TapeRead.head bothTotal).second)
              .id)))
    reads := fun env envSubst tape =>
      ⟨freeEnds ctxFree bodySplit.free,
        freeEnds ctxFree bodySplit.free, freeEnds bodySplit.free bodySplit.free,
        freeEnds ctxFree bodySplit.free, bodySplit.reads _ _ _,
        freeEnds ctxFree (.product valueSplit.free ctxFree), valueSplit.reads _ _ _,
        freeEnds ctxFree ctxFree⟩
    dual_eq := fun {tapeContext} env envSubst tape recorded dir envAgrees consistent => by
      let both : TapeRead tapeContext (.product bodyTape boundTape) :=
        ⟨.pair (.pair (.projectFirst tape.value) (.projectSecond (.projectSecond tape.value)))
            (.projectFirst (.projectSecond tape.value)),
          pair_pure_val
            (pair_pure_val (projectFirst_pure_val tape.pure)
              (projectSecond_pure_val (projectSecond_pure_val tape.pure)))
            (projectFirst_pure_val (projectSecond_pure_val tape.pure))⟩
      let valSubst : TapeSubst context (.product bodyTape boundTape :: tapeContext) :=
        envSubst.weaken (.product bodyTape boundTape)
      let bodySubst : TapeSubst (bound :: context) (.product bodyTape boundTape :: tapeContext) :=
        TapeSubst.cons (TapeRead.head bothTotal).second.first valSubst
      have hBoth : both.at recorded =
          (((tape.at recorded).1, (tape.at recorded).2.2), (tape.at recorded).2.1) := by
        simp only [both, TapeRead.at, phrase_eval]
      have hTape := consistent.trans (letInPrimal_eval valueSplit bodySplit (env recorded))
      have hVal := valueSplit.primal_eq (env recorded)
      have hValAgrees : Substitution.Agrees base valSubst.subst (env recorded) (both.at recorded, recorded) :=
        TapeSubst.weaken_agrees _ envSubst envAgrees (both.at recorded)
      have hHeadEq : (TapeRead.head bothTotal).second.first.at (both.at recorded, recorded) =
          value.eval base valuePure (env recorded) := by
        rw [TapeRead.first_at, TapeRead.second_at, TapeRead.head_at, hBoth, hTape]
        exact hVal
      have hBodyAgrees :
          Substitution.Agrees base bodySubst.subst
            (value.eval base valuePure (env recorded), env recorded)
            (both.at recorded, recorded) :=
        TapeSubst.cons_agrees _ valSubst hHeadEq hValAgrees
      have hV := valueSplit.dual_eq
        (fun (inner : Env base (.product bodyTape boundTape :: tapeContext)) => env inner.2)
        valSubst
        (TapeRead.head bothTotal).second
        (both.at recorded, recorded) dir hValAgrees
        (by rw [TapeRead.second_at, TapeRead.head_at, hBoth, hTape])
      have hB := bodySplit.dual_eq
        (fun (inner : Env base (.product bodyTape boundTape :: tapeContext)) =>
          (value.eval base valuePure (env inner.2), env inner.2))
        bodySubst
        (TapeRead.head bothTotal).first
        (both.at recorded, recorded)
        ((valueSplit.residual
            (fun (inner : Env base (.product bodyTape boundTape :: tapeContext)) => env inner.2)
            valSubst (TapeRead.head bothTotal).second).denote (both.at recorded, recorded) dir, dir)
        hBodyAgrees
        (by
          rw [TapeRead.first_at, TapeRead.head_at, hBoth, hTape]
          dsimp only
          rw [hVal]
          rfl)
      refine (dualValue_letIn (valuePure := valuePure) (bodyPure := bodyPure) pure _).trans ?_
      refine (congrArg (fun first => (Dual.Core.dualValue body).eval base
        (Dual.Core.dualValue_pure bodyPure) (first, zipEnv tracked (env recorded) dir)) hV).trans ?_
      refine hB.trans ?_
      exact (zip_transport bodySplit.free resultTracked
        (eval_letIn (bodyPure := bodyPure) (valuePure := valuePure) pure (env recorded)).symm _).symm }

/-! ### Activation checkpointing (`recompute`) -/

/-- Checkpointed split of `recompute inner`: saves NO interior intermediates on
the forward primal tape (`saved = .unit`, emitting `inner` directly so interior
intermediates stay single-use), and locally recomputes `innerSplit.primalAndTape`
from the boundary environment inside the backward pass via `Lin.withLocal`. -/
@[trust_claim] noncomputable def ValueSplit.recompute {context : Ctx} {ty : Ty}
    {tracked : TrackedCtx context} {resultTracked : Tracked ty}
    (ctxFree : SumFree (ctxTy context))
    {inner : Val context ty} {innerPure : Pure inner}
    (innerSplit : ValueSplit tracked resultTracked inner innerPure)
    (pure : Pure (Surface.Derived.Recompute.recompute inner) := recompute_pure innerPure) :
    ValueSplit tracked resultTracked (Surface.Derived.Recompute.recompute inner) pure :=
  let innerTape := Ty.product ty innerSplit.saved
  { free := innerSplit.free
    firstOrder := innerSplit.firstOrder
    saved := .unit
    savedType := .unit
    primalAndTape := .pair inner .unit
    primalAndTape_pure := pair_pure_val innerPure rfl
    primal_eq := fun env => by
      rw [recompute_eval base inner pure env]
      simp only [phrase_eval]
    residual := fun {tapeContext} env envSubst _ =>
      let recomp : TapeRead tapeContext innerTape :=
        envSubst.applyVal innerSplit.primalAndTape innerSplit.primalAndTape_pure
      .withLocal recomp
        (.compose
          (.transport (sourcePoint := fun (st : Env base (innerTape :: tapeContext)) =>
              inner.eval base innerPure (env st.2))
            (targetPoint := fun (st : Env base (innerTape :: tapeContext)) =>
              (Surface.Derived.Recompute.recompute inner).eval base pure (env st.2))
            innerSplit.free)
          (innerSplit.residual
            (fun (st : Env base (innerTape :: tapeContext)) => env st.2)
            (envSubst.weaken innerTape)
            (TapeRead.head innerSplit.tape_total)))
    reads := fun env envSubst _ =>
      ⟨freeEnds ctxFree innerSplit.free,
        freeEnds ctxFree innerSplit.free,
        freeEnds innerSplit.free innerSplit.free,
        innerSplit.reads _ _ _⟩
    dual_eq := fun {tapeContext} env envSubst _ recorded dir envAgrees _ => by
      let recomp : TapeRead tapeContext innerTape :=
        envSubst.applyVal innerSplit.primalAndTape innerSplit.primalAndTape_pure
      have hRecAt : recomp.at recorded =
          innerSplit.primalAndTape.eval base innerSplit.primalAndTape_pure (env recorded) :=
        TapeSubst.applyVal_at envSubst innerSplit.primalAndTape innerSplit.primalAndTape_pure envAgrees
      have hInner := innerSplit.dual_eq
        (fun (st : Env base (innerTape :: tapeContext)) => env st.2)
        (envSubst.weaken innerTape)
        (TapeRead.head innerSplit.tape_total)
        (recomp.at recorded, recorded) dir
        (TapeSubst.weaken_agrees innerTape envSubst envAgrees (recomp.at recorded))
        ((TapeRead.head_at innerSplit.tape_total _ _).trans hRecAt)
      have hDualRec :
          (Dual.Core.dualValue (Surface.Derived.Recompute.recompute inner)).eval base
            (Dual.Core.dualValue_pure pure) (zipEnv tracked (env recorded) dir) =
          (Dual.Core.dualValue inner).eval base (Dual.Core.dualValue_pure innerPure)
            (zipEnv tracked (env recorded) dir) := by
        simp only [Surface.Derived.Recompute.recompute, Dual.Core.dualValue, Dual.Core.dualPhrase, phrase_eval]
      refine hDualRec.trans (hInner.trans ?_)
      exact (zip_transport innerSplit.free resultTracked
        (recompute_eval base inner pure (env recorded)).symm _).symm }

end RePPL.Inference.ADEV.Reverse.Unzip
