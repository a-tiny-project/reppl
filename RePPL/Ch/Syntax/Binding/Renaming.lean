module
import RePPL.Ch.Syntax.Type.WalkSimp
meta import Trust.Claim

public import RePPL.Ch.Syntax.Core
public import RePPL.Ch.Syntax.Walk
meta import RePPL.Ch.Syntax.Type.WalkSimp
public meta import RePPL.Ch.Syntax.Walk.Step

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Binding.Renaming

abbrev _root_.RePPL.Ch.Syntax.Binding.Renaming (source target : Core.Ctx) :=
  {ty : Type.Ty} → Core.Var source ty → Core.Var target ty

/-- Extend a renaming beneath one binder: the binder's variable stays the
newest, and each older variable is renamed and stepped past it. -/
def lift {source target : Core.Ctx} {bound : Type.Ty} (rename : Renaming source target) :
    Renaming (bound :: source) (bound :: target) :=
  var_cases% (fun ty _ => Core.Var (bound :: target) ty) .head (fun _ rest => .tail (rename rest))

theorem lift_head {source target : Core.Ctx} {bound : Type.Ty} (rename : Renaming source target) :
    lift (bound := bound) rename .head = .head :=
  rfl

theorem lift_tail {source target : Core.Ctx} {bound ty : Type.Ty} (rename : Renaming source target)
    (rest : Core.Var source ty) : lift (bound := bound) rename (.tail rest) = .tail (rename rest) :=
  rfl

/-- The algebra of `Phrase.rename`. -/
def renameAlgebra :
    Core.Phrase.Algebra (fun source judgment _ =>
      {target : Core.Ctx} → Renaming source target → Core.Phrase target judgment) where
  var := fun {_} {_} boundVar {_} rename => .var (rename boundVar)
  unit := fun {_} {_} _ => .unit
  atomEq := fun {_} _ _ left right {_} rename => .atomEq (left rename) (right rename)
  indexEq := fun {_} {_} _ _ left right {_} rename => .indexEq (left rename) (right rename)
  indexArith := fun {_} {_} {_} op _ _ left right {_} rename =>
    .indexArith op (left rename) (right rename)
  literal := fun {_} {_} form value {_} _ => .literal form value
  pair := fun {_} {_} {_} _ _ left right {_} rename => .pair (left rename) (right rename)
  projectFirst := fun {_} {_} {_} _ child {_} rename => .projectFirst (child rename)
  projectSecond := fun {_} {_} {_} _ child {_} rename => .projectSecond (child rename)
  inl := fun {_} {_} {_} _ child {_} rename => .inl (child rename)
  inr := fun {_} {_} {_} _ child {_} rename => .inr (child rename)
  valueSumCases := fun {_} {_} {_} {_} _ _ _ scrutinee left right {_} rename =>
    .valueSumCases (scrutinee rename) (left rename.lift) (right rename.lift)
  lam := fun {_} {_} {_} _ body {_} rename => .lam (body rename.lift)
  app := fun {_} {_} {_} _ _ function argument {_} rename =>
    .app (function rename) (argument rename)
  ite := fun {_} {_} _ _ _ condition left right {_} rename =>
    .ite (condition rename) (left rename) (right rename)
  nullary := fun {_} {_} op {_} _ => .nullary op
  unary := fun {_} {_} {_} op _ operand {_} rename => .unary op (operand rename)
  binary := fun {_} {_} {_} {_} op _ _ leftOperand rightOperand {_} rename =>
    .binary op (leftOperand rename) (rightOperand rename)
  reduce := fun {_} {_} {_} op numeric _ child {_} rename => .reduce op numeric (child rename)
  tabulate := fun {_} {_} {_} _ body {_} rename => .tabulate (body rename.lift)
  tensorIndex := fun {_} {_} {_} _ _ tensor index {_} rename =>
    .tensorIndex (tensor rename) (index rename)
  dotGeneral := fun {_} {_} {_} {_} {_} spec numeric valid _ _ lhs rhs {_} rename =>
    .dotGeneral spec numeric valid (lhs rename) (rhs rename)
  scatterAdd := fun {_} {_} {_} {_} numeric _ _ _ baseTensor indices updates {_} rename =>
    .scatterAdd numeric (baseTensor rename) (indices rename) (updates rename)
  argsNil := fun {_} {_} _ => .argsNil
  argsCons := fun {_} {_} {_} _ _ first rest {_} rename => .argsCons (first rename) (rest rename)
  ret := fun {_} {_} _ value {_} rename => .ret (value rename)
  prim := fun {_} primitive _ arguments {_} rename => .prim primitive (arguments rename)
  lift := fun {_} {_} _ body {_} rename => .lift (body rename)
  bind := fun {_} {_} {_} {_} {_} _ _ source body {_} rename =>
    .bind (source rename) (body rename.lift)
  score := fun {_} _ weight {_} rename => .score (weight rename)
  sumCases := fun {_} {_} {_} {_} {_} _ _ _ scrutinee left right {_} rename =>
    .sumCases (scrutinee rename) (left rename.lift) (right rename.lift)
  superpose := fun {_} {_} {_} countable _ body {_} rename =>
    .superpose countable (body rename.lift)
  mem := fun {_} {_} {_} key _ body {_} rename => .mem key (body rename.lift)
  memRec := fun {_} {_} {_} {_} key order rank _ _ body {_} rename => .memRec key order rank (body (Renaming.lift rename.lift))
  vmap := fun {_} {_} {_} {_} {_} _ _ values body {_} rename =>
    .vmap (values rename) (body rename.lift)
  thunk := fun {_} {_} {_} _ body {_} rename => .thunk (body rename)
  force := fun {_} {_} {_} _ value {_} rename => .force (value rename)
  promote := fun {_} {_} _ body {_} rename => .promote (body rename)
  fail := fun {_} {_} {_} _ => .fail
  fix := fun {_} {_} {_} _ _ initial body {_} rename =>
    .fix (initial rename) (body (Renaming.lift rename.lift))
  rankFix := fun {_} {_} {_} {_} {_} order rank _ _ _ initial body {_} rename =>
    .rankFix order rank (initial rename) (body (Renaming.lift rename.lift))
  foldM := fun {_} {_} {_} {_} _ _ _ initial step rows {_} rename =>
    .foldM (initial rename) (step (Renaming.lift rename.lift)) (rows rename)
  normalizeTotal := fun {_} {_} _ body {_} rename => .normalizeTotal (body rename)
  roll := fun {_} {_} {_} {_} _ child {_} rename => .roll (child rename)
  unroll := fun {_} {_} {_} {_} {_} _ same child {_} rename => .unroll (child rename) same
  fold := fun {_} {_} {_} {_} {_} {_} _ _ same algebra tree {_} rename =>
    .fold (algebra rename) (tree rename) same

/-- Re-index the free variables of a `λCh` phrase along a context renaming,
keeping the program's meaning unchanged while moving it into a new parameter
context.

Each binder lifts the renaming automatically, including recursive binders in
`fix`, `rankFix`, and `memRec`. -/
def _root_.RePPL.Ch.Syntax.Core.Phrase.rename {source : Core.Ctx} {judgment : Core.Judgment}
    (phrase : Core.Phrase source judgment) {target : Core.Ctx} (rename : Renaming source target) :
    Core.Phrase target judgment :=
  Core.Phrase.walk renameAlgebra phrase rename

run_meta Walk.Step.addFoldUnfolding ``Core.Phrase.rename

dsimproc [phrase_walk] _root_.RePPL.Ch.Syntax.Core.Phrase.rename_step (RePPL.Ch.Syntax.Core.Phrase.rename _ _) := fun e => Walk.Step.foldStep e

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.rename_lam {context target : Core.Ctx}
    {argument result : Type.Ty} (body : Core.Phrase (argument :: context) (.val result))
    (rename : Renaming context target) :
    Core.Phrase.rename (Core.Phrase.lam body : Core.Phrase context (.val (.arrow argument result)))
        rename = .lam (body.rename rename.lift) :=
  rfl

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.rename_ret {context target : Core.Ctx}
    {result : Type.Ty} (value : Core.Phrase context (.val result))
    (rename : Renaming context target) :
    Core.Phrase.rename (Core.Phrase.ret value : Core.Phrase context (.code .prob result)) rename =
      .ret (value.rename rename) :=
  rfl

/-- Renaming keeps a phrase's head constructor. A recognizer that reads one
head constructor reads it through this, without unfolding `rename`. -/
theorem _root_.RePPL.Ch.Syntax.Core.Phrase.ctorIdx_rename {source target : Core.Ctx}
    {judgment : Core.Judgment} (phrase : Core.Phrase source judgment)
    (rename : Renaming source target) : (phrase.rename rename).ctorIdx = phrase.ctorIdx := by
  cases phrase <;> rfl

/-- Introduce one unused binder at the head of a context. -/
def weaken {context : Core.Ctx} (bound : Type.Ty) : Renaming context (bound :: context) :=
  fun boundVar => .tail boundVar

/-- Bring a `λCh` phrase into a larger context with one extra unused variable
bound at the head, without changing what the phrase computes.

Defined by renaming along `Renaming.weaken bound`. -/
@[implicit_reducible] def _root_.RePPL.Ch.Syntax.Core.Phrase.weaken {context : Core.Ctx}
    {judgment : Core.Judgment} (bound : Type.Ty) (phrase : Core.Phrase context judgment) :
    Core.Phrase (bound :: context) judgment :=
  phrase.rename (Renaming.weaken bound)

/-- Read a renamed phrase beneath one more unused binder. `skip bound id` is
`weaken bound`. -/
def skip {source target : Core.Ctx} (bound : Type.Ty) (rename : Renaming source target) :
    Renaming source (bound :: target) :=
  fun boundVar => .tail (rename boundVar)

/-- Send a new head variable to `boundVar` and the rest along `rename`. A call
whose arguments are variables in any order reads its callee through this. -/
def extend {source target : Core.Ctx} {bound : Type.Ty} (rename : Renaming source target)
    (boundVar : Core.Var target bound) : Renaming (bound :: source) target
  | _, .head => boundVar
  | _, .tail rest => rename rest

/-- Read past a list of new binders. `shift [a, b, c]` is `.tail ∘ .tail ∘ .tail`. -/
def shift {context : Core.Ctx} : (binders : Core.Ctx) → Renaming context (binders ++ context)
  | [] => fun boundVar => boundVar
  | _ :: rest => fun boundVar => .tail (shift rest boundVar)

theorem shift_nil {context : Core.Ctx} {ty : Type.Ty} (boundVar : Core.Var context ty) :
    shift [] boundVar = boundVar :=
  rfl

theorem shift_cons {context binders : Core.Ctx} {bound ty : Type.Ty}
    (boundVar : Core.Var context ty) :
    shift (bound :: binders) boundVar = .tail (shift binders boundVar) :=
  rfl

end RePPL.Ch.Syntax.Binding.Renaming
