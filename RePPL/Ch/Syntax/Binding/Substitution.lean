module
import RePPL.Ch.Syntax.Type.WalkSimp
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Binding.Renaming
meta import Trust.Claim
public meta import RePPL.Ch.Syntax.Walk.Step

@[expose] public section

/-! Substitution preserves pure evaluation for every base interpretation.
Measure substitution laws here concern syntax. The partial finite recognizer
does not provide a general semantic substitution theorem.
-/

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Binding

namespace Renaming

/-- The identity map on typed variables. -/
def id {context : Core.Ctx} : Renaming context context := fun boundVar => boundVar

/-- Compose context maps in the order that they act on syntax. -/
def comp {source middle target : Core.Ctx} (first : Renaming source middle)
    (second : Renaming middle target) : Renaming source target :=
  fun boundVar => second (first boundVar)

@[simp, trust_claim]
theorem lift_id {context : Core.Ctx} {bound : Type.Ty} :
    @lift context context bound id = @id (bound :: context) := by
  funext ty boundVar
  cases boundVar <;> rfl

@[simp, trust_claim]
theorem lift_comp {source middle target : Core.Ctx} {bound : Type.Ty}
    (first : Renaming source middle) (second : Renaming middle target) :
    @lift source target bound (comp first second) =
      @comp (bound :: source) (bound :: middle) (bound :: target) first.lift second.lift := by
  funext ty boundVar
  cases boundVar <;> rfl

end Renaming

namespace Env

/-- Assemble an environment from a value for every typed variable. -/
def _root_.RePPL.Ch.Syntax.Core.Env.tabulate (base : Core.Base) :
    {context : Core.Ctx} →
      ({ty : Type.Ty} → Core.Var context ty → ty.denote base) →
      Core.Env base context
  | [], _ => ()
  | _ :: _, values => (values .head, tabulate base (fun boundVar => values (.tail boundVar)))

/-- Typed lookup determines an environment. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Env.ext (base : Core.Base) {context : Core.Ctx}
    (left right : Core.Env base context)
    (same : ∀ {ty : Type.Ty} (boundVar : Core.Var context ty),
      boundVar.get base left = boundVar.get base right) : left = right := by
  induction context with
  | nil => cases left; cases right; rfl
  | cons ty context ih =>
      apply Prod.ext
      · exact same .head
      · apply ih
        intro result boundVar
        exact same (.tail boundVar)

end Env

@[simp, trust_claim]
theorem _root_.RePPL.Ch.Syntax.Core.Var.get_tabulate (base : Core.Base) {context : Core.Ctx}
    {ty : Type.Ty} (boundVar : Core.Var context ty)
    (values : {result : Type.Ty} → Core.Var context result → result.denote base) :
    boundVar.get base (Core.Env.tabulate base values) = values boundVar := by
  induction boundVar <;> simp_all [Core.Var.get, Core.Env.tabulate]

theorem _root_.RePPL.Ch.Syntax.Core.Env.tabulate_get (base : Core.Base) :
    {context : Core.Ctx} →
      (environment : Core.Env base context) →
      Core.Env.tabulate base (fun boundVar => boundVar.get base environment) = environment
  | [], () => rfl
  | _ :: _, (value, rest) => congrArg (Prod.mk value) (Core.Env.tabulate_get base rest)

namespace Renaming

/-- Pull an environment back along a typed context map. -/
def eval (base : Core.Base) {source target : Core.Ctx} (contextMap : Renaming source target)
    (environment : Core.Env base target) : Core.Env base source :=
  Core.Env.tabulate base (fun boundVar => (contextMap boundVar).get base environment)

@[simp, trust_claim]
theorem eval_lift (base : Core.Base) {source target : Core.Ctx} {bound : Type.Ty}
    (contextMap : Renaming source target) (value : bound.denote base)
    (environment : Core.Env base target) :
    eval base contextMap.lift (value, environment) = (value, contextMap.eval base environment) := by
  apply Core.Env.ext
  intro ty boundVar
  simp only [eval, Core.Var.get_tabulate]
  cases boundVar <;> simp [Core.Var.get, lift] <;> rfl

@[simp, trust_claim]
theorem eval_tail (base : Core.Base) {context : Core.Ctx} {bound : Type.Ty}
    (value : bound.denote base) (environment : Core.Env base context) :
    eval base (Core.Var.tail (other := bound)) (value, environment) = environment := by
  apply Core.Env.ext
  intro ty boundVar
  simp [eval, Core.Var.get]

/-- Renaming beneath one new binder reads the environment below it. -/
@[simp, trust_claim]
theorem eval_weaken (base : Core.Base) {context : Core.Ctx} {bound : Type.Ty}
    (value : bound.denote base) (environment : Core.Env base context) :
    eval base (weaken bound) (value, environment) = environment :=
  eval_tail base value environment

/-- The identity renaming reads the environment it is given. -/
@[simp]
theorem eval_id (base : Core.Base) {context : Core.Ctx} (environment : Core.Env base context) :
    eval base id environment = environment := by
  apply Core.Env.ext
  intro ty boundVar
  simp only [eval, Core.Var.get_tabulate, id]

/-- A skipped binder is dropped from the environment. -/
@[simp]
theorem eval_skip (base : Core.Base) {source target : Core.Ctx} {bound : Type.Ty}
    (contextMap : Renaming source target) (value : bound.denote base)
    (environment : Core.Env base target) :
    eval base (contextMap.skip bound) (value, environment) = contextMap.eval base environment := by
  apply Core.Env.ext
  intro ty boundVar
  simp [eval, skip, Core.Var.get]

/-- An extended renaming reads its new head at the variable it names. -/
@[simp]
theorem eval_extend (base : Core.Base) {source target : Core.Ctx} {bound : Type.Ty}
    (contextMap : Renaming source target) (boundVar : Core.Var target bound)
    (environment : Core.Env base target) :
    eval base (contextMap.extend boundVar) environment =
      (boundVar.get base environment, contextMap.eval base environment) := by
  apply Core.Env.ext
  intro ty selected
  simp only [eval, Core.Var.get_tabulate]
  cases selected <;> simp [Core.Var.get, extend] <;> rfl

end Renaming

/-! ## The Phrase family

Substitution over `Phrase` ranges over every judgment, so values, argument
tuples, computations, thunks, and the recursive binder of `recur` share one
set of laws.
-/

/-- A simultaneous, intrinsically typed substitution of values for variables. -/
abbrev Substitution (source target : Core.Ctx) :=
  {ty : Type.Ty} → Core.Var source ty → Core.Val target ty

namespace Substitution

/-- Leave each variable free in its original context. -/
def id {context : Core.Ctx} : Substitution context context := fun boundVar => .var boundVar

/-- Regard a typed variable map as a value substitution. -/
def ofRenaming {source target : Core.Ctx} (rename : Renaming source target) :
    Substitution source target :=
  fun boundVar => .var (rename boundVar)

def push {source target : Core.Ctx} {bound : Type.Ty} (substitution : Substitution source target)
    (value : Core.Val target bound) : Substitution (bound :: source) target :=
  var_cases% (fun ty _ => Core.Val target ty) value (fun _ rest => substitution rest)

theorem push_head {source target : Core.Ctx} {bound : Type.Ty}
    (substitution : Substitution source target) (value : Core.Val target bound) :
    push substitution value .head = value :=
  rfl

theorem push_tail {source target : Core.Ctx} {bound ty : Type.Ty}
    (substitution : Substitution source target) (value : Core.Val target bound)
    (rest : Core.Var source ty) :
    push substitution value (.tail rest) = substitution rest :=
  rfl

/-- Extend beneath one binder without capturing substituted free variables. -/
def lift {source target : Core.Ctx} {bound : Type.Ty} (substitution : Substitution source target) :
    Substitution (bound :: source) (bound :: target) :=
  var_cases% (fun ty _ => Core.Val (bound :: target) ty) (.var .head)
    (fun _ rest => (substitution rest).weaken bound)

theorem lift_head {source target : Core.Ctx} {bound : Type.Ty}
    (substitution : Substitution source target) :
    lift (bound := bound) substitution .head = .var .head :=
  rfl

theorem lift_tail {source target : Core.Ctx} {bound ty : Type.Ty}
    (substitution : Substitution source target) (rest : Core.Var source ty) :
    lift (bound := bound) substitution (.tail rest) = (substitution rest).weaken bound :=
  rfl

/-- Replace the newest variable and leave the enclosing context unchanged. -/
def single {context : Core.Ctx} {bound : Type.Ty} (replacement : Core.Val context bound) :
    Substitution (bound :: context) context :=
  var_cases% (fun ty _ => Core.Val context ty) replacement (fun _ rest => .var rest)

theorem single_head {context : Core.Ctx} {bound : Type.Ty} (replacement : Core.Val context bound) :
    single replacement .head = replacement :=
  rfl

theorem single_tail {context : Core.Ctx} {bound ty : Type.Ty}
    (replacement : Core.Val context bound) (rest : Core.Var context ty) :
    single replacement (.tail rest) = .var rest :=
  rfl

/-- Replace the newest variable by a value read beneath another newest
variable, and leave the enclosing context unchanged beneath it. -/
def replaceHead {context : Core.Ctx} {bound other : Type.Ty}
    (replacement : Core.Val (other :: context) bound) :
    Substitution (bound :: context) (other :: context) :=
  var_cases% (fun ty _ => Core.Val (other :: context) ty) replacement
    (fun _ rest => .var (.tail rest))

theorem replaceHead_head {context : Core.Ctx} {bound other : Type.Ty}
    (replacement : Core.Val (other :: context) bound) :
    replaceHead replacement .head = replacement :=
  rfl

theorem replaceHead_tail {context : Core.Ctx} {bound other ty : Type.Ty}
    (replacement : Core.Val (other :: context) bound) (rest : Core.Var context ty) :
    replaceHead replacement (.tail rest) = .var (.tail rest) :=
  rfl

end Substitution

namespace Phrase

/-- The algebra of `Phrase.subst`. -/
def _root_.RePPL.Ch.Syntax.Core.Phrase.substAlgebra :
    Core.Phrase.Algebra (fun source judgment _ =>
      {target : Core.Ctx} → Substitution source target → Core.Phrase target judgment) where
  var := fun {_} {_} boundVar {_} substitution => substitution boundVar
  unit := fun {_} {_} _ => .unit
  atomEq := fun {_} _ _ left right {_} substitution =>
    .atomEq (left substitution) (right substitution)
  indexEq := fun {_} {_} _ _ left right {_} substitution =>
    .indexEq (left substitution) (right substitution)
  indexArith := fun {_} {_} {_} op _ _ left right {_} substitution =>
    .indexArith op (left substitution) (right substitution)
  literal := fun {_} {_} form value {_} _ => .literal form value
  pair := fun {_} {_} {_} _ _ left right {_} substitution =>
    .pair (left substitution) (right substitution)
  projectFirst := fun {_} {_} {_} _ child {_} substitution => .projectFirst (child substitution)
  projectSecond := fun {_} {_} {_} _ child {_} substitution => .projectSecond (child substitution)
  inl := fun {_} {_} {_} _ child {_} substitution => .inl (child substitution)
  inr := fun {_} {_} {_} _ child {_} substitution => .inr (child substitution)
  valueSumCases := fun {_} {_} {_} {_} _ _ _ scrutinee left right {_} substitution =>
    .valueSumCases (scrutinee substitution) (left substitution.lift) (right substitution.lift)
  lam := fun {_} {_} {_} _ body {_} substitution => .lam (body substitution.lift)
  app := fun {_} {_} {_} _ _ function argument {_} substitution =>
    .app (function substitution) (argument substitution)
  ite := fun {_} {_} _ _ _ condition left right {_} substitution =>
    .ite (condition substitution) (left substitution) (right substitution)
  nullary := fun {_} {_} op {_} _ => .nullary op
  unary := fun {_} {_} {_} op _ operand {_} substitution => .unary op (operand substitution)
  binary := fun {_} {_} {_} {_} op _ _ leftOperand rightOperand {_} substitution =>
    .binary op (leftOperand substitution) (rightOperand substitution)
  reduce := fun {_} {_} {_} op numeric _ child {_} substitution =>
    .reduce op numeric (child substitution)
  tabulate := fun {_} {_} {_} _ body {_} substitution => .tabulate (body substitution.lift)
  tensorIndex := fun {_} {_} {_} _ _ tensor index {_} substitution =>
    .tensorIndex (tensor substitution) (index substitution)
  dotGeneral := fun {_} {_} {_} {_} {_} spec numeric valid _ _ lhs rhs {_} substitution =>
    .dotGeneral spec numeric valid (lhs substitution) (rhs substitution)
  scatterAdd := fun {_} {_} {_} {_} numeric _ _ _ baseTensor indices updates {_} substitution =>
    .scatterAdd numeric (baseTensor substitution) (indices substitution) (updates substitution)
  argsNil := fun {_} {_} _ => .argsNil
  argsCons := fun {_} {_} {_} _ _ first rest {_} substitution =>
    .argsCons (first substitution) (rest substitution)
  ret := fun {_} {_} _ value {_} substitution => .ret (value substitution)
  prim := fun {_} primitive _ arguments {_} substitution => .prim primitive (arguments substitution)
  lift := fun {_} {_} _ body {_} substitution => .lift (body substitution)
  bind := fun {_} {_} {_} {_} {_} _ _ source body {_} substitution =>
    .bind (source substitution) (body substitution.lift)
  score := fun {_} _ weight {_} substitution => .score (weight substitution)
  sumCases := fun {_} {_} {_} {_} {_} _ _ _ scrutinee left right {_} substitution =>
    .sumCases (scrutinee substitution) (left substitution.lift) (right substitution.lift)
  superpose := fun {_} {_} {_} countable _ body {_} substitution =>
    .superpose countable (body substitution.lift)
  mem := fun {_} {_} {_} key _ body {_} substitution => .mem key (body substitution.lift)
  memRec := fun {_} {_} {_} {_} key order rank _ _ body {_} substitution => .memRec key order rank (body (Substitution.lift substitution.lift))
  vmap := fun {_} {_} {_} {_} {_} _ _ values body {_} substitution =>
    .vmap (values substitution) (body substitution.lift)
  thunk := fun {_} {_} {_} _ body {_} substitution => .thunk (body substitution)
  force := fun {_} {_} {_} _ value {_} substitution => .force (value substitution)
  promote := fun {_} {_} _ body {_} substitution => .promote (body substitution)
  fail := fun {_} {_} {_} _ => .fail
  fix := fun {_} {_} {_} _ _ initial body {_} substitution =>
    .fix (initial substitution) (body (Substitution.lift substitution.lift))
  rankFix := fun {_} {_} {_} {_} {_} order rank _ _ _ initial body {_} substitution =>
    .rankFix order rank (initial substitution) (body (Substitution.lift substitution.lift))
  foldM := fun {_} {_} {_} {_} _ _ _ initial step rows {_} substitution =>
    .foldM (initial substitution) (step (Substitution.lift substitution.lift)) (rows substitution)
  normalizeTotal := fun {_} {_} _ body {_} substitution => .normalizeTotal (body substitution)
  roll := fun {_} {_} {_} {_} _ child {_} substitution => .roll (child substitution)
  unroll := fun {_} {_} {_} {_} {_} _ same child {_} substitution =>
    .unroll (child substitution) same
  fold := fun {_} {_} {_} {_} {_} {_} _ _ same algebra tree {_} substitution =>
    .fold (algebra substitution) (tree substitution) same

/-- Plug concrete value expressions in for every free parameter of a `λCh`
phrase simultaneously, such as calling a parameterized model or distribution
with computed arguments.

Preserves every binder, judgment, and type in `phrase` while replacing each
`Var source ty` with `substitution v : Val target ty`. -/
def _root_.RePPL.Ch.Syntax.Core.Phrase.subst {source : Core.Ctx} {judgment : Core.Judgment}
    (phrase : Core.Phrase source judgment) {target : Core.Ctx}
    (substitution : Substitution source target) : Core.Phrase target judgment :=
  Core.Phrase.walk Core.Phrase.substAlgebra phrase substitution

run_meta Walk.Step.addFoldUnfolding ``Core.Phrase.subst

dsimproc [phrase_walk] _root_.RePPL.Ch.Syntax.Core.Phrase.subst_step (RePPL.Ch.Syntax.Core.Phrase.subst _ _) := fun e => Walk.Step.foldStep e

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.subst_lam {context target : Core.Ctx}
    {argument result : Type.Ty} (body : Core.Phrase (argument :: context) (.val result))
    (substitution : Substitution context target) :
    Core.Phrase.subst (Core.Phrase.lam body : Core.Phrase context (.val (.arrow argument result)))
        substitution = .lam (body.subst substitution.lift) :=
  rfl

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.subst_ret {context target : Core.Ctx}
    {result : Type.Ty} (value : Core.Phrase context (.val result))
    (substitution : Substitution context target) :
    Core.Phrase.subst (Core.Phrase.ret value : Core.Phrase context (.code .prob result))
        substitution = .ret (value.subst substitution) :=
  rfl

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.subst_bind {context target : Core.Ctx}
    {first result : Type.Ty} {left right : Type.Grade}
    (source : Core.Phrase context (.code left first))
    (body : Core.Phrase (first :: context) (.code right result))
    (substitution : Substitution context target) :
    Core.Phrase.subst
        (Core.Phrase.bind source body : Core.Phrase context
          (.code (Type.Grade.join left right) result))
        substitution = .bind (source.subst substitution) (body.subst substitution.lift) :=
  rfl

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.subst_thunk {context target : Core.Ctx}
    {grade : Type.Grade} {result : Type.Ty} (body : Core.Phrase context (.code grade result))
    (substitution : Substitution context target) :
    Core.Phrase.subst (Core.Phrase.thunk body : Core.Phrase context (.val (.thunk grade result)))
        substitution = .thunk (body.subst substitution) :=
  rfl

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.subst_force {context target : Core.Ctx}
    {grade : Type.Grade} {result : Type.Ty}
    (value : Core.Phrase context (.val (.thunk grade result)))
    (substitution : Substitution context target) :
    Core.Phrase.subst (Core.Phrase.force value : Core.Phrase context (.code grade result))
        substitution = .force (value.subst substitution) :=
  rfl

/-- Replace the newest variable of a phrase by a value. -/
def _root_.RePPL.Ch.Syntax.Core.Phrase.instantiate {context : Core.Ctx} {bound : Type.Ty}
    {judgment : Core.Judgment} (phrase : Core.Phrase (bound :: context) judgment)
    (replacement : Core.Val context bound) : Core.Phrase context judgment :=
  phrase.subst (Substitution.single replacement)

end Phrase

namespace Substitution

/-- Compose substitutions in the order that they act on syntax. -/
def comp {source middle target : Core.Ctx} (first : Substitution source middle)
    (second : Substitution middle target) : Substitution source target :=
  fun boundVar => (first boundVar).subst second

/-- Rename all free variables in the substituted values. -/
def rename {source middle target : Core.Ctx} (substitution : Substitution source middle)
    (contextMap : Renaming middle target) : Substitution source target :=
  fun boundVar => (substitution boundVar).rename contextMap

/-- Select substituted values through a typed context renaming. -/
def preRename {source middle target : Core.Ctx} (contextMap : Renaming source middle)
    (substitution : Substitution middle target) : Substitution source target :=
  fun boundVar => substitution (contextMap boundVar)

theorem rename_push {source middle target : Core.Ctx} {bound : Type.Ty}
    (substitution : Substitution source middle) (value : Core.Val middle bound)
    (rename : Renaming middle target) :
    @Substitution.rename (bound :: source) middle target (Substitution.push substitution value)
        rename =
      @Substitution.push source target bound (substitution.rename rename)
        (value.rename rename) := by
  funext ty boundVar
  cases boundVar <;> rfl

theorem preRename_push {source middle target : Core.Ctx} {bound : Type.Ty}
    (rename : Renaming source middle) (substitution : Substitution middle target)
    (value : Core.Val target bound) :
    @Substitution.preRename (bound :: source) (bound :: middle) target rename.lift
        (Substitution.push substitution value) =
      @Substitution.push source target bound (Substitution.preRename rename substitution)
        value := by
  funext ty boundVar
  cases boundVar <;> rfl

@[simp, trust_claim]
theorem lift_id {context : Core.Ctx} {bound : Type.Ty} :
    @lift context context bound id = @id (bound :: context) := by
  funext ty boundVar
  cases boundVar <;> rfl

@[simp, trust_claim]
theorem lift_ofRenaming {source target : Core.Ctx} {bound : Type.Ty}
    (rename : Renaming source target) :
    @lift source target bound (ofRenaming rename) =
      @ofRenaming (bound :: source) (bound :: target) rename.lift := by
  funext ty boundVar
  cases boundVar <;> rfl

@[simp, trust_claim]
theorem lift_preRename {source middle target : Core.Ctx} {bound : Type.Ty}
    (contextMap : Renaming source middle) (substitution : Substitution middle target) :
    @lift source target bound (preRename contextMap substitution) =
      @preRename (bound :: source) (bound :: middle) (bound :: target) contextMap.lift
        substitution.lift := by
  funext ty boundVar
  cases boundVar <;> rfl

end Substitution

namespace Phrase

@[simp, trust_claim]
theorem _root_.RePPL.Ch.Syntax.Core.Phrase.subst_id {context : Core.Ctx} {judgment : Core.Judgment}
    (phrase : Core.Phrase context judgment) : phrase.subst Substitution.id = phrase := by
  induction phrase <;> simp_all only [phrase_walk, Substitution.lift_id] <;> rfl

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.subst_ofRenaming {source : Core.Ctx}
    {judgment : Core.Judgment} (phrase : Core.Phrase source judgment) {target : Core.Ctx}
    (rename : Renaming source target) :
    phrase.subst (Substitution.ofRenaming rename) = phrase.rename rename := by
  induction phrase generalizing target <;>
    simp_all only [phrase_walk, Substitution.lift_ofRenaming] <;>
    rfl

@[simp, trust_claim]
theorem _root_.RePPL.Ch.Syntax.Core.Phrase.rename_id {context : Core.Ctx} {judgment : Core.Judgment}
    (phrase : Core.Phrase context judgment) : phrase.rename Renaming.id = phrase := by
  rw [← Core.Phrase.subst_ofRenaming]
  exact phrase.subst_id

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.rename_comp {source : Core.Ctx}
    {judgment : Core.Judgment} (phrase : Core.Phrase source judgment) {middle target : Core.Ctx}
    (first : Renaming source middle) (second : Renaming middle target) :
    (phrase.rename first).rename second = phrase.rename (Renaming.comp first second) := by
  induction phrase generalizing middle target <;>
    simp_all only [phrase_walk, Renaming.lift_comp] <;>
    rfl

end Phrase

@[simp, trust_claim]
theorem Substitution.lift_rename {source middle target : Core.Ctx} {bound : Type.Ty}
    (substitution : Substitution source middle) (contextMap : Renaming middle target) :
    @Substitution.lift source target bound (substitution.rename contextMap) =
      @Substitution.rename (bound :: source) (bound :: middle) (bound :: target) substitution.lift
        contextMap.lift := by
  funext ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      simp only [Substitution.lift, Substitution.rename, Core.Phrase.weaken,
        Core.Phrase.rename_comp]
      rfl

namespace Phrase

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.rename_subst {source : Core.Ctx}
    {judgment : Core.Judgment} (phrase : Core.Phrase source judgment) {middle target : Core.Ctx}
    (substitution : Substitution source middle) (contextMap : Renaming middle target) :
    (phrase.subst substitution).rename contextMap =
      phrase.subst (substitution.rename contextMap) := by
  induction phrase generalizing middle target <;>
    simp_all only [phrase_walk, Substitution.lift_rename] <;>
    rfl

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.subst_rename {source : Core.Ctx}
    {judgment : Core.Judgment} (phrase : Core.Phrase source judgment) {middle target : Core.Ctx}
    (contextMap : Renaming source middle) (substitution : Substitution middle target) :
    (phrase.rename contextMap).subst substitution =
      phrase.subst (Substitution.preRename contextMap substitution) := by
  induction phrase generalizing middle target <;>
    simp_all only [phrase_walk, Substitution.lift_preRename] <;>
    rfl

end Phrase

@[simp, trust_claim]
theorem Substitution.lift_comp {source middle target : Core.Ctx} {bound : Type.Ty}
    (first : Substitution source middle) (second : Substitution middle target) :
    @Substitution.lift source target bound (first.comp second) =
      @Substitution.comp (bound :: source) (bound :: middle) (bound :: target) first.lift
        second.lift := by
  funext ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      simp only [Substitution.lift, Substitution.comp, Core.Phrase.weaken, Core.Phrase.rename_subst,
        Core.Phrase.subst_rename]
      rfl

namespace Phrase

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.subst_comp {source : Core.Ctx}
    {judgment : Core.Judgment} (phrase : Core.Phrase source judgment) {middle target : Core.Ctx}
    (first : Substitution source middle) (second : Substitution middle target) :
    (phrase.subst first).subst second = phrase.subst (first.comp second) := by
  induction phrase generalizing middle target <;>
    simp_all only [phrase_walk, Substitution.lift_comp] <;>
    rfl

end Phrase

namespace Substitution

@[simp, trust_claim]
theorem id_comp {source target : Core.Ctx} (substitution : Substitution source target) :
    @comp source source target id substitution = @substitution := by
  funext ty boundVar
  rfl

@[simp, trust_claim]
theorem comp_id {source target : Core.Ctx} (substitution : Substitution source target) :
    @comp source target target substitution id = @substitution := by
  funext ty boundVar
  exact (substitution boundVar).subst_id

@[trust_claim] theorem comp_assoc {source first second target : Core.Ctx}
    (left : Substitution source first) (middle : Substitution first second)
    (right : Substitution second target) :
    @comp source second target (left.comp middle) right =
      @comp source first target left (middle.comp right) := by
  funext ty boundVar
  exact (left boundVar).subst_comp middle right

end Substitution

namespace Phrase

/-- Instantiating a newly introduced unused binder recovers the original phrase. -/
@[simp, trust_claim]
theorem _root_.RePPL.Ch.Syntax.Core.Phrase.subst_single_rename {context : Core.Ctx}
    {bound : Type.Ty} {judgment : Core.Judgment} (phrase : Core.Phrase context judgment)
    (replacement : Core.Val context bound) :
    (phrase.weaken bound).instantiate replacement = phrase := by
  simp only [Core.Phrase.instantiate, Core.Phrase.weaken, Core.Phrase.subst_rename]
  exact phrase.subst_id

/-- One more argument of a call, composed onto the arguments before it, is
that argument pushed onto them. -/
theorem _root_.RePPL.Ch.Syntax.Binding.Substitution.comp_lift_single {source target : Core.Ctx}
    {bound : Type.Ty} (rest : Substitution source target) (value : Core.Val target bound) :
    @Substitution.comp (bound :: source) (bound :: target) target (Substitution.lift rest)
        (Substitution.single value) =
      @Substitution.push source target bound rest value := by
  funext ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar => exact Core.Phrase.subst_single_rename (rest boundVar) value

/-! ### The qed laws

Each equation below holds by reduction. `renameIdentity` is `rename_id`. The
qed lookup lemmas `Var.getMap`, `Var.getIdentity`, and `Var.getSubstitutionId`
concern environment-valued renamings. Function-valued renamings make them
definitional, and `instantiate_tail` shows it.
-/

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.weaken_ret {context : Core.Ctx}
    {result : Type.Ty} (bound : Type.Ty) (value : Core.Val context result) :
    (Core.Code.ret value).weaken bound = Core.Code.ret (value.weaken bound) :=
  rfl

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.instantiate_head {context : Core.Ctx}
    {bound : Type.Ty} (replacement : Core.Val context bound) :
    (Core.Val.var (.head (context := context) (ty := bound))).instantiate replacement =
      replacement :=
  rfl

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.instantiate_tail {context : Core.Ctx}
    {bound result : Type.Ty} (boundVar : Core.Var context result)
    (replacement : Core.Val context bound) :
    (Core.Val.var (.tail (other := bound) boundVar)).instantiate replacement =
      Core.Val.var boundVar :=
  rfl

/-! ### Evaluation under `Pure` evidence -/

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.admitted_rename {source : Core.Ctx}
    {judgment : Core.Judgment} (phrase : Core.Phrase source judgment) {target : Core.Ctx}
    (contextMap : Renaming source target) :
    (phrase.rename contextMap).admitted = phrase.admitted := by
  induction phrase generalizing target <;> simp_all only [phrase_walk, Core.Phrase.admitted]

/-- Renaming moves variables and keeps every row, so it preserves exactness. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.exact_rename {source : Core.Ctx}
    {judgment : Core.Judgment} (phrase : Core.Phrase source judgment) {target : Core.Ctx}
    (contextMap : Renaming source target) : (phrase.rename contextMap).exact = phrase.exact := by
  induction phrase generalizing target <;> simp_all only [phrase_walk, Core.Phrase.exact]

/-- Renaming moves variables and creates no node, so it preserves the node
count a program's size reports. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.size_rename {source : Core.Ctx}
    {judgment : Core.Judgment} (phrase : Core.Phrase source judgment) {target : Core.Ctx}
    (contextMap : Renaming source target) : (phrase.rename contextMap).size = phrase.size := by
  induction phrase generalizing target <;> simp_all only [phrase_walk, Core.Phrase.size]

/-- Renaming preserves evaluation through the corresponding environment map. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.eval_rename (base : Core.Base)
    {source : Core.Ctx} {judgment : Core.Judgment} (phrase : Core.Phrase source judgment)
    {target : Core.Ctx} (contextMap : Renaming source target)
    (pure : Core.Pure (phrase.rename contextMap)) :
    (phrase.rename contextMap).eval base pure =
      Core.JDen.comap base (contextMap.eval base)
        (phrase.eval base ((phrase.admitted_rename contextMap).symm.trans pure)) := by
  induction phrase generalizing target with
  | var boundVar =>
      funext environment
      simp [phrase_walk, phrase_eval, Core.JDen.comap, Renaming.eval]
  | thunk => nomatch pure
  | unary _ child childIH | reduce _ _ child childIH =>
      simp only [phrase_walk, phrase_eval, Core.JDen.comap, childIH contextMap pure]
  | tabulate body bodyIH =>
      simp only [phrase_walk, phrase_eval, Core.JDen.comap, bodyIH contextMap.lift pure]
      rfl
  | _ => simp_all [phrase_walk, phrase_eval, Core.JDen.comap]

end Phrase

/-- A substitution admits when its image at every total type is admitted, as a
variable of that type is. Substituting it keeps a phrase admitted. -/
def Substitution.Admits {source target : Core.Ctx} (substitution : Substitution source target) :
    Prop :=
  ∀ {ty : Type.Ty} (boundVar : Core.Var source ty),
    ty.total = true → (substitution boundVar).admitted = true

theorem Substitution.Admits.lift {source target : Core.Ctx} {bound : Type.Ty}
    {substitution : Substitution source target} (admits : Substitution.Admits substitution) :
    Substitution.Admits (Substitution.lift (bound := bound) substitution) := by
  intro ty boundVar total
  cases boundVar with
  | head => simpa only [Substitution.lift, Core.Phrase.admitted] using total
  | tail boundVar =>
      simp only [Substitution.lift, Core.Phrase.weaken, Core.Phrase.admitted_rename]
      exact admits boundVar total

/-- Substitution keeps a phrase admitted when the substitution admits. -/
theorem _root_.RePPL.Ch.Syntax.Core.Phrase.admitted_subst {source : Core.Ctx}
    {judgment : Core.Judgment} (phrase : Core.Phrase source judgment) :
    ∀ {target : Core.Ctx} {substitution : Substitution source target},
      Substitution.Admits substitution →
        phrase.admitted = true →
        (phrase.subst substitution).admitted = true := by
  induction phrase with
  | var boundVar => intro _ _ admits admitted; exact admits boundVar admitted
  | _ =>
      intro _ _ admits admitted
      simp_all only [phrase_walk, Core.Phrase.admitted, Bool.and_eq_true, Substitution.Admits.lift,
        and_self]

theorem Substitution.Admits.comp {source middle target : Core.Ctx}
    {first : Substitution source middle} {second : Substitution middle target}
    (firstAdmits : Substitution.Admits first) (secondAdmits : Substitution.Admits second) :
    Substitution.Admits (Substitution.comp first second) :=
  fun boundVar total => Core.Phrase.admitted_subst _ secondAdmits (firstAdmits boundVar total)

theorem Substitution.Admits.single {context : Core.Ctx} {bound : Type.Ty}
    {replacement : Core.Val context bound}
    (admitted : bound.total = true → replacement.admitted = true) :
    Substitution.Admits (Substitution.single replacement) := by
  intro ty boundVar total
  cases boundVar with
  | head => exact admitted total
  | tail => exact total

/-- A substitution agrees with a source environment at a target environment
when every pure substituted value evaluates to the matching lookup. Impure
values carry no obligation: a variable is pure only at a total type. -/
def Substitution.Agrees (base : Core.Base) {source target : Core.Ctx}
    (substitution : Substitution source target) (sourceEnvironment : Core.Env base source)
    (targetEnvironment : Core.Env base target) : Prop :=
  ∀ {ty : Type.Ty} (boundVar : Core.Var source ty) (pure : Core.Pure (substitution boundVar)),
    (substitution boundVar).eval base pure targetEnvironment = boundVar.get base sourceEnvironment

@[trust_claim] theorem Substitution.Agrees.lift (base : Core.Base) {source target : Core.Ctx}
    {bound : Type.Ty} {substitution : Substitution source target}
    {sourceEnvironment : Core.Env base source} {targetEnvironment : Core.Env base target}
    (agrees : substitution.Agrees base sourceEnvironment targetEnvironment)
    (value : bound.denote base) :
    Substitution.Agrees base (Substitution.lift (bound := bound) substitution)
      (value, sourceEnvironment) (value, targetEnvironment) := by
  intro ty boundVar pure
  cases boundVar with
  | head =>
      exact (by intro _; simp only [phrase_eval, Core.Var.get] :
          ∀ evidence : Core.Pure (Core.Val.var .head : Core.Val (bound :: target) bound),
            Core.Phrase.eval base (Core.Val.var .head) evidence (value, targetEnvironment) = value)
        pure
  | tail boundVar =>
      have tail : Renaming.eval base (Renaming.weaken bound) (value, targetEnvironment) =
          targetEnvironment := Renaming.eval_tail base value targetEnvironment
      have renamed := congrFun
        (Core.Phrase.eval_rename base (substitution boundVar) (Renaming.weaken bound) pure)
        (value, targetEnvironment)
      simp only [Core.JDen.comap, tail] at renamed
      exact renamed.trans (agrees boundVar _)

namespace Phrase

/-- Hygienic substitution commutes with pure evaluation for every judgment and
base interpretation. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.eval_subst (base : Core.Base) :
    ∀ {source : Core.Ctx} {judgment : Core.Judgment} (phrase : Core.Phrase source judgment)
      {target : Core.Ctx} (substitution : Substitution source target)
      (sourceEnvironment : Core.Env base source) (targetEnvironment : Core.Env base target),
      substitution.Agrees base sourceEnvironment targetEnvironment →
        ∀ (pure : Core.Pure phrase) (substitutedPure : Core.Pure (phrase.subst substitution)),
          Core.JDen.Agree base judgment ((phrase.subst substitution).eval base substitutedPure)
            targetEnvironment (phrase.eval base pure) sourceEnvironment := by
  intro source judgment phrase
  induction phrase with
  | var boundVar =>
      intro _ substitution _ _ agrees _ _
      simp only [Core.JDen.Agree, phrase_walk, phrase_eval]
      exact agrees boundVar _
  | valueSumCases scrutinee left right scrutineeIH leftIH rightIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure substitutedPure
      have scrutineeAgrees := scrutineeIH substitution sourceEnvironment targetEnvironment agrees
        (Core.Pure.left pure) (Core.Pure.left substitutedPure)
      simp only [Core.JDen.Agree] at scrutineeAgrees ⊢
      simp only [phrase_walk, phrase_eval]
      rw [scrutineeAgrees]
      cases scrutinee.eval base (Core.Pure.left pure) sourceEnvironment with
      | inl value => exact leftIH substitution.lift _ _ (agrees.lift base value) _ _
      | inr value => exact rightIH substitution.lift _ _ (agrees.lift base value) _ _
  | lam body bodyIH =>
      intro _ substitution _ _ agrees _ _
      simp only [Core.JDen.Agree, phrase_walk, phrase_eval]
      funext value
      exact bodyIH substitution.lift _ _ (agrees.lift base _) _ _
  | ite condition left right conditionIH leftIH rightIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure substitutedPure
      have conditionAgrees := conditionIH substitution sourceEnvironment targetEnvironment agrees
        (Core.Pure.left pure) (Core.Pure.left substitutedPure)
      simp only [Core.JDen.Agree] at conditionAgrees ⊢
      simp only [phrase_walk, phrase_eval]
      rw [conditionAgrees]
      cases condition.eval base (Core.Pure.left pure) sourceEnvironment with
      | true => exact leftIH substitution _ _ agrees _ _
      | false => exact rightIH substitution _ _ agrees _ _
  | tabulate body bodyIH =>
      intro _ substitution _ _ agrees _ _
      simp only [Core.JDen.Agree, phrase_walk, phrase_eval]
      funext index
      exact bodyIH substitution.lift _ _ (agrees.lift base (bound := .index _) index) _ _
  | thunk =>
      intro _ _ _ _ _ pure
      nomatch pure
  | ret
  | prim
  | lift
  | bind
  | score
  | sumCases
  | superpose
  | mem
  | memRec
  | vmap
  | force
  | promote
  | fail
  | fix
  | rankFix
  | foldM
  | normalizeTotal =>
      intros
      trivial
  | atomEq left right leftIH rightIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure _
      simp only [Core.JDen.Agree] at leftIH rightIH ⊢
      simp only [phrase_walk, phrase_eval,
        leftIH substitution sourceEnvironment targetEnvironment agrees (Core.Pure.left pure),
        rightIH substitution sourceEnvironment targetEnvironment agrees (Core.Pure.right pure)]
  | indexEq left right leftIH rightIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure _
      simp only [Core.JDen.Agree] at leftIH rightIH ⊢
      simp only [phrase_walk, phrase_eval,
        leftIH substitution sourceEnvironment targetEnvironment agrees (Core.Pure.left pure),
        rightIH substitution sourceEnvironment targetEnvironment agrees (Core.Pure.right pure)]
  | indexArith op left right leftIH rightIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure _
      simp only [Core.JDen.Agree] at leftIH rightIH ⊢
      simp only [phrase_walk, phrase_eval,
        leftIH substitution sourceEnvironment targetEnvironment agrees (Core.Pure.left pure),
        rightIH substitution sourceEnvironment targetEnvironment agrees (Core.Pure.right pure)]
  | pair left right leftIH rightIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure _
      simp only [Core.JDen.Agree] at leftIH rightIH ⊢
      simp only [phrase_walk, phrase_eval,
        leftIH substitution sourceEnvironment targetEnvironment agrees (Core.Pure.left pure),
        rightIH substitution sourceEnvironment targetEnvironment agrees (Core.Pure.right pure)]
  | projectFirst child childIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure _
      simp only [Core.JDen.Agree] at childIH ⊢
      simp only [phrase_walk, phrase_eval,
        childIH substitution sourceEnvironment targetEnvironment agrees
          (Core.Pure.right (Core.Pure.right pure))]
  | projectSecond child childIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure _
      simp only [Core.JDen.Agree] at childIH ⊢
      simp only [phrase_walk, phrase_eval,
        childIH substitution sourceEnvironment targetEnvironment agrees
          (Core.Pure.right (Core.Pure.right pure))]
  | inl child childIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure _
      simp only [Core.JDen.Agree] at childIH ⊢
      simp only [phrase_walk, phrase_eval,
        childIH substitution sourceEnvironment targetEnvironment agrees
          (Core.Pure.right (Core.Pure.right pure))]
  | inr child childIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure _
      simp only [Core.JDen.Agree] at childIH ⊢
      simp only [phrase_walk, phrase_eval,
        childIH substitution sourceEnvironment targetEnvironment agrees
          (Core.Pure.right (Core.Pure.right pure))]
  | fold function argument _ functionIH argumentIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure _
      simp only [Core.JDen.Agree] at functionIH argumentIH ⊢
      simp only [Core.Phrase.subst, phrase_eval,
        functionIH substitution sourceEnvironment targetEnvironment agrees (Core.Pure.left (Core.Pure.right pure)),
        argumentIH substitution sourceEnvironment targetEnvironment agrees (Core.Pure.right (Core.Pure.right pure))]
  | app function argument functionIH argumentIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure _
      simp only [Core.JDen.Agree] at functionIH argumentIH ⊢
      simp only [phrase_walk, phrase_eval,
        functionIH substitution sourceEnvironment targetEnvironment agrees (Core.Pure.left pure),
        argumentIH substitution sourceEnvironment targetEnvironment agrees (Core.Pure.right pure)]
  | binary _ left right leftIH rightIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure _
      simp only [Core.JDen.Agree] at leftIH rightIH ⊢
      simp only [phrase_walk, phrase_eval,
        leftIH substitution sourceEnvironment targetEnvironment agrees (Core.Pure.left pure),
        rightIH substitution sourceEnvironment targetEnvironment agrees (Core.Pure.right pure)]
  | unary _ child childIH | reduce _ _ child childIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure substitutedPure
      simp only [Core.JDen.Agree] at childIH ⊢
      simp only [phrase_walk, phrase_eval,
        childIH substitution sourceEnvironment targetEnvironment agrees pure substitutedPure]
  | roll child childIH | unroll child _ childIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure _
      simp only [Core.JDen.Agree] at childIH ⊢
      simp only [Core.Phrase.subst, phrase_eval,
        childIH substitution sourceEnvironment targetEnvironment agrees (Core.Pure.right pure)]
  | tensorIndex tensor index tensorIH indexIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure _
      simp only [Core.JDen.Agree] at tensorIH indexIH ⊢
      simp only [phrase_walk, phrase_eval,
        tensorIH substitution sourceEnvironment targetEnvironment agrees (Core.Pure.left pure),
        indexIH substitution sourceEnvironment targetEnvironment agrees (Core.Pure.right pure)]
  | dotGeneral _ _ _ lhs rhs lhsIH rhsIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure _
      simp only [Core.JDen.Agree] at lhsIH rhsIH ⊢
      simp only [phrase_walk, phrase_eval,
        lhsIH substitution sourceEnvironment targetEnvironment agrees (Core.Pure.left pure),
        rhsIH substitution sourceEnvironment targetEnvironment agrees (Core.Pure.right pure)]
  | scatterAdd _ baseTensor indices updates baseIH indicesIH updatesIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure _
      simp only [Core.JDen.Agree] at baseIH indicesIH updatesIH ⊢
      simp only [phrase_walk, phrase_eval,
        baseIH substitution sourceEnvironment targetEnvironment agrees (Core.Pure.left pure),
        indicesIH substitution sourceEnvironment targetEnvironment agrees
          (Core.Pure.left (Core.Pure.right pure)),
        updatesIH substitution sourceEnvironment targetEnvironment agrees
          (Core.Pure.right (Core.Pure.right pure))]
  | argsCons first rest firstIH restIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure _
      simp only [Core.JDen.Agree] at firstIH restIH ⊢
      simp only [phrase_walk, phrase_eval,
        firstIH substitution sourceEnvironment targetEnvironment agrees (Core.Pure.left pure),
        restIH substitution sourceEnvironment targetEnvironment agrees (Core.Pure.right pure)]
  | unit | literal | nullary | argsNil =>
      intros
      simp only [Core.JDen.Agree, phrase_walk, phrase_eval]

/-- Single substitution realizes beta reduction without capturing free values. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.eval_beta (base : Core.Base)
    {context : Core.Ctx} {argument result : Type.Ty} (body : Core.Val (argument :: context) result)
    (value : Core.Val context argument) (environment : Core.Env base context)
    (pure : Core.Pure (Core.Val.app (Core.Val.lam body) value))
    (instantiatedPure : Core.Pure (body.instantiate value)) :
    (body.instantiate value).eval base instantiatedPure environment =
      (Core.Val.app (Core.Val.lam body) value).eval base pure environment := by
  have agrees : Substitution.Agrees base (Substitution.single value)
      (value.eval base (Core.Pure.right pure) environment, environment) environment := by
    intro ty boundVar _
    cases boundVar with
    | head => rfl
    | tail boundVar =>
        exact (by intro _; simp only [phrase_eval] : ∀ evidence : Core.Pure (Core.Val.var boundVar),
            Core.Phrase.eval base (Core.Val.var boundVar) evidence environment =
              boundVar.get base environment)
          _
  have substituted := Core.Phrase.eval_subst base body (Substitution.single value) _ environment
    agrees (Core.Pure.right (Core.Pure.right (Core.Pure.left pure))) instantiatedPure
  simp only [Core.JDen.Agree] at substituted
  show Core.Phrase.eval base (Core.Phrase.subst body (Substitution.single value)) instantiatedPure
      environment = _
  rw [substituted]
  simp only [phrase_eval]

end Phrase

namespace Substitution

/-- Evaluate every substituted value to produce the source environment. The
images must be pure, and a variable is pure only at a total type. `Agrees`
states the same fact relationally in every context. -/
def eval (base : Core.Base) {source target : Core.Ctx} (substitution : Substitution source target)
    (images : ∀ {ty : Type.Ty} (boundVar : Core.Var source ty), Core.Pure (substitution boundVar))
    (environment : Core.Env base target) : Core.Env base source :=
  Core.Env.tabulate base
    (fun boundVar => (substitution boundVar).eval base (images boundVar) environment)

/-- The functional evaluation is one environment the relational form accepts. -/
theorem agrees_eval (base : Core.Base) {source target : Core.Ctx}
    (substitution : Substitution source target)
    (images : ∀ {ty : Type.Ty} (boundVar : Core.Var source ty), Core.Pure (substitution boundVar))
    (environment : Core.Env base target) :
    substitution.Agrees base (substitution.eval base images environment) environment := by
  intro ty boundVar pure
  simp only [eval, Core.Var.get_tabulate]

@[simp, trust_claim]
theorem eval_lift (base : Core.Base) {source target : Core.Ctx} {bound : Type.Ty}
    (substitution : Substitution source target)
    (images : ∀ {ty : Type.Ty} (boundVar : Core.Var source ty), Core.Pure (substitution boundVar))
    (liftedImages : ∀ {ty : Type.Ty} (boundVar : Core.Var (bound :: source) ty),
      Core.Pure (substitution.lift boundVar))
    (value : bound.denote base) (environment : Core.Env base target) :
    eval base substitution.lift liftedImages (value, environment) =
      (value, substitution.eval base images environment) := by
  apply Core.Env.ext
  intro ty boundVar
  simp only [eval, Core.Var.get_tabulate]
  exact Agrees.lift base (agrees_eval base substitution images environment) value boundVar _

@[simp, trust_claim]
theorem eval_single (base : Core.Base) {context : Core.Ctx} {bound : Type.Ty}
    (value : Core.Val context bound) (pure : Core.Pure value)
    (images : ∀ {ty : Type.Ty} (boundVar : Core.Var (bound :: context) ty),
      Core.Pure (single value boundVar))
    (environment : Core.Env base context) :
    eval base (single value) images environment =
      (value.eval base pure environment, environment) := by
  apply Core.Env.ext
  intro ty boundVar
  simp only [eval, Core.Var.get_tabulate]
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      exact (by intro _; simp only [phrase_eval] : ∀ evidence : Core.Pure (Core.Val.var boundVar),
          Core.Phrase.eval base (Core.Val.var boundVar) evidence environment =
            boundVar.get base environment)
        _

@[simp, trust_claim]
theorem eval_id (base : Core.Base) {context : Core.Ctx}
    (images : ∀ {ty : Type.Ty} (boundVar : Core.Var context ty), Core.Pure (Core.Val.var boundVar))
    (environment : Core.Env base context) : eval base id images environment = environment := by
  apply Core.Env.ext
  intro ty boundVar
  simp only [eval, Core.Var.get_tabulate, Substitution.id, phrase_eval]

@[trust_claim] theorem eval_comp (base : Core.Base) {source middle target : Core.Ctx}
    (first : Substitution source middle) (second : Substitution middle target)
    (firstImages : ∀ {ty : Type.Ty} (boundVar : Core.Var source ty), Core.Pure (first boundVar))
    (secondImages : ∀ {ty : Type.Ty} (boundVar : Core.Var middle ty), Core.Pure (second boundVar))
    (images : ∀ {ty : Type.Ty} (boundVar : Core.Var source ty),
      Core.Pure (first.comp second boundVar))
    (environment : Core.Env base target) :
    eval base (first.comp second) images environment =
      first.eval base firstImages (second.eval base secondImages environment) := by
  apply Core.Env.ext
  intro ty boundVar
  simp only [eval, Core.Var.get_tabulate]
  exact Core.Phrase.eval_subst base (first boundVar) second _ environment
    (agrees_eval base second secondImages environment) (firstImages boundVar) (images boundVar)

/-- A call's substitution followed by another is a call at the substituted
argument, whose earlier parameters are followed the same way. -/
@[trust_claim] theorem call_form_comp {source middle target : Core.Ctx} {bound : Type.Ty}
    (rest : Substitution source middle) (argument : Core.Val middle bound)
    (after : Substitution middle target) :
    @Substitution.comp (bound :: source) middle target
        (Substitution.comp (Substitution.lift rest) (Substitution.single argument)) after =
      @Substitution.comp (bound :: source) (bound :: target) target
        (Substitution.lift (Substitution.comp rest after))
        (Substitution.single (argument.subst after)) := by
  funext ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      have kept := Core.Phrase.subst_single_rename (rest boundVar) argument
      have moved :=
        Core.Phrase.subst_single_rename ((rest boundVar).subst after) (argument.subst after)
      exact (congrArg (fun phrase => Core.Phrase.subst phrase after) kept).trans moved.symm

end Substitution

namespace Phrase

/-- An inserted free Boolean survives an inner binder with the same type. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.subst_preserves_outer_reference
    (base : Core.Base) (outer inner : Bool) :
    ((Core.Val.lam (.var (.tail .head)) : Core.Val [.bool, .bool] (.arrow .bool .bool)).instantiate
          (.var .head)).eval
        base rfl (outer, ()) inner = outer :=
  (by intro _; simp only [phrase_eval, Core.Var.get] :
      ∀ evidence : Core.Pure (Core.Val.lam (.var (.tail .head)) : Core.Val [.bool] (.arrow .bool .bool)),
        (Core.Val.lam (.var (.tail .head)) : Core.Val [.bool] (.arrow .bool .bool)).eval base
            evidence (outer, ()) inner = outer)
    rfl

/-- Omitting the lift captures a variable and changes an observable Boolean. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.subst_capture_counterexample
    (base : Core.Base) :
    ((Core.Val.lam (.var (.tail .head)) : Core.Val [.bool, .bool] (.arrow .bool .bool)).instantiate
          (.var .head)).eval
        base rfl (true, ()) false ≠
      (Core.Val.lam (.var .head) : Core.Val [.bool] (.arrow .bool .bool)).eval base rfl (true, ())
        false := by
  have bound :
      ∀ evidence : Core.Pure (Core.Val.lam (.var .head) : Core.Val [.bool] (.arrow .bool .bool)),
          (Core.Val.lam (.var .head) : Core.Val [.bool] (.arrow .bool .bool)).eval base evidence
              (true, ()) false = false := by
    intro _
    simp only [phrase_eval, Core.Var.get]
  rw [Core.Phrase.subst_preserves_outer_reference, bound rfl]
  exact fun same => Bool.false_ne_true same.symm

end Phrase

namespace Phrase

variable {context : Core.Ctx} {base : Core.Base}

/-- A weakened phrase reads past its unused binder. -/
theorem _root_.RePPL.Ch.Syntax.Core.Phrase.weaken_read {current : Core.Ctx} {a result : Type.Ty}
    {value : Core.Val current result} (pure : Core.Pure (value.weaken a)) (head : a.denote base)
    (input : Core.Env base current) :
    (value.weaken a).eval base pure (head, input) =
      value.eval base ((Core.Phrase.admitted_rename value (Renaming.weaken a)).symm.trans pure)
        input := by
  refine (congrFun (Core.Phrase.eval_rename base value (Renaming.weaken a) pure)
      (head, input)).trans
    ?_
  simp only [Core.JDen.comap, Renaming.eval_weaken]

theorem _root_.RePPL.Ch.Syntax.Core.Phrase.weaken_eval {a : Type.Ty} {result : Type.Ty}
    {value : Core.Val context result} (valueP : Core.Pure value) (pure : Core.Pure (value.weaken a))
    (head : a.denote base) (ρ : Core.Env base context) :
    (value.weaken a).eval base pure (head, ρ) = value.eval base valueP ρ :=
  Core.Phrase.weaken_read pure head ρ

/-- A phrase read through an equal one. -/
theorem _root_.RePPL.Ch.Syntax.Core.Phrase.eval_read {current : Core.Ctx} {result : Type.Ty}
    {left right : Core.Val current result} (same : left = right) (leftP : Core.Pure left)
    (input : Core.Env base current) :
    left.eval base leftP input = right.eval base (same ▸ leftP) input := by
  subst same
  rfl

end Phrase

namespace Phrase

/-- Renaming commutes with evaluation through the corresponding environment map. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.evalV_rename (base : Core.Base)
    {source : Core.Ctx} {judgment : Core.Judgment} (phrase : Core.Phrase source judgment)
    {target : Core.Ctx} (contextMap : Renaming source target) :
    (phrase.rename contextMap).evalV base =
      Core.JDen.comap base (contextMap.eval base) (phrase.evalV base) := by
  induction phrase generalizing target with
  | var boundVar =>
      funext environment
      simp [phrase_walk, phrase_eval, Core.JDen.comap, Renaming.eval]
  | unary _ child childIH | reduce _ _ child childIH =>
      simp only [phrase_walk, phrase_eval, Core.JDen.comap, childIH contextMap]
  | tabulate body bodyIH =>
      simp only [phrase_walk, phrase_eval, Core.JDen.comap, bodyIH contextMap.lift]
      rfl
  | _ => simp_all [phrase_walk, phrase_eval, Core.JDen.comap]

end Phrase

namespace Substitution

/-- Evaluate every substituted value to produce the source environment. -/
def evalV (base : Core.Base) {source target : Core.Ctx} (substitution : Substitution source target)
    (environment : Core.Env base target) : Core.Env base source :=
  Core.Env.tabulate base (fun boundVar => (substitution boundVar).evalV base environment)

@[trust_claim] theorem eval_eq_evalV (base : Core.Base) {source target : Core.Ctx}
    (substitution : Substitution source target)
    (images : ∀ {ty : Type.Ty} (boundVar : Core.Var source ty), Core.Pure (substitution boundVar)) :
    substitution.eval base images = substitution.evalV base := by
  funext environment
  simp only [eval, evalV, Core.Phrase.eval_eq_evalV]

@[simp, trust_claim]
theorem evalV_lift (base : Core.Base) {source target : Core.Ctx} {bound : Type.Ty}
    (substitution : Substitution source target) (value : bound.denote base)
    (environment : Core.Env base target) :
    evalV base (substitution.lift (bound := bound)) (value, environment) =
      (value, substitution.evalV base environment) := by
  apply Core.Env.ext
  intro ty boundVar
  simp only [evalV, Core.Var.get_tabulate]
  cases boundVar with
  | head => simp only [lift, phrase_eval, Core.Var.get]
  | tail boundVar =>
      simp only [Core.Var.get, Core.Var.get_tabulate]
      exact (congrFun
          (Core.Phrase.evalV_rename base (substitution boundVar) (Renaming.weaken bound))
          (value, environment)).trans
        (by simp only [Core.JDen.comap, Renaming.eval_weaken])

end Substitution

namespace Phrase

/-- Substitution commutes with evaluation through the substitution's environment
map, for every judgment and base interpretation. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.evalV_subst (base : Core.Base)
    {source : Core.Ctx} {judgment : Core.Judgment} (phrase : Core.Phrase source judgment)
    {target : Core.Ctx} (substitution : Substitution source target) :
    (phrase.subst substitution).evalV base =
      Core.JDen.comap base (substitution.evalV base) (phrase.evalV base) := by
  induction phrase generalizing target with
  | var boundVar =>
      funext environment
      simp only [phrase_walk, phrase_eval, Core.JDen.comap, Substitution.evalV,
        Core.Var.get_tabulate]
  | valueSumCases scrutinee left right scrutineeIH leftIH rightIH =>
      funext environment
      simp only [phrase_walk, phrase_eval, Core.JDen.comap, scrutineeIH]
      cases scrutinee.evalV base (substitution.evalV base environment) with
      | inl value => simp only [leftIH, Core.JDen.comap, Substitution.evalV_lift]
      | inr value => simp only [rightIH, Core.JDen.comap, Substitution.evalV_lift]
  | ite condition left right conditionIH leftIH rightIH =>
      funext environment
      simp only [phrase_walk, phrase_eval, Core.JDen.comap, conditionIH]
      cases condition.evalV base (substitution.evalV base environment) with
      | true => simp only [leftIH, Core.JDen.comap]
      | false => simp only [rightIH, Core.JDen.comap]
  | lam body bodyIH =>
      funext environment argument
      simp only [phrase_walk, phrase_eval, Core.JDen.comap, bodyIH, Substitution.evalV_lift]
  | tabulate body bodyIH =>
      funext environment index
      simp only [phrase_walk, phrase_eval, Core.JDen.comap, bodyIH, Substitution.evalV_lift]
  | unary _ child childIH | reduce _ _ child childIH =>
      simp only [phrase_walk, phrase_eval, Core.JDen.comap, childIH substitution]
  | _ => simp_all [phrase_walk, phrase_eval, Core.JDen.comap]

end Phrase

end RePPL.Ch.Syntax.Binding
