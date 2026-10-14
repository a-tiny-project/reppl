import RePPL.Ch.Renaming
import Trust.Claim

/-! Substitution preserves pure evaluation for every base interpretation.
Measure substitution laws here concern syntax. The partial finite recognizer
does not provide a general semantic substitution theorem.
-/

set_option autoImplicit false

namespace RePPL.Ch

namespace Renaming

/-- The identity map on typed variables. -/
def id {context : Ctx} : Renaming context context := fun boundVar => boundVar

/-- Compose context maps in the order that they act on syntax. -/
def comp {source middle target : Ctx}
    (first : Renaming source middle) (second : Renaming middle target) :
    Renaming source target := fun boundVar => second (first boundVar)

@[simp, trust_claim]
theorem lift_id {context : Ctx} {bound : Ty} :
    @lift context context bound id = @id (bound :: context) := by
  funext ty boundVar
  cases boundVar <;> rfl

@[simp, trust_claim]
theorem lift_comp {source middle target : Ctx} {bound : Ty}
    (first : Renaming source middle) (second : Renaming middle target) :
    @lift source target bound (comp first second) =
      @comp (bound :: source) (bound :: middle) (bound :: target) first.lift second.lift := by
  funext ty boundVar
  cases boundVar <;> rfl

end Renaming

namespace Env

/-- Assemble an environment from a value for every typed variable. -/
def tabulate (base : Base) :
    {context : Ctx} → ({ty : Ty} → Var context ty → ty.denote base) → Env base context
  | [], _ => ()
  | _ :: _, values => (values .head, tabulate base (fun boundVar => values (.tail boundVar)))

/-- Typed lookup determines an environment. -/
@[trust_claim] theorem ext (base : Base) {context : Ctx} (left right : Env base context)
    (same : ∀ {ty : Ty} (boundVar : Var context ty),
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
theorem Var.get_tabulate (base : Base) {context : Ctx} {ty : Ty}
    (boundVar : Var context ty) (values : {result : Ty} → Var context result → result.denote base) :
    boundVar.get base (Env.tabulate base values) = values boundVar := by
  induction boundVar <;> simp_all [Var.get, Env.tabulate]

namespace Renaming

/-- Pull an environment back along a typed context map. -/
def eval (base : Base) {source target : Ctx} (contextMap : Renaming source target)
    (environment : Env base target) : Env base source :=
  Env.tabulate base (fun boundVar => (contextMap boundVar).get base environment)

@[simp, trust_claim]
theorem eval_lift (base : Base) {source target : Ctx} {bound : Ty}
    (contextMap : Renaming source target) (value : bound.denote base)
    (environment : Env base target) :
    eval base contextMap.lift (value, environment) = (value, contextMap.eval base environment) := by
  apply Env.ext
  intro ty boundVar
  simp only [eval, Var.get_tabulate]
  cases boundVar <;> simp [Var.get, lift, liftTraversal] <;> rfl

@[simp, trust_claim]
theorem eval_tail (base : Base) {context : Ctx} {bound : Ty}
    (value : bound.denote base) (environment : Env base context) :
    eval base (Var.tail (other := bound)) (value, environment) = environment := by
  apply Env.ext
  intro ty boundVar
  simp [eval, Var.get]

/-- Renaming beneath one new binder reads the environment below it. -/
@[simp, trust_claim]
theorem eval_weaken (base : Base) {context : Ctx} {bound : Ty}
    (value : bound.denote base) (environment : Env base context) :
    eval base (weaken bound) (value, environment) = environment :=
  eval_tail base value environment

/-- A skipped binder is dropped from the environment. -/
@[simp]
theorem eval_skip (base : Base) {source target : Ctx} {bound : Ty}
    (contextMap : Renaming source target) (value : bound.denote base)
    (environment : Env base target) :
    eval base (contextMap.skip bound) (value, environment) = contextMap.eval base environment := by
  apply Env.ext
  intro ty boundVar
  simp [eval, skip, Var.get]

/-- An extended renaming reads its new head at the variable it names. -/
@[simp]
theorem eval_extend (base : Base) {source target : Ctx} {bound : Ty}
    (contextMap : Renaming source target) (boundVar : Var target bound)
    (environment : Env base target) :
    eval base (contextMap.extend boundVar) environment =
      (boundVar.get base environment, contextMap.eval base environment) := by
  apply Env.ext
  intro ty selected
  simp only [eval, Var.get_tabulate]
  cases selected <;> simp [Var.get, extend] <;> rfl

end Renaming

/-! ## The Phrase family

Substitution over `Phrase` ranges over every judgment, so values, argument
tuples, computations, thunks, and the recursive binder of `recur` share one
set of laws.
-/

/-- A simultaneous, intrinsically typed substitution of values for variables. -/
abbrev Substitution (source target : Ctx) := {ty : Ty} → Var source ty → Val target ty

namespace Substitution

/-- Leave each variable free in its original context. -/
def id {context : Ctx} : Substitution context context := fun boundVar => .var boundVar

/-- Regard a typed variable map as a value substitution. -/
def ofRenaming {source target : Ctx} (rename : Renaming source target) :
    Substitution source target := fun boundVar => .var (rename boundVar)

/-- Extend beneath one binder without capturing substituted free variables. -/
def lift {source target : Ctx} {bound : Ty} (substitution : Substitution source target) :
    Substitution (bound :: source) (bound :: target)
  | _, .head => .var .head
  | _, .tail boundVar => (substitution boundVar).weaken bound

/-- Replace the newest variable and leave the enclosing context unchanged. -/
def single {context : Ctx} {bound : Ty} (replacement : Val context bound) :
    Substitution (bound :: context) context
  | _, .head => replacement
  | _, .tail boundVar => .var boundVar

end Substitution

namespace Phrase

/-- Substitute values simultaneously, preserving every binder, judgment, and type. -/
def subst : {source : Ctx} → {judgment : Judgment} → Phrase source judgment →
    {target : Ctx} → Substitution source target → Phrase target judgment
  | _, _, .var boundVar, _, substitution => substitution boundVar
  | _, _, .unit, _, _ => .unit
  | _, _, .bool value, _, _ => .bool value
  | _, _, .atom value, _, _ => .atom value
  | _, _, .atomEq left right, _, substitution =>
      .atomEq (left.subst substitution) (right.subst substitution)
  | _, _, .indexEq left right, _, substitution =>
      .indexEq (left.subst substitution) (right.subst substitution)
  | _, _, .indexArith op left right, _, substitution =>
      .indexArith op (left.subst substitution) (right.subst substitution)
  | _, _, .nat value, _, _ => .nat value
  | _, _, .real value, _, _ => .real value
  | _, _, .nnrat value, _, _ => .nnrat value
  | _, _, .positive value, _, _ => .positive value
  | _, _, .interval value, _, _ => .interval value
  | _, _, .literal form value, _, _ => .literal form value
  | _, _, .pair left right, _, substitution =>
      .pair (left.subst substitution) (right.subst substitution)
  | _, _, .projectFirst child, _, substitution => .projectFirst (child.subst substitution)
  | _, _, .projectSecond child, _, substitution => .projectSecond (child.subst substitution)
  | _, _, .inl child, _, substitution => .inl (child.subst substitution)
  | _, _, .inr child, _, substitution => .inr (child.subst substitution)
  | _, _, .valueSumCases scrutinee left right, _, substitution =>
      .valueSumCases (scrutinee.subst substitution) (left.subst substitution.lift)
        (right.subst substitution.lift)
  | _, _, .lam body, _, substitution => .lam (body.subst substitution.lift)
  | _, _, .app function argument, _, substitution =>
      .app (function.subst substitution) (argument.subst substitution)
  | _, _, .ite condition left right, _, substitution =>
      .ite (condition.subst substitution) (left.subst substitution) (right.subst substitution)
  | _, _, .binary op left right, _, substitution =>
      .binary op (left.subst substitution) (right.subst substitution)
  | _, _, .nullary op, _, _ => .nullary op
  | _, _, .unary op child, _, substitution => .unary op (child.subst substitution)
  | _, _, .reduce op numeric child, _, substitution => .reduce op numeric (child.subst substitution)
  | _, _, .tabulate body, _, substitution => .tabulate (body.subst substitution.lift)
  | _, _, .tensorIndex tensor index, _, substitution =>
      .tensorIndex (tensor.subst substitution) (index.subst substitution)
  | _, _, .listNil, _, _ => .listNil
  | _, _, .listCons head tail, _, substitution =>
      .listCons (head.subst substitution) (tail.subst substitution)
  | _, _, .listView child, _, substitution => .listView (child.subst substitution)
  | _, _, .listFold step initial values, _, substitution =>
      .listFold (step.subst substitution) (initial.subst substitution) (values.subst substitution)
  | _, _, .argsNil, _, _ => .argsNil
  | _, _, .argsCons first rest, _, substitution =>
      .argsCons (first.subst substitution) (rest.subst substitution)
  | _, _, .ret value, _, substitution => .ret (value.subst substitution)
  | _, _, .realFn function argument, _, substitution =>
      .realFn function (argument.subst substitution)
  | _, _, .prim primitive arguments, _, substitution =>
      .prim primitive (arguments.subst substitution)
  | _, _, .lift body, _, substitution => .lift (body.subst substitution)
  | _, _, .bind source body, _, substitution =>
      .bind (source.subst substitution) (body.subst substitution.lift)
  | _, _, .score weight, _, substitution => .score (weight.subst substitution)
  | _, _, .normalize body, _, substitution => .normalize (body.subst substitution)
  | _, _, .sumCases scrutinee left right, _, substitution =>
      .sumCases (scrutinee.subst substitution) (left.subst substitution.lift)
        (right.subst substitution.lift)
  | _, _, .superpose countable body, _, substitution =>
      .superpose countable (body.subst substitution.lift)
  | _, _, .mem key body, _, substitution => .mem key (body.subst substitution.lift)
  | _, _, .vmap values body, _, substitution =>
      .vmap (values.subst substitution) (body.subst substitution.lift)
  | _, _, .thunk body, _, substitution => .thunk (body.subst substitution)
  | _, _, .force value, _, substitution => .force (value.subst substitution)
  | _, _, .recur body, _, substitution => .recur (body.subst substitution.lift)
termination_by structural _ _ phrase => phrase

arm_equations subst

/-- Replace the newest variable of a phrase by a value. -/
def instantiate {context : Ctx} {bound : Ty} {judgment : Judgment}
    (phrase : Phrase (bound :: context) judgment) (replacement : Val context bound) :
    Phrase context judgment :=
  phrase.subst (Substitution.single replacement)

end Phrase

namespace Substitution

/-- Compose substitutions in the order that they act on syntax. -/
def comp {source middle target : Ctx}
    (first : Substitution source middle) (second : Substitution middle target) :
    Substitution source target := fun boundVar => (first boundVar).subst second

/-- Rename all free variables in the substituted values. -/
def rename {source middle target : Ctx} (substitution : Substitution source middle)
    (contextMap : Renaming middle target) : Substitution source target :=
  fun boundVar => (substitution boundVar).rename contextMap

/-- Select substituted values through a typed context renaming. -/
def preRename {source middle target : Ctx} (contextMap : Renaming source middle)
    (substitution : Substitution middle target) : Substitution source target :=
  fun boundVar => substitution (contextMap boundVar)

@[simp, trust_claim]
theorem lift_id {context : Ctx} {bound : Ty} :
    @lift context context bound id = @id (bound :: context) := by
  funext ty boundVar
  cases boundVar <;> rfl

@[simp, trust_claim]
theorem lift_ofRenaming {source target : Ctx} {bound : Ty}
    (rename : Renaming source target) :
    @lift source target bound (ofRenaming rename) =
      @ofRenaming (bound :: source) (bound :: target) rename.lift := by
  funext ty boundVar
  cases boundVar <;> rfl

@[simp, trust_claim]
theorem lift_preRename {source middle target : Ctx} {bound : Ty}
    (contextMap : Renaming source middle) (substitution : Substitution middle target) :
    @lift source target bound (preRename contextMap substitution) =
      @preRename (bound :: source) (bound :: middle) (bound :: target)
        contextMap.lift substitution.lift := by
  funext ty boundVar
  cases boundVar <;> rfl

end Substitution

namespace Phrase

@[simp, trust_claim]
theorem subst_id {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    phrase.subst Substitution.id = phrase := by
  induction phrase <;> simp_all only [subst, Substitution.lift_id] <;> rfl

@[trust_claim] theorem subst_ofRenaming {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment)
    {target : Ctx} (rename : Renaming source target) :
    phrase.subst (Substitution.ofRenaming rename) = phrase.rename rename := by
  induction phrase generalizing target <;>
    simp_all only [subst, Phrase.rename, Substitution.lift_ofRenaming] <;> rfl

@[simp, trust_claim]
theorem rename_id {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    phrase.rename Renaming.id = phrase := by
  rw [← subst_ofRenaming]
  exact phrase.subst_id

@[trust_claim] theorem rename_comp {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment)
    {middle target : Ctx} (first : Renaming source middle) (second : Renaming middle target) :
    (phrase.rename first).rename second = phrase.rename (Renaming.comp first second) := by
  induction phrase generalizing middle target <;>
    simp_all only [Phrase.rename, Renaming.lift_comp] <;> rfl

end Phrase

@[simp, trust_claim]
theorem Substitution.lift_rename {source middle target : Ctx} {bound : Ty}
    (substitution : Substitution source middle) (contextMap : Renaming middle target) :
    @Substitution.lift source target bound (substitution.rename contextMap) =
      @Substitution.rename (bound :: source) (bound :: middle) (bound :: target)
        substitution.lift contextMap.lift := by
  funext ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      simp only [Substitution.lift, Substitution.rename, Phrase.weaken, Phrase.rename_comp]
      rfl

namespace Phrase

@[trust_claim] theorem rename_subst {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment)
    {middle target : Ctx} (substitution : Substitution source middle)
    (contextMap : Renaming middle target) :
    (phrase.subst substitution).rename contextMap =
      phrase.subst (substitution.rename contextMap) := by
  induction phrase generalizing middle target <;>
    simp_all only [subst, Phrase.rename, Substitution.lift_rename] <;> rfl

@[trust_claim] theorem subst_rename {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment)
    {middle target : Ctx} (contextMap : Renaming source middle)
    (substitution : Substitution middle target) :
    (phrase.rename contextMap).subst substitution =
      phrase.subst (Substitution.preRename contextMap substitution) := by
  induction phrase generalizing middle target <;>
    simp_all only [subst, Phrase.rename, Substitution.lift_preRename] <;> rfl

end Phrase

@[simp, trust_claim]
theorem Substitution.lift_comp {source middle target : Ctx} {bound : Ty}
    (first : Substitution source middle) (second : Substitution middle target) :
    @Substitution.lift source target bound (first.comp second) =
      @Substitution.comp (bound :: source) (bound :: middle) (bound :: target)
        first.lift second.lift := by
  funext ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      simp only [Substitution.lift, Substitution.comp, Phrase.weaken, Phrase.rename_subst,
        Phrase.subst_rename]
      rfl

namespace Phrase

@[trust_claim] theorem subst_comp {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment)
    {middle target : Ctx} (first : Substitution source middle)
    (second : Substitution middle target) :
    (phrase.subst first).subst second = phrase.subst (first.comp second) := by
  induction phrase generalizing middle target <;>
    simp_all only [subst, Substitution.lift_comp] <;> rfl

end Phrase

namespace Substitution

@[simp, trust_claim]
theorem id_comp {source target : Ctx} (substitution : Substitution source target) :
    @comp source source target id substitution = @substitution := by
  funext ty boundVar
  rfl

@[simp, trust_claim]
theorem comp_id {source target : Ctx} (substitution : Substitution source target) :
    @comp source target target substitution id = @substitution := by
  funext ty boundVar
  exact (substitution boundVar).subst_id

@[trust_claim] theorem comp_assoc {source first second target : Ctx}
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
theorem subst_single_rename {context : Ctx} {bound : Ty} {judgment : Judgment}
    (phrase : Phrase context judgment) (replacement : Val context bound) :
    (phrase.weaken bound).instantiate replacement = phrase := by
  simp only [instantiate, weaken, subst_rename]
  exact phrase.subst_id

/-! ### The qed laws

Each equation below holds by reduction. `renameIdentity` is `rename_id`. The
qed lookup lemmas `Var.getMap`, `Var.getIdentity`, and `Var.getSubstitutionId`
concern environment-valued renamings. Function-valued renamings make them
definitional, and `instantiate_tail` shows it.
-/

@[trust_claim] theorem rename_ret {context target : Ctx} {ty : Ty}
    (value : Val context ty) (contextMap : Renaming context target) :
    (Code.ret value).rename contextMap = Code.ret (value.rename contextMap) :=
  rfl

@[trust_claim] theorem rename_lam {context target : Ctx} {argument result : Ty}
    (body : Val (argument :: context) result) (contextMap : Renaming context target) :
    (Val.lam body).rename contextMap = Val.lam (body.rename contextMap.lift) :=
  rfl

@[trust_claim] theorem subst_ret {context target : Ctx} {ty : Ty}
    (value : Val context ty) (substitution : Substitution context target) :
    (Code.ret value).subst substitution = Code.ret (value.subst substitution) :=
  rfl

@[trust_claim] theorem subst_bind {context target : Ctx} {first result : Ty} {left right : Grade}
    (source : Code context left first) (body : Code (first :: context) right result)
    (substitution : Substitution context target) :
    (Code.bind source body).subst substitution =
      Code.bind (source.subst substitution) (body.subst substitution.lift) :=
  rfl

@[trust_claim] theorem subst_lam {context target : Ctx} {argument result : Ty}
    (body : Val (argument :: context) result) (substitution : Substitution context target) :
    (Val.lam body).subst substitution = Val.lam (body.subst substitution.lift) :=
  rfl

@[trust_claim] theorem subst_thunk {context target : Ctx} {grade : Grade} {result : Ty}
    (body : Code context grade result) (substitution : Substitution context target) :
    (Val.thunk body).subst substitution = Val.thunk (body.subst substitution) :=
  rfl

@[trust_claim] theorem subst_force {context target : Ctx} {grade : Grade} {result : Ty}
    (value : Val context (.thunk grade result)) (substitution : Substitution context target) :
    (Code.force value).subst substitution = Code.force (value.subst substitution) :=
  rfl

@[trust_claim] theorem subst_rec {context target : Ctx} {grade : Grade} {result : Ty}
    (body : Code (.thunk grade result :: context) grade result)
    (substitution : Substitution context target) :
    (Code.rec body).subst substitution = Code.rec (body.subst substitution.lift) :=
  rfl

@[trust_claim] theorem weaken_ret {context : Ctx} {result : Ty} (bound : Ty) (value : Val context result) :
    (Code.ret value).weaken bound = Code.ret (value.weaken bound) :=
  rfl

@[trust_claim] theorem instantiate_head {context : Ctx} {bound : Ty} (replacement : Val context bound) :
    (Val.var (.head (context := context) (ty := bound))).instantiate replacement =
      replacement :=
  rfl

@[trust_claim] theorem instantiate_tail {context : Ctx} {bound result : Ty}
    (boundVar : Var context result) (replacement : Val context bound) :
    (Val.var (.tail (other := bound) boundVar)).instantiate replacement = Val.var boundVar :=
  rfl

/-! ### Evaluation under `Pure` evidence -/

@[trust_claim] theorem admitted_rename {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment)
    {target : Ctx} (contextMap : Renaming source target) :
    (phrase.rename contextMap).admitted = phrase.admitted := by
  induction phrase generalizing target <;> simp_all only [Phrase.rename, admitted]

/-- Renaming moves variables and keeps every row, so it preserves exactness. -/
@[trust_claim] theorem exact_rename {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment)
    {target : Ctx} (contextMap : Renaming source target) :
    (phrase.rename contextMap).exact = phrase.exact := by
  induction phrase generalizing target <;> simp_all only [Phrase.rename, Phrase.exact]

/-- Renaming moves variables and creates no node, so it preserves the node
count a program's size reports. -/
@[trust_claim] theorem size_rename {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment)
    {target : Ctx} (contextMap : Renaming source target) :
    (phrase.rename contextMap).size = phrase.size := by
  induction phrase generalizing target <;> simp_all only [Phrase.rename, size]

/-- Renaming preserves evaluation through the corresponding environment map. -/
@[trust_claim] theorem eval_rename (base : Base) {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) {target : Ctx} (contextMap : Renaming source target)
    (pure : Pure (phrase.rename contextMap)) :
    (phrase.rename contextMap).eval base pure =
      JDen.comap base (contextMap.eval base)
        (phrase.eval base ((phrase.admitted_rename contextMap).symm.trans pure)) := by
  induction phrase generalizing target with
  | var boundVar =>
      funext environment
      simp [Phrase.rename, Phrase.eval, JDen.comap, Renaming.eval]
  | thunk => nomatch pure
  | unary _ child childIH | reduce _ _ child childIH | listView child childIH =>
      simp only [Phrase.rename, Phrase.eval, JDen.comap, childIH contextMap pure]
  | tabulate body bodyIH =>
      simp only [Phrase.rename, Phrase.eval, JDen.comap, bodyIH contextMap.lift pure]
      rfl
  | _ => simp_all [Phrase.rename, Phrase.eval, JDen.comap]

end Phrase

/-- A substitution admits when its image at every total type is admitted, as a
variable of that type is. Substituting it keeps a phrase admitted. -/
def Substitution.Admits {source target : Ctx} (substitution : Substitution source target) :
    Prop :=
  ∀ {ty : Ty} (boundVar : Var source ty), ty.total = true →
    (substitution boundVar).admitted = true

theorem Substitution.Admits.lift {source target : Ctx} {bound : Ty}
    {substitution : Substitution source target} (admits : Substitution.Admits substitution) :
    Substitution.Admits (Substitution.lift (bound := bound) substitution) := by
  intro ty boundVar total
  cases boundVar with
  | head => simpa only [Substitution.lift, Phrase.admitted] using total
  | tail boundVar =>
      simp only [Substitution.lift, Phrase.weaken, Phrase.admitted_rename]
      exact admits boundVar total

/-- Substitution keeps a phrase admitted when the substitution admits. -/
theorem Phrase.admitted_subst {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) :
    ∀ {target : Ctx} {substitution : Substitution source target},
      Substitution.Admits substitution → phrase.admitted = true →
        (phrase.subst substitution).admitted = true := by
  induction phrase with
  | var boundVar => intro _ _ admits admitted; exact admits boundVar admitted
  | _ =>
      intro _ _ admits admitted
      simp_all only [Phrase.subst, Phrase.admitted, Bool.and_eq_true, Substitution.Admits.lift,
        and_self]

theorem Substitution.Admits.comp {source middle target : Ctx}
    {first : Substitution source middle} {second : Substitution middle target}
    (firstAdmits : Substitution.Admits first) (secondAdmits : Substitution.Admits second) :
    Substitution.Admits (Substitution.comp first second) :=
  fun boundVar total => Phrase.admitted_subst _ secondAdmits (firstAdmits boundVar total)

theorem Substitution.Admits.single {context : Ctx} {bound : Ty} {replacement : Val context bound}
    (admitted : bound.total = true → replacement.admitted = true) :
    Substitution.Admits (Substitution.single replacement) := by
  intro ty boundVar total
  cases boundVar with
  | head => exact admitted total
  | tail => exact total

/-- A substitution agrees with a source environment at a target environment
when every pure substituted value evaluates to the matching lookup. Impure
values carry no obligation: a variable is pure only at a total type. -/
def Substitution.Agrees (base : Base) {source target : Ctx}
    (substitution : Substitution source target) (sourceEnvironment : Env base source)
    (targetEnvironment : Env base target) : Prop :=
  ∀ {ty : Ty} (boundVar : Var source ty) (pure : Pure (substitution boundVar)),
    (substitution boundVar).eval base pure targetEnvironment =
      boundVar.get base sourceEnvironment

@[trust_claim] theorem Substitution.Agrees.lift (base : Base) {source target : Ctx} {bound : Ty}
    {substitution : Substitution source target} {sourceEnvironment : Env base source}
    {targetEnvironment : Env base target}
    (agrees : substitution.Agrees base sourceEnvironment targetEnvironment)
    (value : bound.denote base) :
    Substitution.Agrees base (Substitution.lift (bound := bound) substitution)
      (value, sourceEnvironment) (value, targetEnvironment) := by
  intro ty boundVar pure
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      have tail : Renaming.eval base (Renaming.weaken bound) (value, targetEnvironment) =
          targetEnvironment :=
        Renaming.eval_tail base value targetEnvironment
      have renamed := congrFun
        (Phrase.eval_rename base (substitution boundVar) (Renaming.weaken bound) pure)
        (value, targetEnvironment)
      simp only [JDen.comap, tail] at renamed
      exact renamed.trans (agrees boundVar _)

namespace Phrase

/-- Hygienic substitution commutes with pure evaluation for every judgment and
base interpretation. -/
@[trust_claim] theorem eval_subst (base : Base) :
    ∀ {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment)
      {target : Ctx} (substitution : Substitution source target)
      (sourceEnvironment : Env base source) (targetEnvironment : Env base target),
      substitution.Agrees base sourceEnvironment targetEnvironment →
      ∀ (pure : Pure phrase) (substitutedPure : Pure (phrase.subst substitution)),
      JDen.Agree base judgment ((phrase.subst substitution).eval base substitutedPure)
        targetEnvironment (phrase.eval base pure) sourceEnvironment := by
  intro source judgment phrase
  induction phrase with
  | var boundVar =>
      intro _ substitution _ _ agrees _ substitutedPure
      exact agrees boundVar substitutedPure
  | valueSumCases scrutinee left right scrutineeIH leftIH rightIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure substitutedPure
      have scrutineeAgrees := scrutineeIH substitution sourceEnvironment targetEnvironment
        agrees (Pure.left pure) (Pure.left substitutedPure)
      simp only [JDen.Agree] at scrutineeAgrees ⊢
      simp only [subst, eval]
      rw [scrutineeAgrees]
      split <;> rename_i value selected <;> simp only [selected]
      · exact leftIH substitution.lift _ _ (agrees.lift base value) _ _
      · exact rightIH substitution.lift _ _ (agrees.lift base value) _ _
  | lam body bodyIH =>
      intro _ substitution _ _ agrees _ _
      funext value
      exact bodyIH substitution.lift _ _ (agrees.lift base value) _ _
  | ite condition left right conditionIH leftIH rightIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure substitutedPure
      have conditionAgrees := conditionIH substitution sourceEnvironment targetEnvironment
        agrees (Pure.left pure) (Pure.left substitutedPure)
      simp only [JDen.Agree] at conditionAgrees ⊢
      simp only [subst, eval]
      rw [conditionAgrees]
      split <;> rename_i selected <;> simp only [selected]
      · exact leftIH substitution _ _ agrees _ _
      · exact rightIH substitution _ _ agrees _ _
  | tabulate body bodyIH =>
      intro _ substitution _ _ agrees _ _
      funext index
      exact bodyIH substitution.lift _ _ (agrees.lift base (bound := .index _) index) _ _
  | thunk =>
      intro _ _ _ _ _ pure
      nomatch pure
  | ret | realFn | prim | lift | bind | score | normalize | sumCases | superpose | mem | vmap
    | force | recur =>
      intros
      trivial
  | atomEq left right leftIH rightIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure _
      simp only [JDen.Agree] at leftIH rightIH ⊢
      simp only [subst, eval,
        leftIH substitution sourceEnvironment targetEnvironment agrees (Pure.left pure),
        rightIH substitution sourceEnvironment targetEnvironment agrees (Pure.right pure)]
  | indexEq left right leftIH rightIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure _
      simp only [JDen.Agree] at leftIH rightIH ⊢
      simp only [subst, eval,
        leftIH substitution sourceEnvironment targetEnvironment agrees (Pure.left pure),
        rightIH substitution sourceEnvironment targetEnvironment agrees (Pure.right pure)]
  | indexArith op left right leftIH rightIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure _
      simp only [JDen.Agree] at leftIH rightIH ⊢
      simp only [subst, eval,
        leftIH substitution sourceEnvironment targetEnvironment agrees (Pure.left pure),
        rightIH substitution sourceEnvironment targetEnvironment agrees (Pure.right pure)]
  | pair left right leftIH rightIH | listCons left right leftIH rightIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure _
      simp only [JDen.Agree] at leftIH rightIH ⊢
      simp only [subst, eval,
        leftIH substitution sourceEnvironment targetEnvironment agrees (Pure.left pure),
        rightIH substitution sourceEnvironment targetEnvironment agrees (Pure.right pure)]
  | projectFirst child childIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure _
      simp only [JDen.Agree] at childIH ⊢
      simp only [subst, eval, childIH substitution sourceEnvironment targetEnvironment agrees
        (Pure.right (Pure.right pure))]
  | projectSecond child childIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure _
      simp only [JDen.Agree] at childIH ⊢
      simp only [subst, eval, childIH substitution sourceEnvironment targetEnvironment agrees
        (Pure.right (Pure.right pure))]
  | inl child childIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure _
      simp only [JDen.Agree] at childIH ⊢
      simp only [subst, eval, childIH substitution sourceEnvironment targetEnvironment agrees
        (Pure.right (Pure.right pure))]
  | inr child childIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure _
      simp only [JDen.Agree] at childIH ⊢
      simp only [subst, eval, childIH substitution sourceEnvironment targetEnvironment agrees
        (Pure.right (Pure.right pure))]
  | app function argument functionIH argumentIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure _
      simp only [JDen.Agree] at functionIH argumentIH ⊢
      simp only [subst, eval,
        functionIH substitution sourceEnvironment targetEnvironment agrees (Pure.left pure),
        argumentIH substitution sourceEnvironment targetEnvironment agrees (Pure.right pure)]
  | binary _ left right leftIH rightIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure _
      simp only [JDen.Agree] at leftIH rightIH ⊢
      simp only [subst, eval,
        leftIH substitution sourceEnvironment targetEnvironment agrees (Pure.left pure),
        rightIH substitution sourceEnvironment targetEnvironment agrees (Pure.right pure)]
  | unary _ child childIH | reduce _ _ child childIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure substitutedPure
      simp only [JDen.Agree] at childIH ⊢
      simp only [subst, eval,
        childIH substitution sourceEnvironment targetEnvironment agrees pure substitutedPure]
  | listView child childIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure substitutedPure
      simp only [JDen.Agree] at childIH ⊢
      simp only [subst, eval,
        childIH substitution sourceEnvironment targetEnvironment agrees pure substitutedPure]
  | listFold step initial values stepIH initialIH valuesIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure _
      simp only [JDen.Agree] at stepIH initialIH valuesIH ⊢
      simp only [subst, eval,
        stepIH substitution sourceEnvironment targetEnvironment agrees (Pure.left pure),
        initialIH substitution sourceEnvironment targetEnvironment agrees (Pure.left (Pure.right pure)),
        valuesIH substitution sourceEnvironment targetEnvironment agrees (Pure.right (Pure.right pure))]
  | listNil => intros; rfl
  | tensorIndex tensor index tensorIH indexIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure _
      simp only [JDen.Agree] at tensorIH indexIH ⊢
      simp only [subst, eval,
        tensorIH substitution sourceEnvironment targetEnvironment agrees (Pure.left pure),
        indexIH substitution sourceEnvironment targetEnvironment agrees (Pure.right pure)]
  | argsCons first rest firstIH restIH =>
      intro _ substitution sourceEnvironment targetEnvironment agrees pure _
      simp only [JDen.Agree] at firstIH restIH ⊢
      simp only [subst, eval,
        firstIH substitution sourceEnvironment targetEnvironment agrees (Pure.left pure),
        restIH substitution sourceEnvironment targetEnvironment agrees (Pure.right pure)]
  | unit | bool | atom | nat | real | nnrat | positive | interval | literal | nullary
    | argsNil =>
      intros
      rfl

/-- Single substitution realizes beta reduction without capturing free values. -/
@[trust_claim] theorem eval_beta (base : Base) {context : Ctx} {argument result : Ty}
    (body : Val (argument :: context) result) (value : Val context argument)
    (environment : Env base context) (pure : Pure (Val.app (Val.lam body) value))
    (instantiatedPure : Pure (body.instantiate value)) :
    (body.instantiate value).eval base instantiatedPure environment =
      (Val.app (Val.lam body) value).eval base pure environment := by
  have agrees : Substitution.Agrees base (Substitution.single value)
      (value.eval base (Pure.right pure) environment, environment) environment := by
    intro ty boundVar _
    cases boundVar <;> rfl
  exact eval_subst base body (Substitution.single value) _ environment agrees
    (Pure.right (Pure.right (Pure.left pure))) instantiatedPure

end Phrase

namespace Substitution

/-- Evaluate every substituted value to produce the source environment. The
images must be pure, and a variable is pure only at a total type. `Agrees`
states the same fact relationally in every context. -/
def eval (base : Base) {source target : Ctx} (substitution : Substitution source target)
    (images : ∀ {ty : Ty} (boundVar : Var source ty), Pure (substitution boundVar))
    (environment : Env base target) : Env base source :=
  Env.tabulate base (fun boundVar => (substitution boundVar).eval base (images boundVar) environment)

/-- The functional evaluation is one environment the relational form accepts. -/
theorem agrees_eval (base : Base) {source target : Ctx}
    (substitution : Substitution source target)
    (images : ∀ {ty : Ty} (boundVar : Var source ty), Pure (substitution boundVar))
    (environment : Env base target) :
    substitution.Agrees base (substitution.eval base images environment) environment := by
  intro ty boundVar pure
  simp only [eval, Var.get_tabulate]

@[simp, trust_claim]
theorem eval_lift (base : Base) {source target : Ctx} {bound : Ty}
    (substitution : Substitution source target)
    (images : ∀ {ty : Ty} (boundVar : Var source ty), Pure (substitution boundVar))
    (liftedImages : ∀ {ty : Ty} (boundVar : Var (bound :: source) ty),
      Pure (substitution.lift boundVar))
    (value : bound.denote base) (environment : Env base target) :
    eval base substitution.lift liftedImages (value, environment) =
      (value, substitution.eval base images environment) := by
  apply Env.ext
  intro ty boundVar
  simp only [eval, Var.get_tabulate]
  exact Agrees.lift base (agrees_eval base substitution images environment) value boundVar _

@[simp, trust_claim]
theorem eval_single (base : Base) {context : Ctx} {bound : Ty}
    (value : Val context bound) (pure : Pure value)
    (images : ∀ {ty : Ty} (boundVar : Var (bound :: context) ty),
      Pure (single value boundVar))
    (environment : Env base context) :
    eval base (single value) images environment = (value.eval base pure environment, environment) := by
  apply Env.ext
  intro ty boundVar
  simp only [eval, Var.get_tabulate]
  cases boundVar <;> rfl

@[simp, trust_claim]
theorem eval_id (base : Base) {context : Ctx}
    (images : ∀ {ty : Ty} (boundVar : Var context ty), Pure (Val.var boundVar))
    (environment : Env base context) :
    eval base id images environment = environment := by
  apply Env.ext
  intro ty boundVar
  simp only [eval, Var.get_tabulate]
  rfl

@[trust_claim] theorem eval_comp (base : Base) {source middle target : Ctx}
    (first : Substitution source middle) (second : Substitution middle target)
    (firstImages : ∀ {ty : Ty} (boundVar : Var source ty), Pure (first boundVar))
    (secondImages : ∀ {ty : Ty} (boundVar : Var middle ty), Pure (second boundVar))
    (images : ∀ {ty : Ty} (boundVar : Var source ty), Pure (first.comp second boundVar))
    (environment : Env base target) :
    eval base (first.comp second) images environment =
      first.eval base firstImages (second.eval base secondImages environment) := by
  apply Env.ext
  intro ty boundVar
  simp only [eval, Var.get_tabulate]
  exact Phrase.eval_subst base (first boundVar) second _ environment
    (agrees_eval base second secondImages environment) (firstImages boundVar) (images boundVar)

end Substitution

namespace Phrase

/-- An inserted free Boolean survives an inner binder with the same type. -/
@[trust_claim] theorem subst_preserves_outer_reference (base : Base) (outer inner : Bool) :
    ((Val.lam (.var (.tail .head)) : Val [.bool, .bool] (.arrow .bool .bool)).instantiate
      (.var .head)).eval base rfl (outer, ()) inner = outer :=
  rfl

/-- Omitting the lift captures a variable and changes an observable Boolean. -/
@[trust_claim] theorem subst_capture_counterexample (base : Base) :
    ((Val.lam (.var (.tail .head)) : Val [.bool, .bool] (.arrow .bool .bool)).instantiate
      (.var .head)).eval base rfl (true, ()) false ≠
        (Val.lam (.var .head) : Val [.bool] (.arrow .bool .bool)).eval base rfl
          (true, ()) false := by
  change true ≠ false
  decide

end Phrase

/-- A transparent threshold program. Uniform remains the only random primitive. -/
def Code.flip {context : Ctx} (threshold : IntervalLiteral) : Code context .prob .bool :=
  Code.bind Uniform (Code.ret (Val.intervalLt (Val.var .head) (Val.interval threshold)))

@[trust_claim] theorem Code.flip_expands {context : Ctx} (threshold : IntervalLiteral) :
    Code.flip (context := context) threshold =
      Code.bind Uniform (Code.ret (Val.intervalLt (Val.var .head) (Val.interval threshold))) :=
  rfl

@[trust_claim] theorem Runnable.flip (context : Ctx) (threshold : IntervalLiteral) :
    Runnable (Code.flip (context := context) threshold) :=
  rfl

/-- Boolean control uses the value conditional and the canonical sum eliminator. -/
def Code.ite {context : Ctx} {grade : Grade} {result : Ty}
    (condition : Val context .bool) (onTrue onFalse : Code context grade result) :
    Code context grade result :=
  Code.sumCases (Val.ite condition (Val.inl (right := .unit) Val.unit) (Val.inr Val.unit))
    (onTrue.weaken .unit) (onFalse.weaken .unit)

/-- Function recursion through a fixed point that returns a pure function into
thunks. This constructs syntax and asserts no fixed-point law. -/
def Code.recfun {context : Ctx} {argument result : Ty} {grade : Grade}
    (body : Code (argument :: .arrow argument (.thunk grade result) :: context) grade result) :
    Code context .prob (.arrow argument (.thunk grade result)) :=
  let function := Ty.arrow argument (.thunk grade result)
  let self := Ty.thunk .prob function
  let proxy : Val (self :: context) function :=
    Val.lam (Val.thunk
      (Code.bind (context := argument :: self :: context) (left := .prob) (right := grade)
        (Code.force (Val.var (.tail .head)))
        (Code.force (Val.app (Val.var .head) (Val.var (.tail .head))))))
  let substitution : RePPL.Ch.Substitution (function :: context) (self :: context)
    | _, .head => proxy
    | _, .tail boundVar => (RePPL.Ch.Substitution.id boundVar).weaken self
  Code.rec (Code.ret (Val.lam (Val.thunk (body.subst substitution.lift))))

end RePPL.Ch
