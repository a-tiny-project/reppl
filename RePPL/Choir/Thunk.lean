import RePPL.Choir.Fragment
import RePPL.Ch.ArmEquations
import RePPL.Ch.Finite.Rename
import Trust.Claim

/-! Statically known thunks, inlined before lowering.

A thunk denotes a law at the environment it captures, and each `force` runs
that law again. So a program that binds `let t := thunk c` and forces `t` means
the program with `c` written at each force: two forces of a thunk that draws
draw twice, and a value drawn before the thunk was built stays shared, because
the copies read it as a variable. `inline` makes that rewrite. It removes the
bind of a returned thunk and puts the thunk's code at each force of the
variable, and it turns `force (thunk c)` into `c`. It never builds a thunk at
run time, never runs code where a thunk is built, and never shares a result
between two forces.

A guarded loop's own thunk is bound by `recur`, not by a returned thunk, so the
rewrite keeps it a forced variable and keeps the loop's shape (`inline_loop`).

`Inlinable` is the source fragment the rewrite answers for: `Lowerable`'s
shape, with plain leaves. A plain phrase holds no `normalize`, `mem` or `recur`,
so it has a meaning, and a thunk's code is plain and also holds no `force`. So a
thunk's code holds no loop, whose copies would run at a budget while the thunk
denotes the unbounded law, and inlining copies each thunk's code once per force
site, with no copy inside another. `prepare` inlines an `Inlinable` program that
the lowering does not already accept, when the work of inlining, charged before
it runs, fits `inlineNodes`.
-/

set_option autoImplicit false

namespace RePPL.Choir.Thunk

open RePPL.Ch

/-- No `normalize`, `mem` or `recur`, the constructors whose meaning has a side
condition. With `forces` false, no `force` either. A thunk's code is read with
`forces` false. -/
def plain : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool → Bool
  | _, _, .var _, _ => true
  | _, _, .unit, _ => true
  | _, _, .bool _, _ => true
  | _, _, .atom _, _ => true
  | _, _, .atomEq left right, forces => plain left forces && plain right forces
  | _, _, .indexEq left right, forces => plain left forces && plain right forces
  | _, _, .indexArith _ left right, forces => plain left forces && plain right forces
  | _, _, .nat _, _ => true
  | _, _, .real _, _ => true
  | _, _, .nnrat _, _ => true
  | _, _, .positive _, _ => true
  | _, _, .interval _, _ => true
  | _, _, .literal _ _, _ => true
  | _, _, .pair left right, forces => plain left forces && plain right forces
  | _, _, .projectFirst child, forces => plain child forces
  | _, _, .projectSecond child, forces => plain child forces
  | _, _, .inl child, forces => plain child forces
  | _, _, .inr child, forces => plain child forces
  | _, _, .valueSumCases scrutinee left right, forces =>
      plain scrutinee forces && (plain left forces && plain right forces)
  | _, _, .lam body, forces => plain body forces
  | _, _, .app function argument, forces => plain function forces && plain argument forces
  | _, _, .ite condition left right, forces =>
      plain condition forces && (plain left forces && plain right forces)
  | _, _, .binary _ left right, forces => plain left forces && plain right forces
  | _, _, .nullary _, _ => true
  | _, _, .unary _ child, forces => plain child forces
  | _, _, .reduce _ _ child, forces => plain child forces
  | _, _, .tabulate body, forces => plain body forces
  | _, _, .tensorIndex tensor index, forces => plain tensor forces && plain index forces
  | _, _, .listNil, _ => true
  | _, _, .listCons head tail, forces => plain head forces && plain tail forces
  | _, _, .listView child, forces => plain child forces
  | _, _, .listFold step initial values, forces =>
      plain step forces && (plain initial forces && plain values forces)
  | _, _, .argsNil, _ => true
  | _, _, .argsCons first rest, forces => plain first forces && plain rest forces
  | _, _, .ret value, forces => plain value forces
  | _, _, .realFn _ argument, forces => plain argument forces
  | _, _, .prim _ arguments, forces => plain arguments forces
  | _, _, .lift body, forces => plain body forces
  | _, _, .bind source body, forces => plain source forces && plain body forces
  | _, _, .score weight, forces => plain weight forces
  | _, _, .normalize _, _ => false
  | _, _, .sumCases scrutinee left right, forces =>
      plain scrutinee forces && (plain left forces && plain right forces)
  | _, _, .superpose _ body, forces => plain body forces
  | _, _, .mem _ _, _ => false
  | _, _, .vmap values body, forces => plain values forces && plain body forces
  | _, _, .thunk body, _ => plain body false
  | _, _, .force value, forces => forces && plain value forces
  | _, _, .recur _, _ => false
termination_by structural _ _ phrase => phrase

arm_equations plain

/-- Whether a phrase is a thunk. -/
def isThunk : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .thunk _ => true
  | _, _, _ => false

/-- Whether a code returns a thunk. -/
def returnsThunk : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .ret value => isThunk value
  | _, _, _ => false

/-- The type a value judgment holds. -/
def valueType : Judgment → Ty
  | .val ty => ty
  | _ => .unit

/-- Put a value for a new newest variable, and substitute the rest along
`substitution`. -/
def extend {source target : Ctx} {bound : Ty} (value : Val target bound)
    (substitution : Substitution source target) : Substitution (bound :: source) target
  | _, .head => value
  | _, .tail boundVar => substitution boundVar

/-- Run a suspended computation: a thunk's code, or a force of anything else. -/
def forced {context : Ctx} {grade : Grade} {result : Ty} :
    Val context (.thunk grade result) → Code context grade result
  | .thunk body => body
  | value => .force value

/-- Sequence after a returned value. A thunk is not bound: the body reads its
code through `extend`. Any other value is sequenced as `otherwise` says, built
only then. -/
def bindReturn {source target : Ctx} {right : Grade} {result : Ty} :
    {judgment : Judgment} → Phrase source judgment → (Unit → Code target right result) →
    (∀ {other : Ctx}, Substitution (valueType judgment :: source) other →
      Code other right result) →
    Substitution source target → Code target right result
  | _, .thunk code, _, body, substitution =>
      body (extend (.thunk (code.subst substitution)) substitution)
  | _, _, otherwise, _, _ => otherwise ()

/-- Sequence after a source: a returned thunk through `bindReturn`, and any
other source inlined and bound. -/
def bindSource {source target : Ctx} {right : Grade} {result : Ty} :
    {left : Grade} → {first : Ty} → Code source left first →
    (Substitution source target → Code target left first) →
    (∀ {other : Ctx}, Substitution (first :: source) other → Code other right result) →
    Substitution source target → Code target (Grade.join left right) result
  | _, _, .ret value, inlined, body, substitution =>
      bindReturn value (fun _ => .bind (inlined substitution) (body substitution.lift)) body
        substitution
  | _, _, _, inlined, body, substitution =>
      .bind (inlined substitution) (body substitution.lift)

/-- Inline every statically known thunk: substitute along `substitution`,
remove the bind of each returned thunk, and run the code of each thunk a
`force` meets. A `recur` keeps its binder, so a loop's own force stays. -/
def inline : {source : Ctx} → {judgment : Judgment} → Phrase source judgment →
    {target : Ctx} → Substitution source target → Phrase target judgment
  | _, _, .bind source body, _, substitution =>
      bindSource source (fun substitution => inline source substitution)
        (fun substitution => inline body substitution) substitution
  | _, _, .sumCases scrutinee left right, _, substitution =>
      .sumCases (scrutinee.subst substitution) (inline left substitution.lift)
        (inline right substitution.lift)
  | _, _, .vmap values body, _, substitution =>
      .vmap (values.subst substitution) (inline body substitution.lift)
  | _, _, .force value, _, substitution => forced (value.subst substitution)
  | _, _, .recur body, _, substitution => .recur (inline body substitution.lift)
  | _, _, phrase, _, substitution => phrase.subst substitution
termination_by structural _ _ phrase => phrase

/-- The programs `inline` answers for: `Lowerable`'s shape over plain leaves.
Binds and code cases recurse, a case's scrutinee and a map's values are plain,
and a `recur` is a guarded loop whose attempt never reads the loop's binder. -/
def Inlinable : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .bind source body => Inlinable source && Inlinable body
  | _, _, .sumCases scrutinee left right =>
      plain scrutinee true && (Inlinable left && Inlinable right)
  | _, _, .vmap values body => plain values true && Inlinable body
  | _, _, .recur (grade := grade) (result := result) body =>
      grade == .prob && (result.total &&
        match grade, body with
        | _, .bind source continuation =>
            (Finite.dropHead? source).isSome && (Inlinable source && LoopTail continuation)
        | _, _ => false)
  | _, _, phrase => plain phrase true
termination_by structural _ _ phrase => phrase

/-- What `inline` holds for each variable: a charge that bounds its image's
size and the work of building it, and the binders entered since the image was
placed, each of which weakens the image once more at every lookup. -/
abbrev Images (context : Ctx) := {ty : Ty} → Var context ty → Nat × Nat

/-- Every variable stands for itself. -/
def Images.id {context : Ctx} : Images context := fun _ => (1, 0)

/-- A new newest variable with `image`, as `extend` puts it. -/
def Images.extend {context : Ctx} {bound : Ty} (image : Nat × Nat) (images : Images context) :
    Images (bound :: context)
  | _, .head => image
  | _, .tail boundVar => images boundVar

/-- Under a binder the new variable stands for itself, and every other image is
weakened once more at each lookup (`Substitution.lift`). -/
def Images.lift {context : Ctx} {bound : Ty} (images : Images context) :
    Images (bound :: context)
  | _, .head => (1, 0)
  | _, .tail boundVar => ((images boundVar).1, (images boundVar).2 + 1)

/-- A bound on the walker entries of `phrase.subst substitution`, read from the
images without building it: one per node, and at a variable the lookup and one
rename of the whole image per binder entered since it was placed. It bounds the
nodes `subst` allocates and the size of its result. -/
def substWork : {context : Ctx} → {judgment : Judgment} → Phrase context judgment →
    Images context → Nat
  | _, _, .var boundVar, images => (images boundVar).1 * ((images boundVar).2 + 1)
  | _, _, .atomEq left right, images => substWork left images + substWork right images + 1
  | _, _, .indexEq left right, images => substWork left images + substWork right images + 1
  | _, _, .indexArith _ left right, images => substWork left images + substWork right images + 1
  | _, _, .pair left right, images => substWork left images + substWork right images + 1
  | _, _, .projectFirst child, images => substWork child images + 1
  | _, _, .projectSecond child, images => substWork child images + 1
  | _, _, .inl child, images => substWork child images + 1
  | _, _, .inr child, images => substWork child images + 1
  | _, _, .valueSumCases scrutinee left right, images =>
      substWork scrutinee images + substWork left images.lift + substWork right images.lift + 1
  | _, _, .lam body, images => substWork body images.lift + 1
  | _, _, .app function argument, images =>
      substWork function images + substWork argument images + 1
  | _, _, .ite condition left right, images =>
      substWork condition images + substWork left images + substWork right images + 1
  | _, _, .binary _ left right, images => substWork left images + substWork right images + 1
  | _, _, .unary _ child, images => substWork child images + 1
  | _, _, .reduce _ _ tensor, images => substWork tensor images + 1
  | _, _, .tabulate body, images => substWork body images.lift + 1
  | _, _, .tensorIndex tensor index, images =>
      substWork tensor images + substWork index images + 1
  | _, _, .listCons head tail, images => substWork head images + substWork tail images + 1
  | _, _, .listView child, images => substWork child images + 1
  | _, _, .listFold step initial values, images =>
      substWork step images + substWork initial images + substWork values images + 1
  | _, _, .argsCons first rest, images => substWork first images + substWork rest images + 1
  | _, _, .ret value, images => substWork value images + 1
  | _, _, .realFn _ argument, images => substWork argument images + 1
  | _, _, .prim _ arguments, images => substWork arguments images + 1
  | _, _, .lift body, images => substWork body images + 1
  | _, _, .bind source body, images => substWork source images + substWork body images.lift + 1
  | _, _, .score weight, images => substWork weight images + 1
  | _, _, .normalize body, images => substWork body images + 1
  | _, _, .sumCases scrutinee left right, images =>
      substWork scrutinee images + substWork left images.lift + substWork right images.lift + 1
  | _, _, .superpose _ body, images => substWork body images.lift + 1
  | _, _, .mem _ body, images => substWork body images.lift + 1
  | _, _, .vmap values body, images => substWork values images + substWork body images.lift + 1
  | _, _, .thunk body, images => substWork body images + 1
  | _, _, .force value, images => substWork value images + 1
  | _, _, .recur body, images => substWork body images.lift + 1
  | _, _, phrase, _ => phrase.size
termination_by structural _ _ phrase => phrase

/-- A bound on the walker entries of `inline phrase substitution`, read from the
images of `substitution` without building it, so a bound on the nodes `inline`
allocates and on the size of its result, not an exact instruction count. It
follows `inline` arm for arm. A returned thunk's image is charged once, when it
is built, even if no force reads it. Its charge then stands for its size at
every lookup, so a thunk that captures another is charged more than it costs
and may be refused. A force is charged as `subst` of its value. Computing the
bound walks the source once, with a de Bruijn walk per variable, and adds and
multiplies Nats; it never builds an expansion. That the bound covers `inline`'s
work is argued from `subst`, `rename` and `Substitution.lift` and tested on the
pins of `Tests.ChoirThunk` by `#guard`, not proved. -/
def inlineWork : {context : Ctx} → {judgment : Judgment} → Phrase context judgment →
    Images context → Nat
  | _, _, .bind source body, images =>
      match source with
      | .ret value =>
          if isThunk value then
            let count := substWork value images
            count + 2 + inlineWork body (images.extend (count, 0))
          else substWork value images + 3 + inlineWork body images.lift
      | _ => inlineWork source images + inlineWork body images.lift + 1
  | _, _, .sumCases scrutinee left right, images =>
      substWork scrutinee images + inlineWork left images.lift + inlineWork right images.lift + 1
  | _, _, .vmap values body, images => substWork values images + inlineWork body images.lift + 1
  | _, _, .recur body, images => inlineWork body images.lift + 1
  | _, _, phrase, images => substWork phrase images + 1
termination_by structural _ _ phrase => phrase

/-- The most walker entries `inline` may make. It bounds compile-time work:
`prepare` charges the inlining with `inlineWork` before `inline` runs, so it
bounds the nodes `inline` allocates, erased images included, and the size of the
term the lowering then walks. That the charge covers the work is tested on the
pins by `#guard`, not proved. The runtime's operation
bound (`Limits.sourceOperations`, 2,048) still decides what runs. -/
def inlineNodes : Nat := 2 ^ 16

/-- The program the lowering emits: the code itself when the lowering accepts
it, else its inlining when the code is `Inlinable` and the inlining's charge fits
`inlineNodes`, else the code, which the lowering then refuses. -/
def prepare {context : Ctx} {grade : Grade} {ty : Ty} (code : Code context grade ty) :
    Code context grade ty :=
  if Lowerable code then code
  else if Inlinable code && inlineWork code Images.id ≤ inlineNodes then
    inline code Substitution.id
  else code

/-- Everything the lowering accepts is prepared as itself. -/
@[trust_claim] theorem prepare_of_lowerable {context : Ctx} {grade : Grade} {ty : Ty}
    {code : Code context grade ty} (lowerable : Lowerable code = true) : prepare code = code := by
  simp [prepare, lowerable]

/-- What `prepare` hands the lowering: the code, or the inlining of an
`Inlinable` code. -/
theorem prepare_cases {context : Ctx} {grade : Grade} {ty : Ty} (code : Code context grade ty) :
    prepare code = code ∨ (Inlinable code = true ∧ prepare code = inline code Substitution.id) := by
  by_cases lowerable : Lowerable code = true
  · exact Or.inl (prepare_of_lowerable lowerable)
  · by_cases inlinable : Inlinable code = true
    · by_cases fits : inlineWork code Images.id ≤ inlineNodes
      · exact Or.inr ⟨inlinable, by simp [prepare, lowerable, inlinable, fits]⟩
      · exact Or.inl (by simp [prepare, lowerable, inlinable, fits])
    · exact Or.inl (by simp [prepare, lowerable, inlinable])

/-! ### Plain phrases -/

theorem plain_mono {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    plain phrase false = true → ∀ forces, plain phrase forces = true := by
  induction phrase <;> intro plainPhrase forces <;> revert plainPhrase <;>
    simp only [plain, Bool.and_eq_true, Bool.false_and, Bool.false_eq_true, false_implies,
      and_imp, implies_true] <;>
    intros <;> (try repeat' apply And.intro) <;> solve_by_elim only [*]

theorem plain_rename {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment)
    {target : Ctx} (rename : Renaming source target) (forces : Bool) :
    plain (phrase.rename rename) forces = plain phrase forces := by
  induction phrase generalizing target forces <;> simp_all only [Phrase.rename, plain]

/-- Every image of a substitution is plain, and forces nothing. -/
def ImagesPlain {source target : Ctx} (substitution : Substitution source target) : Prop :=
  ∀ {ty : Ty} (boundVar : Var source ty), plain (substitution boundVar) false = true

theorem ImagesPlain.lift {source target : Ctx} {bound : Ty}
    {substitution : Substitution source target} (images : ImagesPlain substitution) :
    ImagesPlain (Substitution.lift (bound := bound) substitution) := by
  intro ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      show plain ((substitution boundVar).rename (Renaming.weaken bound)) false = true
      rw [plain_rename]
      exact images boundVar

theorem ImagesPlain.id {context : Ctx} : ImagesPlain (Substitution.id (context := context)) :=
  fun _ => rfl

theorem ImagesPlain.extend {source target : Ctx} {bound : Ty} {value : Val target bound}
    {substitution : Substitution source target} (plainValue : plain value false = true)
    (images : ImagesPlain substitution) : ImagesPlain (extend value substitution) := by
  intro ty boundVar
  cases boundVar with
  | head => exact plainValue
  | tail boundVar => exact images boundVar

theorem plain_subst {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment) :
    ∀ {target : Ctx} (substitution : Substitution source target), ImagesPlain substitution →
      ∀ forces, plain phrase forces = true → plain (phrase.subst substitution) forces = true := by
  induction phrase <;> intro target substitution images forces plainPhrase <;>
    revert plainPhrase <;>
    simp only [plain, Phrase.subst, Bool.and_eq_true, Bool.false_eq_true, false_implies,
      and_imp, implies_true] <;>
    intros <;> (try repeat' apply And.intro) <;>
    solve_by_elim only [*, ImagesPlain.lift, plain_mono]

theorem plain_forced {context : Ctx} {grade : Grade} {result : Ty}
    (value : Val context (.thunk grade result)) (plainValue : plain value true = true) :
    plain (forced value) true = true := by
  cases value <;> first
    | exact plain_mono _ plainValue true
    | exact plainValue

/-! ### Returned thunks -/

/-- A returned thunk is inlined into the body it binds. -/
theorem inline_returned {source target : Ctx} {grade right : Grade} {ty result : Ty}
    (code : Code source grade ty) (body : Code (.thunk grade ty :: source) right result)
    (substitution : Substitution source target) :
    inline (Phrase.bind (Phrase.ret (Phrase.thunk code)) body) substitution =
      inline body (extend (.thunk (code.subst substitution)) substitution) :=
  rfl

/-- Any other source is inlined and bound. -/
theorem inline_bind {source target : Ctx} {left right : Grade} {first result : Ty}
    (code : Code source left first) (body : Code (first :: source) right result)
    (substitution : Substitution source target) (notThunk : returnsThunk code = false) :
    inline (Phrase.bind code body) substitution =
      .bind (inline code substitution) (inline body substitution.lift) := by
  cases code <;> first
    | rfl
    | (rename_i value; cases value <;> first
        | rfl
        | exact absurd notThunk fun same => Bool.false_ne_true same.symm)

/-- A returned thunk, at its shape. -/
theorem returned_of_returnsThunk {source : Ctx} {left : Grade} {first : Ty}
    {code : Code source left first} (returned : returnsThunk code = true) :
    ∃ (grade : Grade) (ty : Ty) (_ : first = .thunk grade ty) (body : Code source grade ty),
      left = .prob ∧ HEq code (Phrase.ret (Phrase.thunk body)) := by
  cases code <;> first
    | exact absurd returned Bool.false_ne_true
    | (rename_i value; cases value <;> first
        | exact ⟨_, _, rfl, _, rfl, HEq.rfl⟩
        | exact absurd returned Bool.false_ne_true)

/-- A source whose type is not a thunk's returns none. -/
theorem returnsThunk_eq_false {source : Ctx} {left : Grade} {first : Ty}
    (code : Code source left first) (notThunk : ∀ grade ty, first ≠ .thunk grade ty) :
    returnsThunk code = false := by
  cases code <;> first
    | rfl
    | (rename_i value; cases value <;> first
        | rfl
        | exact (notThunk _ _ rfl).elim)

theorem returnsThunk_rename {source target : Ctx} {left : Grade} {first : Ty}
    (code : Code source left first) (rename : Renaming source target) :
    returnsThunk (code.rename rename) = returnsThunk code := by
  cases code <;> first
    | rfl
    | (rename_i value; cases value <;> rfl)

/-! ### Renaming -/

theorem inlinable_rename {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment) :
    ∀ {target : Ctx} (rename : Renaming source target),
      Inlinable (phrase.rename rename) = Inlinable phrase := by
  induction phrase using Phrase.loop_induction with
  | bind _ _ sourceIH bodyIH _ =>
      intro target rename
      simp only [Phrase.rename, Inlinable, sourceIH, bodyIH]
  | sumCases _ _ _ _ leftIH rightIH =>
      intro target rename
      simp only [Phrase.rename, Inlinable, plain_rename, leftIH, rightIH]
  | vmap _ _ _ bodyIH =>
      intro target rename
      simp only [Phrase.rename, Inlinable, plain_rename, bodyIH]
  | recur body _ sourceIH =>
      intro target rename
      cases body with
      | bind source continuation =>
          simp only [WithSource] at sourceIH
          simp only [Phrase.rename, Inlinable, sourceIH, loopTail_rename,
            Finite.dropHead?_rename, Option.isSome_map]
      | _ => simp [Phrase.rename, Inlinable]
  | _ =>
      intro target rename
      exact plain_rename _ rename true

theorem forced_rename {source target : Ctx} {grade : Grade} {result : Ty}
    (value : Val source (.thunk grade result)) (rename : Renaming source target) :
    (forced value).rename rename = forced (value.rename rename) := by
  cases value <;> rfl

theorem rename_extend {source middle target : Ctx} {bound : Ty} (value : Val middle bound)
    (substitution : Substitution source middle) (rename : Renaming middle target) :
    @Substitution.rename (bound :: source) middle target (extend value substitution) rename =
      @extend source target bound (value.rename rename) (substitution.rename rename) := by
  funext ty boundVar
  cases boundVar <;> rfl

theorem preRename_extend {source middle target : Ctx} {bound : Ty}
    (rename : Renaming source middle) (value : Val target bound)
    (substitution : Substitution middle target) :
    @Substitution.preRename (bound :: source) (bound :: middle) target rename.lift
        (extend value substitution) =
      @extend source target bound value (Substitution.preRename rename substitution) := by
  funext ty boundVar
  cases boundVar <;> rfl

/-- Inlining commutes with renaming the images. -/
theorem inline_rename {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment) :
    ∀ {middle target : Ctx} (substitution : Substitution source middle)
      (rename : Renaming middle target),
      (inline phrase substitution).rename rename = inline phrase (substitution.rename rename) := by
  induction phrase with
  | bind source body sourceIH bodyIH =>
      intro middle target substitution rename
      by_cases notThunk : returnsThunk source = false
      · rw [inline_bind _ _ _ notThunk, inline_bind _ _ _ notThunk]
        simp only [Phrase.rename, sourceIH, bodyIH, Substitution.lift_rename]
      · obtain ⟨grade, ty, rfl, code, rfl, same⟩ :=
          returned_of_returnsThunk (Bool.not_eq_false _ ▸ notThunk)
        obtain rfl := eq_of_heq same
        rw [inline_returned, inline_returned, bodyIH, rename_extend]
        simp only [Phrase.rename, Phrase.rename_subst]
  | sumCases scrutinee left right _ leftIH rightIH =>
      intro middle target substitution rename
      simp only [inline, Phrase.rename, Phrase.rename_subst, leftIH, rightIH,
        Substitution.lift_rename]
  | vmap values body _ bodyIH =>
      intro middle target substitution rename
      simp only [inline, Phrase.rename, Phrase.rename_subst, bodyIH, Substitution.lift_rename]
  | force value _ =>
      intro middle target substitution rename
      simp only [inline, forced_rename, Phrase.rename_subst]
  | recur body bodyIH =>
      intro middle target substitution rename
      simp only [inline, Phrase.rename, bodyIH, Substitution.lift_rename]
  | _ =>
      intro middle target substitution rename
      exact Phrase.rename_subst _ substitution rename

/-- Inlining a renamed phrase reads the images through the renaming. -/
theorem rename_inline {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment) :
    ∀ {middle target : Ctx} (rename : Renaming source middle)
      (substitution : Substitution middle target),
      inline (phrase.rename rename) substitution =
        inline phrase (Substitution.preRename rename substitution) := by
  induction phrase with
  | bind source body sourceIH bodyIH =>
      intro middle target rename substitution
      by_cases notThunk : returnsThunk source = false
      · have renamed : returnsThunk (source.rename rename) = false := by
          rw [returnsThunk_rename]
          exact notThunk
        show inline (Phrase.bind (source.rename rename) (body.rename rename.lift)) _ = _
        rw [inline_bind _ _ _ renamed, inline_bind _ _ _ notThunk, sourceIH, bodyIH,
          Substitution.lift_preRename]
      · obtain ⟨grade, ty, rfl, code, rfl, same⟩ :=
          returned_of_returnsThunk (Bool.not_eq_false _ ▸ notThunk)
        obtain rfl := eq_of_heq same
        show inline (Phrase.bind (Phrase.ret (Phrase.thunk (code.rename rename)))
          (body.rename rename.lift)) _ = _
        rw [inline_returned, inline_returned, bodyIH, preRename_extend, Phrase.subst_rename]
  | sumCases scrutinee left right _ leftIH rightIH =>
      intro middle target rename substitution
      simp only [Phrase.rename, inline, Phrase.subst_rename, leftIH, rightIH,
        Substitution.lift_preRename]
  | vmap values body _ bodyIH =>
      intro middle target rename substitution
      simp only [Phrase.rename, inline, Phrase.subst_rename, bodyIH, Substitution.lift_preRename]
  | force value _ =>
      intro middle target rename substitution
      simp only [Phrase.rename, inline, Phrase.subst_rename]
  | recur body bodyIH =>
      intro middle target rename substitution
      simp only [Phrase.rename, inline, bodyIH, Substitution.lift_preRename]
  | _ =>
      intro middle target rename substitution
      exact Phrase.subst_rename _ rename substitution

/-- Inlining a weakened phrase beneath a lifted substitution weakens the
inlining. -/
theorem inline_weaken {source target : Ctx} {bound : Ty} {judgment : Judgment}
    (phrase : Phrase source judgment) (substitution : Substitution source target) :
    inline (phrase.weaken bound) substitution.lift = (inline phrase substitution).weaken bound := by
  rw [Phrase.weaken, rename_inline, Phrase.weaken, inline_rename]
  rfl

/-- Inlining keeps a guarded loop, and its own thunk: the loop of the inlined
attempt. -/
@[trust_claim] theorem inline_loop {source target : Ctx} {ty : Ty}
    (attempt : Code source .prob (.sum .unit ty)) (substitution : Substitution source target) :
    inline (Code.loop attempt) substitution = Code.loop (inline attempt substitution) := by
  show Phrase.recur (inline (Code.loopBody attempt) substitution.lift) =
    Phrase.recur (Code.loopBody (inline attempt substitution))
  rw [Code.loopBody, inline_bind _ _ _ (returnsThunk_eq_false (attempt.weaken (Code.loopThunk ty))
    fun _ _ same => nomatch same), inline_weaken]
  rfl

/-! ### Plain inlining -/

/-- Inlining a plain phrase by plain images is plain: it adds no `normalize`,
`mem` or `recur`. -/
theorem plain_inline {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment) :
    ∀ {target : Ctx} (substitution : Substitution source target), ImagesPlain substitution →
      ∀ forces, plain phrase forces = true → plain (inline phrase substitution) forces = true := by
  induction phrase with
  | bind source body sourceIH bodyIH =>
      intro target substitution images forces plainPhrase
      simp only [plain, Bool.and_eq_true] at plainPhrase
      by_cases notThunk : returnsThunk source = false
      · rw [inline_bind _ _ _ notThunk]
        simp only [plain, Bool.and_eq_true]
        exact ⟨sourceIH substitution images forces plainPhrase.1,
          bodyIH substitution.lift images.lift forces plainPhrase.2⟩
      · obtain ⟨grade, ty, rfl, code, rfl, same⟩ :=
          returned_of_returnsThunk (Bool.not_eq_false _ ▸ notThunk)
        obtain rfl := eq_of_heq same
        rw [inline_returned]
        exact bodyIH _ (images.extend (plain_subst code substitution images false
          plainPhrase.1)) forces plainPhrase.2
  | sumCases scrutinee left right _ leftIH rightIH =>
      intro target substitution images forces plainPhrase
      show plain (Phrase.sumCases (scrutinee.subst substitution) (inline left substitution.lift)
        (inline right substitution.lift)) forces = true
      simp only [plain, Bool.and_eq_true] at plainPhrase ⊢
      exact ⟨plain_subst scrutinee substitution images forces plainPhrase.1,
        leftIH substitution.lift images.lift forces plainPhrase.2.1,
        rightIH substitution.lift images.lift forces plainPhrase.2.2⟩
  | vmap values body _ bodyIH =>
      intro target substitution images forces plainPhrase
      show plain (Phrase.vmap (values.subst substitution) (inline body substitution.lift))
        forces = true
      simp only [plain, Bool.and_eq_true] at plainPhrase ⊢
      exact ⟨plain_subst values substitution images forces plainPhrase.1,
        bodyIH substitution.lift images.lift forces plainPhrase.2⟩
  | force value _ =>
      intro target substitution images forces plainPhrase
      simp only [plain, Bool.and_eq_true] at plainPhrase
      obtain ⟨rfl, plainValue⟩ := plainPhrase
      exact plain_forced _ (plain_subst value substitution images true plainValue)
  | recur body _ =>
      intro target substitution images forces plainPhrase
      simp [plain] at plainPhrase
  | _ =>
      intro target substitution images forces plainPhrase
      exact plain_subst _ substitution images forces plainPhrase

/-- A fold's step resumes the rest of the fold, a force under its thunk, so no
forward fold is plain. -/
theorem isResumeAt_plain {context : Ctx} {judgment : Judgment} {continuation state : Nat}
    {phrase : Phrase context judgment} (resumes : IsResumeAt continuation state phrase = true) :
    plain phrase false = false := by
  cases phrase with
  | force value => simp [plain]
  | _ => simp [IsResumeAt] at resumes

theorem isFoldStep_plain {context : Ctx} {judgment : Judgment} {state : Ty}
    {phrase : Phrase context judgment} (step : IsFoldStep state phrase = true) :
    plain phrase false = false := by
  cases phrase with
  | bind source rest =>
      simp only [IsFoldStep, Bool.and_eq_true] at step
      simp [plain, isResumeAt_plain step.2.2.2]
  | _ => simp [IsFoldStep] at step

theorem isFoldCons_plain {context : Ctx} {judgment : Judgment} {state : Ty}
    {phrase : Phrase context judgment} (cons : IsFoldCons state phrase = true) (forces : Bool) :
    plain phrase forces = false := by
  cases phrase with
  | lam body =>
      cases body with
      | lam body =>
          cases body with
          | lam body =>
              cases body with
              | thunk body =>
                  simp only [IsFoldCons, UnderLam, UnderThunk] at cons
                  simp [plain, isFoldStep_plain cons]
              | _ => simp [IsFoldCons, UnderLam, UnderThunk] at cons
          | _ => simp [IsFoldCons, UnderLam] at cons
      | _ => simp [IsFoldCons, UnderLam] at cons
  | _ => simp [IsFoldCons, UnderLam] at cons

theorem isForwardFold_plain {context : Ctx} {judgment : Judgment} {result : Ty}
    {phrase : Phrase context judgment} (fold : IsForwardFold result phrase = true) (forces : Bool) :
    plain phrase forces = false := by
  cases phrase with
  | app chain start =>
      simp only [IsForwardFold, Bool.and_eq_true] at fold
      cases chain with
      | listFold cons done values =>
          simp only [IsFoldChain, Bool.and_eq_true] at fold
          simp [plain, isFoldCons_plain fold.2.2.2.2.2.2 forces]
      | _ => simp [IsFoldChain] at fold
  | _ => simp [IsForwardFold] at fold

/-- A lowerable plain phrase holds no loop, so it is lowered. -/
theorem lowered_of_lowerable_plain {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    ∀ forces, Lowerable phrase = true → plain phrase forces = true → phrase.lowered = true := by
  induction phrase with
  | bind source body sourceIH bodyIH =>
      intro forces lowerable plainPhrase
      simp only [Lowerable, plain, Phrase.lowered, Bool.and_eq_true] at lowerable plainPhrase ⊢
      exact ⟨sourceIH forces lowerable.1 plainPhrase.1, bodyIH forces lowerable.2 plainPhrase.2⟩
  | sumCases scrutinee left right _ leftIH rightIH =>
      intro forces lowerable plainPhrase
      simp only [Lowerable, plain, Phrase.lowered, Bool.and_eq_true] at lowerable plainPhrase ⊢
      exact ⟨lowerable.1, leftIH forces lowerable.2.1 plainPhrase.2.1,
        rightIH forces lowerable.2.2 plainPhrase.2.2⟩
  | vmap values body _ bodyIH =>
      intro forces lowerable plainPhrase
      simp only [Lowerable, plain, Phrase.lowered, Bool.and_eq_true] at lowerable plainPhrase ⊢
      exact ⟨lowerable.1, bodyIH forces lowerable.2 plainPhrase.2⟩
  | recur body _ =>
      intro forces _ plainPhrase
      simp [plain] at plainPhrase
  | force value _ =>
      intro forces lowerable plainPhrase
      simp only [Lowerable, Bool.and_eq_true] at lowerable
      simp [plain, isForwardFold_plain lowerable.2 forces] at plainPhrase
  | _ =>
      intro forces lowerable _
      exact lowerable

end RePPL.Choir.Thunk
