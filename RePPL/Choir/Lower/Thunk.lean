module
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Choir.Lower.Fragment
import RePPL.Meta.ArmEquations
public import RePPL.Ch.Syntax.Binding.PartialRenaming
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! Statically known thunks, inlined before lowering.

A thunk denotes a law at the environment it captures, and each `force` runs
that law again. So a program that binds `let t := thunk c` and forces `t` means
the program with `c` written at each force: two forces of a thunk that draws
draw twice, and a value drawn before the thunk was built stays shared, because
the copies read it as a variable. `inline` makes that rewrite. It removes the
bind of a returned thunk and puts the thunk's code at each force of the
variable, and it turns `force (thunk c)` into `c`. A thunk's code is inlined
where the thunk is built, so a thunk whose code forces another known thunk
puts the inner code at the outer force too, at any depth. It never builds a
thunk at run time, never runs code where a thunk is built, and never shares a
result between two forces.

A state loop binds its current state and recursive continuation beneath
`fix`. The rewrite lifts its substitution past both binders, inlines known
thunks in the step, and keeps the continuation's force as written
(`inline_stateLoop`). Unit-state retries use that same frame.

`Inlinable` is the source fragment the rewrite answers for: composition of
flat leaves, lifts, and certified state-loop frames whose steps may still
hold known thunks. A flat phrase is plain, holding no normalizer, memo
operation or fixed point, except that a thunk's code may force a known thunk:
a thunk literal, or a variable bound to a returned thunk within the leaf. Any
other force in a thunk's code is refused, so after inlining a thunk's code
holds no `force` and no loop whose copies would run at a budget while the
thunk denotes the unbounded law (`plain_inline`). `prepare` inlines an
`Inlinable` program that the lowering does not already accept, when the work of
inlining, charged before it runs, fits `inlineNodes`.
-/

set_option autoImplicit false

namespace RePPL.Choir.Lower.Thunk

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type

/-- No `normalize`, `mem`, `recur`, `promote`, `fail`, `fix`, `foldM` or `normalizeTotal`,
the constructors whose meaning has a side condition or lies outside it, and no
`lift`, which reaches a probability program only under `promote` or
`normalize`, so a plain lowerable phrase is lowered. With
`forces` false, no `force` either. A thunk's code is read with `forces` false. -/
def plain : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool → Bool
  | _, _, .var _, _ => true
  | _, _, .unit, _ => true
  | _, _, .atomEq left right, forces => plain left forces && plain right forces
  | _, _, .indexEq left right, forces => plain left forces && plain right forces
  | _, _, .indexArith _ left right, forces => plain left forces && plain right forces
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
  | _, _, .dotGeneral _ _ _ lhs rhs, forces => plain lhs forces && plain rhs forces
  | _, _, .scatterAdd _ baseTensor indices updates, forces =>
      plain baseTensor forces && (plain indices forces && plain updates forces)
  | _, _, .roll child, forces => plain child forces
  | _, _, .unroll child _, forces => plain child forces
  | _, _, .fold algebra tree _, forces => plain algebra forces && plain tree forces
  | _, _, .argsNil, _ => true
  | _, _, .argsCons first rest, forces => plain first forces && plain rest forces
  | _, _, .ret value, forces => plain value forces
  | _, _, .prim _ arguments, forces => plain arguments forces
  | _, _, .lift _, _ => false
  | _, _, .bind source body, forces => plain source forces && plain body forces
  | _, _, .score weight, forces => plain weight forces
  | _, _, .sumCases scrutinee left right, forces =>
      plain scrutinee forces && (plain left forces && plain right forces)
  | _, _, .superpose _ body, forces => plain body forces
  | _, _, .mem _ _, _ => false
  | _, _, .memRec _ _ _ _, _ => false
  | _, _, .vmap values body, forces => plain values forces && plain body forces
  | _, _, .thunk body, _ => plain body false
  | _, _, .force value, forces => forces && plain value forces
  | _, _, .promote _, _ => false
  | _, _, .fail, _ => false
  | _, _, .fix _ _, _ => false
  | _, _, .rankFix _ _ _ _, _ => false
  | _, _, .foldM _ _ _, _ => false
  | _, _, .normalizeTotal _, _ => false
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

inductive ForceRenaming : Ctx → Ctx → Type where
  | unchanged {context : Ctx} : ForceRenaming context context
  | mapped {source target : Ctx} (rename : Renaming source target) : ForceRenaming source target

def ForceRenaming.read {source target : Ctx} {judgment : Judgment}
    (move : ForceRenaming source target) (phrase : Phrase source judgment) : Phrase target judgment :=
  match move with
  | .unchanged => phrase
  | .mapped rename => phrase.rename rename

def ForceRenaming.lift {source target : Ctx} {bound : Ty} :
    ForceRenaming source target → ForceRenaming (bound :: source) (bound :: target)
  | .unchanged => .unchanged
  | .mapped rename => .mapped rename.lift

def ForceRenaming.weaken {source target : Ctx} :
    ForceRenaming source target → ForceRenaming source (.unit :: target)
  | .unchanged => .mapped (Renaming.weaken .unit)
  | .mapped rename => .mapped (Renaming.skip .unit rename)

def forceUnder {grade : Grade} {result : Ty} :
    {source : Ctx} → {judgment : Judgment} → Phrase source judgment →
      judgment = .val (.thunk grade result) → {target : Ctx} →
      ForceRenaming source target → Code target grade result
  | _, _, .thunk body, same, _, move => by
      injection same with same
      injection same with sameGrade sameResult
      subst sameGrade sameResult
      exact move.read body
  | _, _, .ite condition first second, same, _, move =>
      let branch := move.weaken
      .sumCases (.ite (move.read condition) (.inl .unit) (.inr .unit))
        (forceUnder first same branch) (forceUnder second same branch)
  | _, _, .valueSumCases scrutinee first second, same, _, move =>
      .sumCases (move.read scrutinee) (forceUnder first same move.lift)
        (forceUnder second same move.lift)
  | _, _, .app (.lam body) argument, same, _, move =>
      .bind (.ret (move.read argument)) (forceUnder body same move.lift)
  | _, _, value, same, _, move => .force (move.read (by subst same; exact value))
termination_by structural _ _ value => value

/-- Run a suspended computation: a thunk's code; a code case for a conditional
or a value case that selects a suspended computation, running the selected
branch; or a force of anything else. λCh has no code conditional, so a
conditional's case reads `ite condition (inl ()) (inr ())`. -/
def forcedAt {grade : Grade} {result : Ty} {context : Ctx} {judgment : Judgment}
    (value : Phrase context judgment) (same : judgment = .val (.thunk grade result)) :
    Code context grade result := forceUnder value same .unchanged

@[inherit_doc forcedAt]
def forced {context : Ctx} {grade : Grade} {result : Ty}
    (value : Val context (.thunk grade result)) : Code context grade result :=
  forcedAt value rfl

theorem forced_thunk {context : Ctx} {grade : Grade} {result : Ty}
    (body : Code context grade result) : forced (Phrase.thunk body) = body :=
  rfl

theorem forced_valueSumCases {context : Ctx} {grade : Grade} {result left right : Ty}
    (scrutinee : Val context (.sum left right))
    (first : Val (left :: context) (.thunk grade result))
    (second : Val (right :: context) (.thunk grade result)) :
    forced (Phrase.valueSumCases scrutinee first second) =
      .sumCases scrutinee (forced first) (forced second) :=
  rfl

theorem forced_app_lam {context : Ctx} {grade : Grade} {result argument : Ty}
    (body : Val (argument :: context) (.thunk grade result)) (value : Val context argument) :
    forced (.app (.lam body) value) = .bind (.ret value) (forced body) :=
  rfl

/-- Whether `forced` reads past the value: a thunk literal, a conditional or a
value case. -/
def selects {context : Ctx} {judgment : Judgment} : Phrase context judgment → Bool
  | .thunk _ => true
  | .ite _ _ _ => true
  | .valueSumCases _ _ _ => true
  | .app (.lam _) _ => true
  | _ => false

theorem selects_rename {source target : Ctx} {judgment : Judgment} (value : Phrase source judgment)
    (rename : Renaming source target) : selects (value.rename rename) = selects value := by
  cases value with
  | app function argument => cases function <;> rfl
  | _ => rfl

theorem forced_of_selects {context : Ctx} {grade : Grade} {result : Ty}
    (value : Val context (.thunk grade result)) (other : selects value = false) :
    forced value = .force value := by
  cases value with
  | app function argument => cases function <;> first | rfl | exact absurd other (by simp [selects])
  | _ => first | rfl | exact absurd other (by simp [selects])

/-- Induction over the values `forced` reads: a thunk literal, a conditional or
a value case of such values, and any other value. -/
theorem forced_induction {grade : Grade} {result : Ty}
    (motive : ∀ {context : Ctx}, Val context (.thunk grade result) → Prop)
    (onThunk : ∀ {context : Ctx} (body : Code context grade result), motive (Phrase.thunk body))
    (onIte : ∀ {context : Ctx} (condition : Val context .bool)
      (first second : Val context (.thunk grade result)),
      motive first → motive second → motive (Phrase.ite condition first second))
    (onCases : ∀ {context : Ctx} {left right : Ty} (scrutinee : Val context (.sum left right))
      (first : Val (left :: context) (.thunk grade result))
      (second : Val (right :: context) (.thunk grade result)),
      motive first → motive second → motive (Phrase.valueSumCases scrutinee first second))
    (onApp : ∀ {context : Ctx} {argument : Ty}
      (body : Val (argument :: context) (.thunk grade result)) (value : Val context argument),
      motive body → motive (Phrase.app (Phrase.lam body) value))
    (onOther : ∀ {context : Ctx} (value : Val context (.thunk grade result)),
      selects value = false → motive value) :
    ∀ (size : Nat) {context : Ctx} (value : Val context (.thunk grade result)),
      value.size ≤ size → motive value
  | 0, _, value, small => by cases value <;> simp [Phrase.size] at small
  | size + 1, _, value, small => by
      cases value with
      | thunk body => exact onThunk body
      | ite condition first second =>
          simp only [Phrase.size] at small
          exact onIte condition first second
            (forced_induction motive onThunk onIte onCases onApp onOther size first
              (by omega))
            (forced_induction motive onThunk onIte onCases onApp onOther size second (by omega))
      | valueSumCases scrutinee first second =>
          simp only [Phrase.size] at small
          exact onCases scrutinee first second
            (forced_induction motive onThunk onIte onCases onApp onOther size first
              (by omega))
            (forced_induction motive onThunk onIte onCases onApp onOther size second (by omega))
      | app function argument =>
          cases function with
          | lam body =>
              exact onApp body argument
                (forced_induction motive onThunk onIte onCases onApp onOther size body
                  (by simp only [Phrase.size] at small; omega))
          | _ => exact onOther _ rfl
      | _ => exact onOther _ rfl

theorem weaken_rename_lift {source target : Ctx} {bound : Ty} {judgment : Judgment}
    (phrase : Phrase source judgment) (rename : Renaming source target) :
    (phrase.weaken bound).rename (Renaming.lift rename) = (phrase.rename rename).weaken bound := by
  unfold Phrase.weaken
  rw [Phrase.rename_comp, Phrase.rename_comp]
  rfl

private theorem forceUnder_other {source target : Ctx} {grade : Grade} {result : Ty}
    (value : Val source (.thunk grade result)) (other : selects value = false)
    (rename : Renaming source target) :
    forceUnder value rfl (.mapped rename) = .force (value.rename rename) := by
  cases value with
  | app function argument => cases function <;> first | rfl | exact absurd other (by simp [selects])
  | _ => first | rfl | exact absurd other (by simp [selects])

private theorem forceUnder_rename {source target : Ctx} {grade : Grade} {result : Ty}
    (value : Val source (.thunk grade result)) (rename : Renaming source target) :
    forceUnder value rfl (.mapped rename) = (forced value).rename rename := by
  revert target
  refine forced_induction
    (fun {source} value => ∀ {target : Ctx} (rename : Renaming source target),
      forceUnder value rfl (.mapped rename) = (forced value).rename rename)
    ?_ ?_ ?_ ?_ ?_ value.size value (Nat.le_refl _)
  · intros
    rfl
  · intro context condition first second firstIH secondIH target rename
    change Phrase.sumCases _ (forceUnder first rfl (.mapped (Renaming.skip .unit rename)))
        (forceUnder second rfl (.mapped (Renaming.skip .unit rename))) =
      (Phrase.sumCases (.ite condition (.inl .unit) (.inr .unit))
        (forceUnder first rfl (.mapped (Renaming.weaken .unit)))
        (forceUnder second rfl (.mapped (Renaming.weaken .unit)))).rename rename
    simp only [phrase_walk, firstIH, secondIH, Phrase.rename_comp]
    rfl
  · intro context left right scrutinee first second firstIH secondIH target rename
    change Phrase.sumCases _ (forceUnder first rfl (.mapped rename.lift))
        (forceUnder second rfl (.mapped rename.lift)) =
      (Phrase.sumCases scrutinee (forced first) (forced second)).rename rename
    simp only [phrase_walk, firstIH, secondIH]
    rfl
  · intro context argument body value bodyIH target rename
    change Phrase.bind (.ret (value.rename rename)) (forceUnder body rfl (.mapped rename.lift)) =
      (Phrase.bind (.ret value) (forced body)).rename rename
    simp only [phrase_walk, bodyIH]
  · intro context value other target rename
    rw [forceUnder_other value other, forced_of_selects value other]
    rfl

theorem forced_ite {context : Ctx} {grade : Grade} {result : Ty} (condition : Val context .bool)
    (first second : Val context (.thunk grade result)) :
    forced (Phrase.ite condition first second) =
      .sumCases (.ite condition (.inl .unit) (.inr .unit)) ((forced first).weaken .unit)
        ((forced second).weaken .unit) := by
  change Phrase.sumCases _ (forceUnder first rfl (.mapped (Renaming.weaken .unit)))
        (forceUnder second rfl (.mapped (Renaming.weaken .unit))) = _
  rw [forceUnder_rename, forceUnder_rename]
  rfl

/-- The value a code returns, or `fallback` when it is no return. -/
def returnedValue {context : Ctx} {grade : Grade} {ty : Ty} :
    Code context grade ty → Val context ty → Val context ty
  | .ret value, _ => value
  | _, fallback => fallback

/-- Sequence after a returned value, given the value's inlining as `inlined`.
A thunk is not bound: the body reads the inlined thunk through `Substitution.push`. Any
other value is sequenced as `otherwise` says, built only then. -/
def bindReturn {source target : Ctx} {right : Grade} {result : Ty} :
    {judgment : Judgment} →
      Phrase source judgment →
      Code target .prob (valueType judgment) →
      (Unit → Code target right result) →
      (∀ {other : Ctx},
        Substitution (valueType judgment :: source) other → Code other right result) →
      Substitution source target →
      Code target right result
  | _, .thunk code, inlined, _, body, substitution =>
      body
        (Substitution.push substitution (returnedValue inlined (.thunk (code.subst substitution))))
  | _, _, _, otherwise, _, _ => otherwise ()

/-- Sequence after a source: a returned thunk through `bindReturn`, and any
other source inlined and bound. -/
def bindSource {source target : Ctx} {right : Grade} {result : Ty} :
    {left : Grade} →
      {first : Ty} →
      Code source left first →
      (Substitution source target → Code target left first) →
      (∀ {other : Ctx}, Substitution (first :: source) other → Code other right result) →
      Substitution source target →
      Code target (Grade.join left right) result
  | _, _, .ret value, inlined, body, substitution =>
      bindReturn value (inlined substitution)
        (fun _ => .bind (inlined substitution) (body substitution.lift)) body substitution
  | _, _, _, inlined, body, substitution => .bind (inlined substitution) (body substitution.lift)

/-- Inline every statically known thunk: substitute along `substitution`,
remove the bind of each returned thunk, and run the code of each thunk a
`force` meets. A thunk's code is inlined where the thunk is built, so the code
a force puts in place holds no known thunk of its own. A state fixed point lifts
the substitution past its state and recursive-continuation binders. -/
def inline :
    {source : Ctx} →
      {judgment : Judgment} →
      Phrase source judgment →
      {target : Ctx} →
      Substitution source target →
      Phrase target judgment
  | _, _, .bind source body, _, substitution =>
      bindSource source (fun substitution => inline source substitution)
        (fun substitution => inline body substitution) substitution
  | _, _, .sumCases scrutinee left right, _, substitution =>
      .sumCases (scrutinee.subst substitution) (inline left substitution.lift)
        (inline right substitution.lift)
  | _, _, .vmap values body, _, substitution =>
      .vmap (values.subst substitution) (inline body substitution.lift)
  | _, _, .ret value, _, substitution => .ret (inline value substitution)
  | _, _, .thunk body, _, substitution => .thunk (inline body substitution)
  | _, _, .lam body, _, substitution => .lam (inline body substitution.lift)
  | _, _, .app function argument, _, substitution =>
      .app (inline function substitution) (inline argument substitution)
  | _, _, .force value, _, substitution =>
      match value with
      | .thunk body => inline body substitution
      | .app function argument =>
          forced (.app (inline function substitution) (inline argument substitution))
      | value => forced (value.subst substitution)
  | _, _, .lift body, _, substitution => .lift (inline body substitution)
  | _, _, .promote body, _, substitution => .promote (inline body substitution)
  | _, _, .fix initial body, _, substitution =>
      .fix (initial.subst substitution)
        (inline body (Substitution.lift (Substitution.lift substitution)))
  | _, _, phrase, _, substitution => phrase.subst substitution
termination_by structural _ _ phrase => phrase

/-- Which variables are bound to a returned thunk, whose image `inline` puts as
a thunk literal. -/
abbrev Known (context : Ctx) := {ty : Ty} → Var context ty → Bool

/-- No variable is known. -/
def Known.none {context : Ctx} : Known context := fun _ => false

/-- Under a binder whose value is not a returned thunk. -/
def Known.lift {context : Ctx} {bound : Ty} (known : Known context) : Known (bound :: context)
  | _, .head => false
  | _, .tail boundVar => known boundVar

/-- Under the binder of a returned thunk. -/
def Known.extend {context : Ctx} {bound : Ty} (known : Known context) : Known (bound :: context)
  | _, .head => true
  | _, .tail boundVar => known boundVar

/-- Under the binder of `source`: known when `source` returns a thunk. -/
def Known.bind {context : Ctx} {left : Grade} {first : Ty} (known : Known context)
    (source : Code context left first) : Known (first :: context) :=
  if returnsThunk source then known.extend else known.lift

/-- A thunk literal, a variable bound to a returned thunk, or a conditional or
value case whose every branch is one. -/
def knownThunk :
    {context : Ctx} → {judgment : Judgment} → Known context → Phrase context judgment → Bool
  | _, _, _, .thunk _ => true
  | _, _, known, .var boundVar => known boundVar
  | _, _, known, .ite _ first second => knownThunk known first && knownThunk known second
  | _, _, known, .valueSumCases _ first second =>
      knownThunk known.lift first && knownThunk known.lift second
  | _, _, _, _ => false
termination_by structural _ _ _ value => value

/-- `plain`, except that a thunk's code may force a known thunk: a thunk
literal, or a variable `known` marks. Binds, code cases, maps, returns and
thunks are read through; every other phrase is `plain`. `inline` leaves such
a phrase plain when the images of the known variables are thunk literals
(`plain_inline`). -/
def Flat :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Known context → Bool → Bool
  | _, _, .var _, _, _ => true
  | _, _, .unit, _, _ => true
  | _, _, .atomEq left right, _, forces => plain left forces && plain right forces
  | _, _, .indexEq left right, _, forces => plain left forces && plain right forces
  | _, _, .indexArith _ left right, _, forces => plain left forces && plain right forces
  | _, _, .literal _ _, _, _ => true
  | _, _, .pair left right, _, forces => plain left forces && plain right forces
  | _, _, .projectFirst child, _, forces => plain child forces
  | _, _, .projectSecond child, _, forces => plain child forces
  | _, _, .inl child, _, forces => plain child forces
  | _, _, .inr child, _, forces => plain child forces
  | _, _, .valueSumCases scrutinee left right, _, forces =>
      plain scrutinee forces && (plain left forces && plain right forces)
  | _, _, .lam body, _, forces => plain body forces
  | _, _, .app function argument, _, forces => plain function forces && plain argument forces
  | _, _, .ite condition left right, _, forces =>
      plain condition forces && (plain left forces && plain right forces)
  | _, _, .binary _ left right, _, forces => plain left forces && plain right forces
  | _, _, .nullary _, _, _ => true
  | _, _, .unary _ child, _, forces => plain child forces
  | _, _, .reduce _ _ child, _, forces => plain child forces
  | _, _, .tabulate body, _, forces => plain body forces
  | _, _, .tensorIndex tensor index, _, forces => plain tensor forces && plain index forces
  | _, _, .dotGeneral _ _ _ lhs rhs, _, forces => plain lhs forces && plain rhs forces
  | _, _, .scatterAdd _ baseTensor indices updates, _, forces =>
      plain baseTensor forces && (plain indices forces && plain updates forces)
  | _, _, .roll child, _, forces => plain child forces
  | _, _, .unroll child _, _, forces => plain child forces
  | _, _, .fold algebra tree _, _, forces => plain algebra forces && plain tree forces
  | _, _, .argsNil, _, _ => true
  | _, _, .argsCons first rest, _, forces => plain first forces && plain rest forces
  | _, _, .ret value, known, forces => Flat value known forces
  | _, _, .prim _ arguments, _, forces => plain arguments forces
  | _, _, .lift _, _, _ => false
  | _, _, .bind source body, known, forces =>
      Flat source known forces && Flat body (known.bind source) forces
  | _, _, .score weight, _, forces => plain weight forces
  | _, _, .sumCases scrutinee left right, known, forces =>
      plain scrutinee forces && (Flat left known.lift forces && Flat right known.lift forces)
  | _, _, .superpose _ body, _, forces => plain body forces
  | _, _, .mem _ _, _, _ => false
  | _, _, .memRec _ _ _ _, _, _ => false
  | _, _, .vmap values body, known, forces => plain values forces && Flat body known.lift forces
  | _, _, .thunk body, known, _ => Flat body known false
  | _, _, .force value, known, forces =>
      Flat value known forces && (forces || knownThunk known value)
  | _, _, .promote _, _, _ => false
  | _, _, .fail, _, _ => false
  | _, _, .fix _ _, _, _ => false
  | _, _, .rankFix _ _ _ _, _, _ => false
  | _, _, .foldM _ _ _, _, _ => false
  | _, _, .normalizeTotal _, _, _ => false
termination_by structural _ _ phrase => phrase

arm_equations Flat

/-- Removing the inserted continuation returns the original step. -/
theorem dropSecond?_stateSource {context : Ctx} {state result : Ty} {grade : Grade}
    (step : Code (state :: context) grade (.sum state result)) :
    PartialRenaming.dropSecond? (Code.stateSource step) = some step := by
  unfold PartialRenaming.dropSecond? Code.stateSource
  rw [PartialRenaming.renameOption_rename step (Renaming.lift (Renaming.weaken _))
      (PartialRenaming.lift PartialRenaming.dropping) (fun boundVar => some boundVar)
      (fun boundVar => by cases boundVar <;> rfl),
    PartialRenaming.renameOption_identity]

mutual

/-- The programs `inline` answers for: `Lowerable`'s shape over flat leaves.
Binds and code cases recurse, a case's scrutinee and a map's values are plain,
and a `recur` is a guarded loop whose attempt never reads the loop's binder. -/
def Inlinable : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .bind source body =>
      (Inlinable source && Inlinable body) || Flat (.bind source body) Known.none true
  | _, _, .sumCases scrutinee left right =>
      plain scrutinee true && (Inlinable left && Inlinable right)
  | _, _, .vmap values body => plain values true && Inlinable body
  | _, _, .lift body => Inlinable body
  | _, _, .promote code => InlinableLoop code
  | _, _, phrase => Flat phrase Known.none true
termination_by structural _ _ phrase => phrase

/-- A state-loop frame whose original step may still contain known thunks. -/
def InlinableLoop : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, (.fix (result := result) initial body) =>
      Fragment.StateLayout (result := result) initial && InlinableBody body
  | _, _, _ => false
termination_by structural _ _ phrase => phrase

/-- The step is independent of `again`, and resumes only through the canonical
tail. This checks a source step before its thunks have been inlined. -/
def InlinableBody : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _ :: _ :: _, _, .bind source continuation =>
      (PartialRenaming.dropSecond? source).isSome && (Inlinable source && Fragment.StateTail continuation)
  | _, _, _ => false
termination_by structural _ _ phrase => phrase

end

/-! ### Arm equations

Each arm of `Inlinable`, `InlinableLoop`, `InlinableBody` and `inline` at its
constructor holds by `rfl`. Proofs rewrite with these, never with the
definitions, so Lean does not generate the definitions' equation lemmas: each
definition ends in a wildcard arm, and its equations need a splitter over every
`Phrase` constructor, which costs seconds per definition. -/

theorem inlinable_bind {context : Ctx} {first result : Ty} {left right : Grade}
    (source : Phrase context (.code left first))
    (body : Phrase (first :: context) (.code right result)) :
    Inlinable (Phrase.bind source body) =
      ((Inlinable source && Inlinable body) || Flat (Phrase.bind source body) Known.none true) :=
  rfl

theorem inlinable_sumCases {context : Ctx} {left right result : Ty} {grade : Grade}
    (scrutinee : Phrase context (.val (.sum left right)))
    (onLeft : Phrase (left :: context) (.code grade result))
    (onRight : Phrase (right :: context) (.code grade result)) :
    Inlinable (Phrase.sumCases scrutinee onLeft onRight) =
      (plain scrutinee true && (Inlinable onLeft && Inlinable onRight)) :=
  rfl

theorem inlinable_vmap {context : Ctx} {shape : Shape} {argument result : Ty} {grade : Grade}
    (values : Phrase context (.val (.tensor shape argument)))
    (body : Phrase (argument :: context) (.code grade result)) :
    Inlinable (Phrase.vmap values body) = (plain values true && Inlinable body) :=
  rfl

theorem inlinable_lift {context : Ctx} {result : Ty} (body : Phrase context (.code .prob result)) :
    Inlinable (Phrase.lift body) = Inlinable body :=
  rfl

theorem inlinable_promote {context : Ctx} {result : Ty}
    (code : Phrase context (.code .sfin result)) :
    Inlinable (Phrase.promote code) = InlinableLoop code :=
  rfl

theorem inlinableLoop_fix {context : Ctx} {state result : Ty}
    (initial : Phrase context (.val state))
    (body : Phrase (state :: .arrow state (.thunk .sfin result) :: context) (.code .sfin result)) :
    InlinableLoop (Phrase.fix initial body) =
      (Fragment.StateLayout (result := result) initial && InlinableBody body) :=
  rfl

theorem inlinableBody_bind {context : Ctx} {state again first result : Ty} {left right : Grade}
    (source : Phrase (state :: again :: context) (.code left first))
    (continuation : Phrase (first :: state :: again :: context) (.code right result)) :
    InlinableBody (Phrase.bind source continuation) =
      ((PartialRenaming.dropSecond? source).isSome && (Inlinable source && Fragment.StateTail continuation)) :=
  rfl

theorem inline_sumCases {source target : Ctx} {left right result : Ty} {grade : Grade}
    (scrutinee : Phrase source (.val (.sum left right)))
    (onLeft : Phrase (left :: source) (.code grade result))
    (onRight : Phrase (right :: source) (.code grade result))
    (substitution : Substitution source target) :
    inline (Phrase.sumCases scrutinee onLeft onRight) substitution =
      .sumCases (scrutinee.subst substitution) (inline onLeft substitution.lift)
        (inline onRight substitution.lift) :=
  rfl

theorem inline_vmap {source target : Ctx} {shape : Shape} {argument result : Ty} {grade : Grade}
    (values : Phrase source (.val (.tensor shape argument)))
    (body : Phrase (argument :: source) (.code grade result))
    (substitution : Substitution source target) :
    inline (Phrase.vmap values body) substitution =
      .vmap (values.subst substitution) (inline body substitution.lift) :=
  rfl

theorem inline_force {source target : Ctx} {grade : Grade} {result : Ty}
    (value : Phrase source (.val (.thunk grade result)))
    (substitution : Substitution source target) :
    inline (Phrase.force value) substitution = forced (inline value substitution) := by
  cases value <;> rfl

theorem inline_ret {source target : Ctx} {ty : Ty} (value : Phrase source (.val ty))
    (substitution : Substitution source target) :
    inline (Phrase.ret value) substitution = .ret (inline value substitution) :=
  rfl

theorem inline_thunk {source target : Ctx} {grade : Grade} {result : Ty}
    (body : Phrase source (.code grade result)) (substitution : Substitution source target) :
    inline (Phrase.thunk body) substitution = .thunk (inline body substitution) :=
  rfl

theorem inline_lam {source target : Ctx} {argument result : Ty}
    (body : Val (argument :: source) result) (substitution : Substitution source target) :
    inline (.lam body) substitution = .lam (inline body substitution.lift) :=
  rfl

theorem inline_app {source target : Ctx} {argument result : Ty}
    (function : Val source (.arrow argument result)) (value : Val source argument)
    (substitution : Substitution source target) :
    inline (.app function value) substitution =
      .app (inline function substitution) (inline value substitution) :=
  rfl

theorem inline_lift {source target : Ctx} {result : Ty} (body : Phrase source (.code .prob result))
    (substitution : Substitution source target) :
    inline (Phrase.lift body) substitution = .lift (inline body substitution) :=
  rfl

theorem inline_promote {source target : Ctx} {result : Ty}
    (body : Phrase source (.code .sfin result)) (substitution : Substitution source target) :
    inline (Phrase.promote body) substitution = .promote (inline body substitution) :=
  rfl

theorem inline_fix {source target : Ctx} {state result : Ty} (initial : Phrase source (.val state))
    (body : Phrase (state :: .arrow state (.thunk .sfin result) :: source) (.code .sfin result))
    (substitution : Substitution source target) :
    inline (Phrase.fix initial body) substitution =
      .fix (initial.subst substitution)
        (inline body (Substitution.lift (Substitution.lift substitution))) :=
  rfl

/-- What `inline` holds for each variable: a charge that bounds its image's
size and the work of building it, and the binders entered since the image was
placed, each of which weakens the image once more at every lookup. -/
abbrev Images (context : Ctx) := {ty : Ty} → Var context ty → Nat × Nat

/-- Every variable stands for itself. -/
def Images.id {context : Ctx} : Images context := fun _ => (1, 0)

/-- A new newest variable with `image`, as `Substitution.push` puts it. -/
def Images.extend {context : Ctx} {bound : Ty} (image : Nat × Nat) (images : Images context) :
    Images (bound :: context)
  | _, .head => image
  | _, .tail boundVar => images boundVar

/-- Under a binder the new variable stands for itself, and every other image is
weakened once more at each lookup (`Substitution.lift`). -/
def Images.lift {context : Ctx} {bound : Ty} (images : Images context) : Images (bound :: context)
  | _, .head => (1, 0)
  | _, .tail boundVar => ((images boundVar).1, (images boundVar).2 + 1)

structure ForcedWork where
  nodes : Nat
  visits : Nat
  renames : Nat
  allocations : Nat
  deriving Repr

def ForcedWork.work (cost : ForcedWork) : Nat := cost.visits + cost.renames + cost.allocations

def ForcedWork.read (cost : ForcedWork) (pending : Bool) (nodes : Nat) : ForcedWork :=
  if pending then
    { cost with renames := cost.renames + nodes, allocations := cost.allocations + nodes }
  else cost

structure ValueWork where
  nodes : Nat
  forceIn : Bool → ForcedWork
  lambdaBody : Option (Bool → ForcedWork) := none
  unknownLambda : Bool := false

def ValueWork.forced (value : ValueWork) (_ : Unit) : ForcedWork := value.forceIn false

def ValueWork.neutral (nodes : Nat) : ValueWork :=
  ⟨nodes, (fun pending => (ForcedWork.mk (nodes + 1) 1 0 1).read pending nodes), none, false⟩

def ValueWork.unknown (nodes : Nat) : ValueWork :=
  ⟨nodes,
    (fun pending =>
      if nodes ≤ 2 then (ValueWork.neutral nodes).forceIn pending
      else ⟨6 * nodes + 1, nodes + 1, nodes, 6 * nodes + 1⟩),
    none, decide (2 ≤ nodes)⟩

structure WorkSummary where
  value : ValueWork
  visits : Nat
  allocations : Nat
  returned : Option ValueWork := none

def WorkSummary.charge (cost : WorkSummary) : Nat :=
  max cost.visits (max cost.allocations cost.value.nodes)

structure ImageWork where
  value : ValueWork
  depth : Nat
  lookupVisits : Nat
  lookupAllocations : Nat

abbrev WorkImages (context : Ctx) := {ty : Ty} → Var context ty → ImageWork

def WorkImages.ofImages {context : Ctx} (images : Images context) : WorkImages context :=
  fun boundVar =>
    let image := images boundVar
    ⟨ValueWork.unknown image.1, image.2, image.1, image.1⟩

def WorkImages.lift {context : Ctx} {bound : Ty} (images : WorkImages context) :
    WorkImages (bound :: context)
  | _, .head => ⟨ValueWork.neutral 1, 0, 1, 1⟩
  | _, .tail boundVar => { images boundVar with depth := (images boundVar).depth + 1 }

def WorkImages.extend {context : Ctx} {bound : Ty} (image : ValueWork)
    (images : WorkImages context) : WorkImages (bound :: context)
  | _, .head => ⟨image, 0, 1, 0⟩
  | _, .tail boundVar => images boundVar

inductive WorkMode where
  | substitute
  | inline
  deriving DecidableEq

abbrev WorkReader (context : Ctx) (judgment : Judgment) (_ : Phrase context judgment) :=
  WorkMode → WorkImages context → WorkSummary

def WorkSummary.node (childrenNodes childrenWork childrenAllocations : Nat) : WorkSummary :=
  ⟨ValueWork.neutral (childrenNodes + 1), childrenWork + 1, childrenAllocations + 1, none⟩

def WorkSummary.unary (child : WorkSummary) : WorkSummary :=
  .node child.value.nodes child.visits child.allocations

def WorkSummary.binary (first second : WorkSummary) : WorkSummary :=
  .node (first.value.nodes + second.value.nodes) (first.visits + second.visits)
    (first.allocations + second.allocations)

def WorkSummary.ternary (first second third : WorkSummary) : WorkSummary :=
  .node (first.value.nodes + second.value.nodes + third.value.nodes)
    (first.visits + second.visits + third.visits)
    (first.allocations + second.allocations + third.allocations)

def WorkSummary.fallback (mode : WorkMode) (cost : WorkSummary) : WorkSummary :=
  { cost with visits := cost.visits + if mode = .inline then 1 else 0 }

def WorkSummary.thunk (body : WorkSummary) : WorkSummary :=
  ⟨⟨body.value.nodes + 1,
    (fun pending => (ForcedWork.mk body.value.nodes 1 0 0).read pending body.value.nodes),
    none, false⟩, body.visits + 1,
    body.allocations + 1, none⟩

def WorkSummary.lam (body : WorkSummary) : WorkSummary :=
  ⟨{ ValueWork.neutral (body.value.nodes + 1) with lambdaBody := some body.value.forceIn },
    body.visits + 1, body.allocations + 1, none⟩

def WorkSummary.app (function argument : WorkSummary) : WorkSummary :=
  let nodes := function.value.nodes + argument.value.nodes + 1
  let forceIn := fun pending =>
    match function.value.lambdaBody with
    | some body =>
        let after := body pending
        (ForcedWork.mk (argument.value.nodes + after.nodes + 2) (after.visits + 1)
          after.renames (after.allocations + 2)).read pending argument.value.nodes
    | none =>
        if function.value.unknownLambda then (ValueWork.unknown nodes).forceIn pending
        else (ValueWork.neutral nodes).forceIn pending
  ⟨⟨nodes, forceIn, none, false⟩, function.visits + argument.visits + 1,
    function.allocations + argument.allocations + 1, none⟩

def WorkSummary.ite (condition first second : WorkSummary) : WorkSummary :=
  let forceIn := fun pending =>
    let left := first.value.forceIn true
    let right := second.value.forceIn true
    (ForcedWork.mk (condition.value.nodes + left.nodes + right.nodes + 6)
      (left.visits + right.visits + 1) (left.renames + right.renames)
      (left.allocations + right.allocations + 6)).read pending condition.value.nodes
  ⟨⟨condition.value.nodes + first.value.nodes + second.value.nodes + 1, forceIn, none, false⟩,
    condition.visits + first.visits + second.visits + 1,
    condition.allocations + first.allocations + second.allocations + 1, none⟩

def WorkSummary.valueCases (scrutinee first second : WorkSummary) : WorkSummary :=
  let forceIn := fun pending =>
    let left := first.value.forceIn pending
    let right := second.value.forceIn pending
    (ForcedWork.mk (scrutinee.value.nodes + left.nodes + right.nodes + 1)
      (left.visits + right.visits + 1) (left.renames + right.renames)
      (left.allocations + right.allocations + 1)).read pending scrutinee.value.nodes
  ⟨⟨scrutinee.value.nodes + first.value.nodes + second.value.nodes + 1, forceIn, none, false⟩,
    scrutinee.visits + first.visits + second.visits + 1,
    scrutinee.allocations + first.allocations + second.allocations + 1, none⟩

def workAlgebra : Phrase.Algebra WorkReader where
  var boundVar := fun mode images =>
    let image := images boundVar
    { value := image.value,
      visits := image.lookupVisits +
        image.value.nodes * image.depth +
        if mode = .inline then 1 else 0,
      allocations := image.lookupAllocations + image.value.nodes * image.depth }
  unit := fun mode _ => (WorkSummary.node 0 0 0).fallback mode
  literal _ _ := fun mode _ => (WorkSummary.node 0 0 0).fallback mode
  nullary _ := fun mode _ => (WorkSummary.node 0 0 0).fallback mode
  argsNil := fun mode _ => (WorkSummary.node 0 0 0).fallback mode
  fail := fun mode _ => (WorkSummary.node 0 0 0).fallback mode
  atomEq _ _ left right := fun mode images =>
    (WorkSummary.binary (left .substitute images) (right .substitute images)).fallback mode
  indexEq _ _ left right := fun mode images =>
    (WorkSummary.binary (left .substitute images) (right .substitute images)).fallback mode
  indexArith _ _ _ left right := fun mode images =>
    (WorkSummary.binary (left .substitute images) (right .substitute images)).fallback mode
  pair _ _ left right := fun mode images =>
    (WorkSummary.binary (left .substitute images) (right .substitute images)).fallback mode
  projectFirst _ child := fun mode images =>
    (WorkSummary.unary (child .substitute images)).fallback mode
  projectSecond _ child := fun mode images =>
    (WorkSummary.unary (child .substitute images)).fallback mode
  inl _ child := fun mode images => (WorkSummary.unary (child .substitute images)).fallback mode
  inr _ child := fun mode images => (WorkSummary.unary (child .substitute images)).fallback mode
  valueSumCases _ _ _ scrutinee left right := fun mode images =>
    (WorkSummary.valueCases (scrutinee .substitute images) (left .substitute images.lift)
        (right .substitute images.lift)).fallback
      mode
  lam _ body := fun mode images => .lam (body mode images.lift)
  app _ _ function argument := fun mode images => .app (function mode images) (argument mode images)
  ite _ _ _ condition left right := fun mode images =>
    (WorkSummary.ite (condition .substitute images) (left .substitute images)
        (right .substitute images)).fallback
      mode
  binary _ _ _ left right := fun mode images =>
    (WorkSummary.binary (left .substitute images) (right .substitute images)).fallback mode
  unary _ _ child := fun mode images => (WorkSummary.unary (child .substitute images)).fallback mode
  reduce _ _ _ child := fun mode images =>
    (WorkSummary.unary (child .substitute images)).fallback mode
  tabulate _ body := fun mode images =>
    (WorkSummary.unary (body .substitute images.lift)).fallback mode
  tensorIndex _ _ tensor index := fun mode images =>
    (WorkSummary.binary (tensor .substitute images) (index .substitute images)).fallback mode
  dotGeneral _ _ _ _ _ lhs rhs := fun mode images =>
    (WorkSummary.binary (lhs .substitute images) (rhs .substitute images)).fallback mode
  scatterAdd _ _ _ _ baseTensor indices updates := fun mode images =>
    (WorkSummary.ite (baseTensor .substitute images) (indices .substitute images)
        (updates .substitute images)).fallback
      mode
  roll _ child := fun mode images => (WorkSummary.unary (child .substitute images)).fallback mode
  unroll _ _ child := fun mode images =>
    (WorkSummary.unary (child .substitute images)).fallback mode
  fold _ _ _ algebra tree := fun mode images =>
    (WorkSummary.binary (algebra .substitute images) (tree .substitute images)).fallback mode
  argsCons _ _ first rest := fun mode images =>
    (WorkSummary.binary (first .substitute images) (rest .substitute images)).fallback mode
  ret _ value := fun mode images =>
    let child := value mode images
    { WorkSummary.unary child with returned := some child.value }
  prim _ _ arguments := fun mode images =>
    (WorkSummary.unary (arguments .substitute images)).fallback mode
  lift _ body := fun mode images => .unary (body mode images)
  bind source _ sourceCost body := fun mode images =>
    let first := sourceCost mode images
    if mode = .inline && returnsThunk source then
      let image := match first.returned with
        | some value => value
        | none => ValueWork.unknown first.charge
      let after := body mode (images.extend image)
      { after with
        visits := first.visits + after.visits + 1,
        allocations := first.allocations + after.allocations }
    else .binary first (body mode images.lift)
  score _ weight := fun mode images => (WorkSummary.unary (weight .substitute images)).fallback mode
  normalizeTotal _ body := fun mode images =>
    (WorkSummary.unary (body .substitute images)).fallback mode
  promote _ body := fun mode images => .unary (body mode images)
  fix _ _ initial body := fun mode images =>
    .binary (initial .substitute images) (body mode (WorkImages.lift (WorkImages.lift images)))
  foldM _ _ _ initial step rows := fun mode images =>
    (WorkSummary.ternary (initial .substitute images)
        (step .substitute (WorkImages.lift (WorkImages.lift images))) (rows .substitute images)).fallback
      mode
  sumCases _ _ _ scrutinee left right := fun mode images =>
    .ternary (scrutinee .substitute images) (left mode images.lift) (right mode images.lift)
  superpose _ _ body := fun mode images =>
    (WorkSummary.unary (body .substitute images.lift)).fallback mode
  mem _ _ body := fun mode images =>
    (WorkSummary.unary (body .substitute images.lift)).fallback mode
  memRec _ _ _ _ rank body := fun mode images =>
    (WorkSummary.binary (rank .substitute (WorkImages.ofImages Images.id))
      (body .substitute (WorkImages.lift (WorkImages.lift images)))).fallback mode
  rankFix _ _ _ _ rank initial body := fun mode images =>
    (WorkSummary.ternary (rank .substitute (WorkImages.ofImages Images.id))
      (initial .substitute images)
      (body .substitute (WorkImages.lift (WorkImages.lift images)))).fallback mode
  vmap _ _ values body := fun mode images =>
    .binary (values .substitute images) (body mode images.lift)
  thunk _ body := fun mode images => .thunk (body mode images)
  force original value := fun mode images =>
    if mode = .substitute then .unary (value mode images)
    else if isThunk original then
      let child := value .inline images
      { value := ValueWork.neutral (child.value.forced ()).nodes,
        visits := child.visits + 1,
        allocations := child.allocations - 1 }
    else
      let child := match original with
        | .app _ _ => value .inline images
        | _ => value .substitute images
      let forced := child.value.forced ()
      { value := ValueWork.neutral forced.nodes,
        visits := child.visits + forced.visits + forced.renames + 1,
        allocations := child.allocations + forced.allocations }

def workSummary {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment)
    (mode : WorkMode) (images : WorkImages context) : WorkSummary :=
  Phrase.walk workAlgebra phrase mode images

def substWork {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment)
    (images : Images context) : Nat :=
  (workSummary phrase .substitute (WorkImages.ofImages images)).charge

def inlineWork {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment)
    (images : Images context) : Nat :=
  (workSummary phrase .inline (WorkImages.ofImages images)).charge

/-- The ceiling on the inliner's structural work and output model. The charge
is the maximum of its Phrase visits, allocated Phrase constructors, and output
nodes. Substitution, conditional weakening, and erased images are included.
`prepare` checks the charge before constructing an expansion. The whole-inliner
bound is tested by the pins, not proved; it is not an elapsed-time or exact
instruction bound. The instrumenter's raw Phrase recursion exists only in tests;
production accounting uses the shared source fold. The memory the runtime
compiles in still decides what runs. -/
def inlineNodes : Nat := 2 ^ 16

/-- The program the lowering emits: the code itself when the lowering accepts
it, else its inlining when the code is `Inlinable` and the inlining's charge fits
`inlineNodes`, else the code, which the lowering then refuses. -/
def prepare {context : Ctx} {grade : Grade} {ty : Ty} (code : Code context grade ty) :
    Code context grade ty :=
  if Fragment.Lowerable code then code
  else if Inlinable code && inlineWork code Images.id ≤ inlineNodes then inline code Substitution.id
  else code

/-- Everything the lowering accepts is prepared as itself. -/
@[trust_claim] theorem prepare_of_lowerable {context : Ctx} {grade : Grade} {ty : Ty}
    {code : Code context grade ty} (lowerable : Fragment.Lowerable code = true) :
    prepare code = code := by
  simp [prepare, lowerable]

/-- What `prepare` hands the lowering: the code, or the inlining of an
`Inlinable` code. -/
theorem prepare_cases {context : Ctx} {grade : Grade} {ty : Ty} (code : Code context grade ty) :
    prepare code = code ∨ (Inlinable code = true ∧ prepare code = inline code Substitution.id) := by
  by_cases lowerable : Fragment.Lowerable code = true
  · exact Or.inl (prepare_of_lowerable lowerable)
  · by_cases inlinable : Inlinable code = true
    · by_cases fits : inlineWork code Images.id ≤ inlineNodes
      · exact Or.inr ⟨inlinable, by simp [prepare, lowerable, inlinable, fits]⟩
      · exact Or.inl (by simp [prepare, lowerable, inlinable, fits])
    · exact Or.inl (by simp [prepare, lowerable, inlinable])

/-! ### Plain phrases -/

theorem plain_mono {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    plain phrase false = true → ∀ forces, plain phrase forces = true := by
  induction phrase <;>
    intro plainPhrase forces <;>
    revert plainPhrase <;>
    simp only [plain, Bool.and_eq_true, Bool.false_and, Bool.false_eq_true, false_implies, and_imp,
      implies_true] <;>
    intros <;>
    (try repeat' apply And.intro) <;>
    solve_by_elim only [*]

theorem plain_rename {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment)
    {target : Ctx} (rename : Renaming source target) (forces : Bool) :
    plain (phrase.rename rename) forces = plain phrase forces := by
  induction phrase generalizing target forces <;> simp_all only [phrase_walk, plain]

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
    (images : ImagesPlain substitution) : ImagesPlain (Substitution.push substitution value) := by
  intro ty boundVar
  cases boundVar with
  | head => exact plainValue
  | tail boundVar => exact images boundVar

theorem plain_subst {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment) :
    ∀ {target : Ctx} (substitution : Substitution source target),
      ImagesPlain substitution →
        ∀ forces, plain phrase forces = true → plain (phrase.subst substitution) forces = true := by
  induction phrase <;>
    intro target substitution images forces plainPhrase <;>
    revert plainPhrase <;>
    simp only [plain, phrase_walk, Bool.and_eq_true, Bool.false_eq_true, false_implies, and_imp,
      implies_true] <;>
    intros <;>
    (try repeat' apply And.intro) <;>
    solve_by_elim only [*, ImagesPlain.lift, plain_mono]

theorem plain_forced {context : Ctx} {grade : Grade} {result : Ty}
    (value : Val context (.thunk grade result)) (plainValue : plain value true = true) :
    plain (forced value) true = true := by
  revert plainValue
  refine forced_induction (fun value => plain value true = true → plain (forced value) true = true)
    ?_ ?_ ?_ ?_ ?_ value.size value (Nat.le_refl _)
  · intro context body plainValue
    simp only [plain] at plainValue
    exact plain_mono _ plainValue true
  · intro context condition first second firstIH secondIH plainValue
    simp only [plain, Bool.and_eq_true] at plainValue
    rw [forced_ite]
    simp only [plain, Phrase.weaken, plain_rename, Bool.and_eq_true, Bool.and_true]
    exact ⟨plainValue.1, firstIH plainValue.2.1, secondIH plainValue.2.2⟩
  · intro context left right scrutinee first second firstIH secondIH plainValue
    simp only [plain, Bool.and_eq_true] at plainValue
    rw [forced_valueSumCases]
    simp only [plain, Bool.and_eq_true]
    exact ⟨plainValue.1, firstIH plainValue.2.1, secondIH plainValue.2.2⟩
  · intro context argument body value bodyIH plainValue
    simp only [plain, Bool.and_eq_true] at plainValue
    rw [forced_app_lam]
    simp only [plain, Bool.and_eq_true]
    exact ⟨plainValue.2, bodyIH plainValue.1⟩
  · intro context value other plainValue
    rw [forced_of_selects value other]
    simp only [plain, Bool.true_and]
    exact plainValue

/-! ### Returned thunks -/

/-- A returned thunk is inlined into the body it binds. -/
theorem inline_returned {source target : Ctx} {grade right : Grade} {ty result : Ty}
    (code : Code source grade ty) (body : Code (.thunk grade ty :: source) right result)
    (substitution : Substitution source target) :
    inline (Phrase.bind (Phrase.ret (Phrase.thunk code)) body) substitution =
      inline body (Substitution.push substitution (.thunk (inline code substitution))) :=
  rfl

/-- Any other source is inlined and bound. -/
theorem inline_bind {source target : Ctx} {left right : Grade} {first result : Ty}
    (code : Code source left first) (body : Code (first :: source) right result)
    (substitution : Substitution source target) (notThunk : returnsThunk code = false) :
    inline (Phrase.bind code body) substitution =
      .bind (inline code substitution) (inline body substitution.lift) := by
  cases code <;>
    first
      | rfl
      | (rename_i value; cases value <;> first
          | rfl
          | exact absurd notThunk fun same => Bool.false_ne_true same.symm)

/-- A returned thunk, at its shape. -/
theorem returned_of_returnsThunk {source : Ctx} {left : Grade} {first : Ty}
    {code : Code source left first} (returned : returnsThunk code = true) :
    ∃ (grade : Grade) (ty : Ty) (_ : first = .thunk grade ty) (body : Code source grade ty),
      left = .prob ∧ HEq code (Phrase.ret (Phrase.thunk body)) := by
  cases code <;>
    first
      | exact absurd returned Bool.false_ne_true
      | (rename_i value; cases value <;> first
          | exact ⟨_, _, rfl, _, rfl, HEq.rfl⟩
          | exact absurd returned Bool.false_ne_true)

/-- A source whose type is not a thunk's returns none. -/
theorem returnsThunk_eq_false {source : Ctx} {left : Grade} {first : Ty}
    (code : Code source left first) (notThunk : ∀ grade ty, first ≠ .thunk grade ty) :
    returnsThunk code = false := by
  cases code <;>
    first
      | rfl
      | (rename_i value; cases value <;> first
          | rfl
          | exact (notThunk _ _ rfl).elim)

theorem returnsThunk_rename {source target : Ctx} {left : Grade} {first : Ty}
    (code : Code source left first) (rename : Renaming source target) :
    returnsThunk (code.rename rename) = returnsThunk code := by
  cases code <;>
    first
      | rfl
      | (rename_i value; cases value <;> rfl)

/-! ### Flat phrases -/

theorem Known.bind_returned {context : Ctx} {grade : Grade} {ty : Ty} (known : Known context)
    (code : Code context grade ty) :
    @Eq (Known (.thunk grade ty :: context)) (known.bind (Phrase.ret (Phrase.thunk code)))
      known.extend :=
  rfl

theorem Known.bind_of_notThunk {context : Ctx} {left : Grade} {first : Ty} (known : Known context)
    (source : Code context left first) (notThunk : returnsThunk source = false) :
    @Eq (Known (first :: context)) (known.bind source) known.lift := by
  simp only [Known.bind, notThunk, Bool.false_eq_true, ↓reduceIte]

theorem isThunk_rename {source target : Ctx} {judgment : Judgment} (value : Phrase source judgment)
    (rename : Renaming source target) : isThunk (value.rename rename) = isThunk value := by
  cases value <;> rfl

theorem knownThunk_rename {source target : Ctx} {grade : Grade} {result : Ty}
    (value : Val source (.thunk grade result)) (rename : Renaming source target)
    (known : Known source) (renamed : Known target)
    (agrees : ∀ {ty : Ty} (boundVar : Var source ty), renamed (rename boundVar) = known boundVar) :
    knownThunk renamed (value.rename rename) = knownThunk known value := by
  revert target known renamed
  refine forced_induction
    (fun {source} value =>
      ∀ {target : Ctx} (rename : Renaming source target) (known : Known source)
        (renamed : Known target),
        (∀ {ty : Ty} (boundVar : Var source ty), renamed (rename boundVar) = known boundVar) →
          knownThunk renamed (value.rename rename) = knownThunk known value)
    ?_ ?_ ?_ ?_ ?_ value.size value (Nat.le_refl _)
  · intro context body target rename known renamed agrees
    rfl
  · intro context condition first second firstIH secondIH target rename known renamed agrees
    simp only [phrase_walk, knownThunk, firstIH rename known renamed agrees,
      secondIH rename known renamed agrees]
  · intro context left right scrutinee first second firstIH secondIH target rename known renamed
      agrees
    have lifted : ∀ {bound ty : Ty} (boundVar : Var (bound :: context) ty),
        Known.lift renamed (Renaming.lift rename boundVar) = Known.lift known boundVar := by
      intro bound ty boundVar
      cases boundVar with
      | head => rfl
      | tail boundVar => exact agrees boundVar
    simp only [phrase_walk, knownThunk, firstIH _ _ _ lifted, secondIH _ _ _ lifted]
  · intro context argument body value bodyIH target rename known renamed agrees
    rfl
  · intro context value other target rename known renamed agrees
    cases value <;>
      first
        | rfl
        | exact agrees _
        | exact absurd other (by simp [selects])

set_option linter.unnecessarySimpa false in
theorem flat_of_plain {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    ∀ (known : Known context) forces,
      plain phrase forces = true → Flat phrase known forces = true := by
  induction phrase with
  | bind source body sourceIH bodyIH =>
      intro known forces plainPhrase
      simp only [plain, Flat, Bool.and_eq_true] at plainPhrase ⊢
      exact ⟨sourceIH known forces plainPhrase.1, bodyIH _ forces plainPhrase.2⟩
  | sumCases scrutinee left right _ leftIH rightIH =>
      intro known forces plainPhrase
      simp only [plain, Flat, Bool.and_eq_true] at plainPhrase ⊢
      exact ⟨plainPhrase.1, leftIH _ forces plainPhrase.2.1, rightIH _ forces plainPhrase.2.2⟩
  | vmap values body _ bodyIH =>
      intro known forces plainPhrase
      simp only [plain, Flat, Bool.and_eq_true] at plainPhrase ⊢
      exact ⟨plainPhrase.1, bodyIH _ forces plainPhrase.2⟩
  | ret value valueIH =>
      intro known forces plainPhrase
      simp only [plain, Flat] at plainPhrase ⊢
      exact valueIH known forces plainPhrase
  | thunk body bodyIH =>
      intro known forces plainPhrase
      simp only [plain, Flat] at plainPhrase ⊢
      exact bodyIH known false plainPhrase
  | force value valueIH =>
      intro known forces plainPhrase
      simp only [plain, Flat, Bool.and_eq_true] at plainPhrase ⊢
      obtain ⟨rfl, plainValue⟩ := plainPhrase
      exact ⟨valueIH known true plainValue, rfl⟩
  | _ =>
      intro known forces plainPhrase
      simpa only [plain, Flat] using plainPhrase

theorem flat_rename {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment) :
    ∀ {target : Ctx} (rename : Renaming source target) (known : Known source)
      (renamed : Known target),
      (∀ {ty : Ty} (boundVar : Var source ty), renamed (rename boundVar) = known boundVar) →
        ∀ forces, Flat (phrase.rename rename) renamed forces = Flat phrase known forces := by
  induction phrase with
  | bind source body sourceIH bodyIH =>
      intro target rename known renamed agrees forces
      simp only [phrase_walk, Flat]
      rw [sourceIH rename known renamed agrees forces]
      congr 1
      apply bodyIH
      intro ty boundVar
      simp only [Known.bind, returnsThunk_rename]
      cases returnsThunk source <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;>
        cases boundVar <;>
        first | rfl | exact agrees _
  | sumCases scrutinee left right _ leftIH rightIH =>
      intro target rename known renamed agrees forces
      simp only [phrase_walk, Flat, plain_rename]
      rw [leftIH _ known.lift renamed.lift
          (fun boundVar => by cases boundVar <;> first | rfl | exact agrees _),
        rightIH _ known.lift renamed.lift
          (fun boundVar => by cases boundVar <;> first | rfl | exact agrees _)]
  | vmap values body _ bodyIH =>
      intro target rename known renamed agrees forces
      simp only [phrase_walk, Flat, plain_rename]
      rw [bodyIH _ known.lift renamed.lift
          (fun boundVar => by cases boundVar <;> first | rfl | exact agrees _)]
  | ret value valueIH =>
      intro target rename known renamed agrees forces
      simp only [phrase_walk, Flat]
      exact valueIH rename known renamed agrees forces
  | thunk body bodyIH =>
      intro target rename known renamed agrees forces
      simp only [phrase_walk, Flat]
      exact bodyIH rename known renamed agrees false
  | force value valueIH =>
      intro target rename known renamed agrees forces
      simp only [phrase_walk, Flat, valueIH rename known renamed agrees forces,
        knownThunk_rename value rename known renamed agrees]
  | _ =>
      intro target rename known renamed agrees forces
      simp only [phrase_walk, Flat, plain_rename]

/-- The images of the known variables are thunk literals. -/
def KnownImages {source target : Ctx} (known : Known source)
    (substitution : Substitution source target) : Prop :=
  ∀ {ty : Ty} (boundVar : Var source ty),
    known boundVar = true → isThunk (substitution boundVar) = true

theorem KnownImages.none {source target : Ctx} (substitution : Substitution source target) :
    KnownImages Known.none substitution :=
  fun _ unknown => absurd unknown Bool.false_ne_true

theorem KnownImages.lift {source target : Ctx} {bound : Ty} {known : Known source}
    {substitution : Substitution source target} (images : KnownImages known substitution) :
    KnownImages (Known.lift (bound := bound) known) substitution.lift := by
  intro ty boundVar knownVar
  cases boundVar with
  | head => exact absurd knownVar Bool.false_ne_true
  | tail boundVar =>
      show isThunk ((substitution boundVar).rename (Renaming.weaken bound)) = true
      rw [isThunk_rename]
      exact images boundVar knownVar

theorem KnownImages.extend {source target : Ctx} {grade : Grade} {result : Ty}
    {known : Known source} {substitution : Substitution source target}
    (code : Code target grade result) (images : KnownImages known substitution) :
    KnownImages known.extend (Substitution.push substitution (Phrase.thunk code)) := by
  intro ty boundVar knownVar
  cases boundVar with
  | head => rfl
  | tail boundVar => exact images boundVar knownVar

/-- Forcing a plain thunk literal runs plain code. -/
theorem plain_forced_literal {context : Ctx} {grade : Grade} {result : Ty}
    (image : Val context (.thunk grade result)) (literal : isThunk image = true)
    (plainImage : plain image false = true) (forces : Bool) :
    plain (forced image) forces = true := by
  cases image <;>
    first
      | (simp only [plain] at plainImage; exact plain_mono _ plainImage forces)
      | (simp [isThunk] at literal)

/-- Forcing a plain substituted known thunk runs plain code: each branch it
selects is a thunk literal or the image of a known variable. -/
theorem plain_forced_subst {source : Ctx} {grade : Grade} {result : Ty}
    (value : Val source (.thunk grade result)) :
    ∀ {target : Ctx} {known : Known source} {substitution : Substitution source target},
      ImagesPlain substitution →
        KnownImages known substitution →
        knownThunk known value = true →
        plain (value.subst substitution) false = true →
        ∀ forces, plain (forced (value.subst substitution)) forces = true := by
  refine forced_induction
    (fun {source} value =>
      ∀ {target : Ctx} {known : Known source} {substitution : Substitution source target},
        ImagesPlain substitution →
          KnownImages known substitution →
          knownThunk known value = true →
          plain (value.subst substitution) false = true →
          ∀ forces, plain (forced (value.subst substitution)) forces = true)
    ?_ ?_ ?_ ?_ ?_ value.size value (Nat.le_refl _)
  · intro context body target known substitution images knownImages knownValue plainValue forces
    simp only [phrase_walk, plain] at plainValue
    simp only [phrase_walk, forced_thunk]
    exact plain_mono _ plainValue forces
  · intro context condition first second firstIH secondIH target known substitution images
      knownImages knownValue plainValue forces
    simp only [knownThunk, Bool.and_eq_true] at knownValue
    simp only [phrase_walk, plain, Bool.and_eq_true] at plainValue
    simp only [phrase_walk, forced_ite, plain, Phrase.weaken, plain_rename, Bool.and_eq_true,
      Bool.and_true]
    exact ⟨plain_mono _ plainValue.1 forces,
      firstIH images knownImages knownValue.1 plainValue.2.1 forces,
      secondIH images knownImages knownValue.2 plainValue.2.2 forces⟩
  · intro context left right scrutinee first second firstIH secondIH target known substitution
      images knownImages knownValue plainValue forces
    simp only [knownThunk, Bool.and_eq_true] at knownValue
    simp only [phrase_walk, plain, Bool.and_eq_true] at plainValue
    simp only [phrase_walk, forced_valueSumCases, plain, Bool.and_eq_true]
    exact ⟨plain_mono _ plainValue.1 forces,
      firstIH images.lift knownImages.lift knownValue.1 plainValue.2.1 forces,
      secondIH images.lift knownImages.lift knownValue.2 plainValue.2.2 forces⟩
  · intro context argument body value bodyIH target known substitution images knownImages
      knownValue plainValue forces
    cases knownValue
  · intro context value other target known substitution images knownImages knownValue
      plainValue forces
    cases value
    case var boundVar =>
        exact plain_forced_literal _ (knownImages boundVar knownValue) (images boundVar) forces
    all_goals first
      | exact absurd knownValue Bool.false_ne_true
      | exact absurd other (by simp [selects])

/-- Forcing a plain known thunk's inlining runs plain code. -/
theorem plain_forced_known {source target : Ctx} {grade : Grade} {result : Ty}
    {known : Known source} {substitution : Substitution source target}
    (value : Val source (.thunk grade result)) (images : ImagesPlain substitution)
    (knownImages : KnownImages known substitution) (knownValue : knownThunk known value = true)
    (plainValue : plain (inline value substitution) false = true) (forces : Bool) :
    plain (forced (inline value substitution)) forces = true := by
  cases value
  case thunk body =>
      rw [inline_thunk] at plainValue ⊢
      simp only [plain] at plainValue
      exact plain_mono _ plainValue forces
  case app function argument => cases knownValue
  all_goals exact plain_forced_subst _ images knownImages knownValue plainValue forces

/-! ### Renaming -/

private abbrev RenamesInlinable (context : Ctx) (judgment : Judgment)
    (phrase : Phrase context judgment) : Prop :=
  ∀ {target : Ctx} (rename : Renaming context target),
    Inlinable (phrase.rename rename) = Inlinable phrase

private theorem inlinableBody_rename {context target : Ctx} {state again : Ty} {judgment : Judgment}
    (body : Phrase (state :: again :: context) judgment) (rename : Renaming context target)
    (sources : Fragment.WithSource RenamesInlinable body) :
    InlinableBody (body.rename (Renaming.lift (Renaming.lift rename))) = InlinableBody body := by
  cases body with
  | bind source continuation =>
      have sources : RenamesInlinable _ _ source := sources
      simp only [phrase_walk, inlinableBody_bind, PartialRenaming.dropSecond?_rename, Option.isSome_map, sources,
        Fragment.stateTail_rename]
  | _ => rfl

private theorem inlinableLoop_rename {context target : Ctx} {judgment : Judgment}
    (code : Phrase context judgment) (rename : Renaming context target)
    (sources : Fragment.WithSource RenamesInlinable code) :
    InlinableLoop (code.rename rename) = InlinableLoop code := by
  cases code with
  | fix initial body =>
      have sources : RenamesInlinable _ _ initial ∧ Fragment.WithSource RenamesInlinable body :=
        sources
      simp only [inlinableLoop_fix, Fragment.StateLayout, Fragment.StateLayoutAt, phrase_walk,
        Phrase.lowered_rename, inlinableBody_rename body rename sources.2]
  | _ => rfl

theorem inlinable_rename {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment) :
    ∀ {target : Ctx} (rename : Renaming source target),
      Inlinable (phrase.rename rename) = Inlinable phrase := by
  induction phrase using Fragment.Phrase.loop_induction with
  | bind source body sourceIH bodyIH _ =>
      intro target rename
      have flat :=
        flat_rename (Phrase.bind source body) rename Known.none Known.none (fun _ => rfl) true
      simp only [phrase_walk] at flat
      simp only [phrase_walk, inlinable_bind, sourceIH, bodyIH, flat]
  | sumCases _ _ _ _ leftIH rightIH =>
      intro target rename
      simp only [phrase_walk, inlinable_sumCases, plain_rename, leftIH, rightIH]
  | vmap _ _ _ bodyIH =>
      intro target rename
      simp only [phrase_walk, inlinable_vmap, plain_rename, bodyIH]
  | lift code codeIH =>
      intro target rename
      simp only [phrase_walk, inlinable_lift, codeIH]
  | promote code _ sourceIH =>
      intro target rename
      exact inlinableLoop_rename code rename sourceIH
  | _ =>
      intro target rename
      exact flat_rename _ rename Known.none Known.none (fun _ => rfl) true

/-- The canonical state loop has the shared native frame and an inlinable
step. The original step need not already be lowerable. -/
theorem inlinable_stateLoop {context : Ctx} {state result : Ty} {grade : Grade}
    (initial : Val context state) (step : Code (state :: context) grade (.sum state result)) :
    Inlinable (Code.stateLoop initial step) =
      (Fragment.StateFrame initial step && Inlinable step) := by
  have tail : Fragment.StateTail (Code.stateTail context state result) = true := rfl
  cases grade <;>
    simp only [Code.stateLoop, Code.stateBody, inlinable_promote, inlinableLoop_fix,
      inlinableBody_bind, dropSecond?_stateSource, Option.isSome_some, Code.stateSource,
      inlinable_rename, tail, Fragment.StateFrame, Code.stateFix, Bool.true_and, Bool.and_comm]

theorem forced_rename {source target : Ctx} {grade : Grade} {result : Ty}
    (value : Val source (.thunk grade result)) (rename : Renaming source target) :
    (forced value).rename rename = forced (value.rename rename) := by
  revert target
  refine forced_induction
    (fun {source} value =>
      ∀ {target : Ctx} (rename : Renaming source target),
        (forced value).rename rename = forced (value.rename rename))
    ?_ ?_ ?_ ?_ ?_ value.size value (Nat.le_refl _)
  · intro context body target rename
    rfl
  · intro context condition first second firstIH secondIH target rename
    simp only [forced_ite, phrase_walk, weaken_rename_lift, firstIH, secondIH]
  · intro context left right scrutinee first second firstIH secondIH target rename
    simp only [forced_valueSumCases, phrase_walk, firstIH, secondIH]
  · intro context argument body value bodyIH target rename
    simp only [forced_app_lam, phrase_walk, bodyIH]
  · intro context value other target rename
    rw [forced_of_selects value other,
      forced_of_selects (value.rename rename) (by rw [selects_rename]; exact other)]
    rfl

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
        simp only [phrase_walk, sourceIH, bodyIH, Substitution.lift_rename]
      · obtain ⟨grade, ty, rfl, code, rfl, same⟩ :=
          returned_of_returnsThunk (Bool.not_eq_false _ ▸ notThunk)
        obtain rfl := eq_of_heq same
        have codeSame := sourceIH substitution rename
        simp only [inline_ret, inline_thunk, phrase_walk, Phrase.ret.injEq,
          Phrase.thunk.injEq] at codeSame
        rw [inline_returned, inline_returned, bodyIH, Substitution.rename_push]
        simp only [phrase_walk, codeSame]
  | sumCases scrutinee left right _ leftIH rightIH =>
      intro middle target substitution rename
      simp only [inline_sumCases, phrase_walk, Phrase.rename_subst, leftIH, rightIH,
        Substitution.lift_rename]
  | vmap values body _ bodyIH =>
      intro middle target substitution rename
      simp only [inline_vmap, phrase_walk, Phrase.rename_subst, bodyIH, Substitution.lift_rename]
  | ret value valueIH =>
      intro middle target substitution rename
      simp only [inline_ret, phrase_walk, valueIH]
  | thunk body bodyIH =>
      intro middle target substitution rename
      simp only [inline_thunk, phrase_walk, bodyIH]
  | lam body bodyIH =>
      intro middle target substitution rename
      simp only [inline_lam, phrase_walk, bodyIH, Substitution.lift_rename]
  | app function argument functionIH argumentIH =>
      intro middle target substitution rename
      simp only [inline_app, phrase_walk, functionIH, argumentIH]
  | force value valueIH =>
      intro middle target substitution rename
      simp only [inline_force, forced_rename, valueIH]
  | lift body bodyIH | promote body bodyIH =>
      intro middle target substitution rename
      simp only [inline_lift, inline_promote, phrase_walk, bodyIH]
  | fix initial body _ bodyIH =>
      intro middle target substitution rename
      simp only [inline_fix, phrase_walk, Phrase.rename_subst, bodyIH, Substitution.lift_rename]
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
        have codeSame := sourceIH rename substitution
        simp only [inline_ret, inline_thunk, phrase_walk, Phrase.ret.injEq,
          Phrase.thunk.injEq] at codeSame
        show inline
            (Phrase.bind (Phrase.ret (Phrase.thunk (code.rename rename))) (body.rename rename.lift))
            _ = _
        rw [inline_returned, inline_returned, bodyIH, Substitution.preRename_push, codeSame]
  | sumCases scrutinee left right _ leftIH rightIH =>
      intro middle target rename substitution
      simp only [phrase_walk, inline_sumCases, Phrase.subst_rename, leftIH, rightIH,
        Substitution.lift_preRename]
  | vmap values body _ bodyIH =>
      intro middle target rename substitution
      simp only [phrase_walk, inline_vmap, Phrase.subst_rename, bodyIH, Substitution.lift_preRename]
  | ret value valueIH =>
      intro middle target rename substitution
      simp only [phrase_walk, inline_ret, valueIH]
  | thunk body bodyIH =>
      intro middle target rename substitution
      simp only [phrase_walk, inline_thunk, bodyIH]
  | lam body bodyIH =>
      intro middle target rename substitution
      simp only [inline_lam, phrase_walk, bodyIH, Substitution.lift_preRename]
  | app function argument functionIH argumentIH =>
      intro middle target rename substitution
      simp only [inline_app, phrase_walk, functionIH, argumentIH]
  | force value valueIH =>
      intro middle target rename substitution
      simp only [phrase_walk, inline_force, valueIH]
  | lift body bodyIH | promote body bodyIH =>
      intro middle target rename substitution
      simp only [inline_lift, inline_promote, phrase_walk, bodyIH]
  | fix initial body _ bodyIH =>
      intro middle target rename substitution
      simp only [inline_fix, phrase_walk, Phrase.subst_rename, bodyIH, Substitution.lift_preRename]
  | _ =>
      intro middle target rename substitution
      exact Phrase.subst_rename _ rename substitution

/-- Substitution under a binder followed by instantiation is the worker's
single extended substitution. No substituted syntax is traversed again. -/
@[trust_claim] theorem instantiate_lift {source target : Ctx} {bound : Ty} {judgment : Judgment}
    (phrase : Phrase (bound :: source) judgment) (substitution : Substitution source target)
    (value : Val target bound) :
    (phrase.subst substitution.lift).instantiate value =
      phrase.subst (Substitution.push substitution value) := by
  rw [Phrase.instantiate, Phrase.subst_comp]
  apply congrArg (Phrase.subst phrase)
  funext ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      change ((substitution boundVar).weaken bound).instantiate value = substitution boundVar
      exact Phrase.subst_single_rename _ _

/-- Inlining a state step commutes with inserting its recursive continuation. -/
@[trust_claim] theorem inline_stateSource {source target : Ctx} {state result : Ty} {grade : Grade}
    (step : Code (state :: source) grade (.sum state result))
    (substitution : Substitution source target) :
    inline (Code.stateSource step) (Substitution.lift (Substitution.lift substitution)) =
      Code.stateSource (inline step (Substitution.lift substitution)) := by
  unfold Code.stateSource
  rw [rename_inline, inline_rename, ← Substitution.lift_rename]
  congr 1
  funext ty boundVar
  cases boundVar <;> rfl

/-- Inlining preserves a state loop's initial value and inlines its step.
The statement covers either step grade and arbitrary state and result types. -/
@[trust_claim] theorem inline_stateLoop {source target : Ctx} {state result : Ty} {grade : Grade}
    (initial : Val source state) (step : Code (state :: source) grade (.sum state result))
    (substitution : Substitution source target) :
    inline (Code.stateLoop initial step) substitution =
      Code.stateLoop (initial.subst substitution)
        (inline step (Substitution.lift substitution)) := by
  cases grade <;>
    change Phrase.promote (Phrase.fix (initial.subst substitution)
      (inline (Phrase.bind (Code.stateSource step) (Code.stateTail source state result))
        (Substitution.lift (Substitution.lift substitution)))) =
      Phrase.promote (Phrase.fix (initial.subst substitution)
        (Phrase.bind (Code.stateSource (inline step (Substitution.lift substitution)))
          (Code.stateTail target state result)))
  all_goals
    rw [inline_bind _ _ _ (returnsThunk_eq_false (Code.stateSource step) (fun _ _ same => by cases same)), inline_stateSource]
    rfl

/-! ### Plain inlining -/

set_option linter.unnecessarySimpa false in
/-- Inlining a flat phrase is plain when every image is plain and every known
variable's image is a thunk literal: it adds no `normalize`, `mem` or `recur`,
and each force inside a thunk's code runs the code of a known thunk. -/
theorem plain_inline {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment) :
    ∀ {target : Ctx} (known : Known source) (substitution : Substitution source target),
      ImagesPlain substitution →
        KnownImages known substitution →
        ∀ forces,
          Flat phrase known forces = true → plain (inline phrase substitution) forces = true := by
  induction phrase with
  | bind source body sourceIH bodyIH =>
      intro target known substitution images knownImages forces flatPhrase
      simp only [Flat, Bool.and_eq_true] at flatPhrase
      by_cases notThunk : returnsThunk source = false
      · rw [inline_bind _ _ _ notThunk]
        rw [Known.bind_of_notThunk _ _ notThunk] at flatPhrase
        simp only [plain, Bool.and_eq_true]
        exact ⟨sourceIH known substitution images knownImages forces flatPhrase.1,
          bodyIH known.lift substitution.lift images.lift knownImages.lift forces flatPhrase.2⟩
      · obtain ⟨grade, ty, rfl, code, rfl, same⟩ :=
          returned_of_returnsThunk (Bool.not_eq_false _ ▸ notThunk)
        obtain rfl := eq_of_heq same
        rw [inline_returned]
        have image : plain (Phrase.thunk (inline code substitution)) false = true := by
          have := sourceIH known substitution images knownImages forces flatPhrase.1
          simp only [inline_ret, inline_thunk, plain] at this ⊢
          exact this
        exact bodyIH known.extend _ (images.extend image) (knownImages.extend _) forces flatPhrase.2
  | sumCases scrutinee left right _ leftIH rightIH =>
      intro target known substitution images knownImages forces flatPhrase
      show plain
          (Phrase.sumCases (scrutinee.subst substitution) (inline left substitution.lift)
            (inline right substitution.lift))
          forces = true
      simp only [Flat, plain, Bool.and_eq_true] at flatPhrase ⊢
      exact ⟨plain_subst scrutinee substitution images forces flatPhrase.1,
        leftIH _ substitution.lift images.lift knownImages.lift forces flatPhrase.2.1,
        rightIH _ substitution.lift images.lift knownImages.lift forces flatPhrase.2.2⟩
  | vmap values body _ bodyIH =>
      intro target known substitution images knownImages forces flatPhrase
      show plain (Phrase.vmap (values.subst substitution) (inline body substitution.lift)) forces =
        true
      simp only [Flat, plain, Bool.and_eq_true] at flatPhrase ⊢
      exact ⟨plain_subst values substitution images forces flatPhrase.1,
        bodyIH _ substitution.lift images.lift knownImages.lift forces flatPhrase.2⟩
  | ret value valueIH =>
      intro target known substitution images knownImages forces flatPhrase
      simp only [Flat] at flatPhrase
      rw [inline_ret]
      simp only [plain]
      exact valueIH known substitution images knownImages forces flatPhrase
  | thunk body bodyIH =>
      intro target known substitution images knownImages forces flatPhrase
      simp only [Flat] at flatPhrase
      rw [inline_thunk]
      simp only [plain]
      exact bodyIH known substitution images knownImages false flatPhrase
  | lam body bodyIH =>
      intro target known substitution images knownImages forces flatPhrase
      rw [inline_lam]
      exact bodyIH known.lift substitution.lift images.lift knownImages.lift forces
        (flat_of_plain _ _ _ flatPhrase)
  | app function argument functionIH argumentIH =>
      intro target known substitution images knownImages forces flatPhrase
      simp only [Flat, Bool.and_eq_true] at flatPhrase
      rw [inline_app]
      simp only [plain, Bool.and_eq_true]
      exact ⟨functionIH known substitution images knownImages forces
          (flat_of_plain _ _ _ flatPhrase.1),
        argumentIH known substitution images knownImages forces (flat_of_plain _ _ _ flatPhrase.2)⟩
  | force value valueIH =>
      intro target known substitution images knownImages forces flatPhrase
      simp only [Flat, Bool.and_eq_true, Bool.or_eq_true] at flatPhrase
      rw [inline_force]
      cases forces with
      | true =>
          exact plain_forced _ (valueIH known substitution images knownImages true flatPhrase.1)
      | false =>
          have knownValue := flatPhrase.2.resolve_left Bool.false_ne_true
          exact plain_forced_known value images knownImages knownValue
            (valueIH known substitution images knownImages false flatPhrase.1) false
  | lift body _ | promote body _ =>
      intro target known substitution images knownImages forces flatPhrase
      simp only [Flat] at flatPhrase
      cases flatPhrase
  | fix initial body _ _ =>
      intro target known substitution images knownImages forces flatPhrase
      simp only [Flat] at flatPhrase
      cases flatPhrase
  | rankFix _ _ _ _ _ _ _ =>
      intro target known substitution images knownImages forces flatPhrase
      simp only [Flat] at flatPhrase
      cases flatPhrase
  | _ =>
      intro target known substitution images knownImages forces flatPhrase
      exact plain_subst _ substitution images forces (by simpa only [Flat, plain] using flatPhrase)

/-- A lowerable plain phrase holds no loop, so it is lowered. -/
theorem lowered_of_lowerable_plain {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    ∀ forces,
      Fragment.Lowerable phrase = true → plain phrase forces = true → phrase.lowered = true := by
  induction phrase with
  | bind source body sourceIH bodyIH =>
      intro forces lowerable plainPhrase
      simp only [phrase_walk, plain, Bool.and_eq_true] at lowerable plainPhrase ⊢
      exact ⟨sourceIH forces lowerable.1 plainPhrase.1, bodyIH forces lowerable.2 plainPhrase.2⟩
  | sumCases scrutinee left right _ leftIH rightIH =>
      intro forces lowerable plainPhrase
      simp only [phrase_walk, plain, Bool.and_eq_true] at lowerable plainPhrase ⊢
      exact ⟨lowerable.1, leftIH forces lowerable.2.1 plainPhrase.2.1,
        rightIH forces lowerable.2.2 plainPhrase.2.2⟩
  | vmap values body _ bodyIH =>
      intro forces lowerable plainPhrase
      simp only [phrase_walk, plain, Bool.and_eq_true] at lowerable plainPhrase ⊢
      exact ⟨lowerable.1, bodyIH forces lowerable.2 plainPhrase.2⟩
  | promote code _ =>
      intro forces _ plainPhrase
      simp [plain] at plainPhrase
  | lift code _ =>
      intro forces _ plainPhrase
      simp [plain] at plainPhrase
  | fail =>
      intro forces _ plainPhrase
      simp [plain] at plainPhrase
  | foldM _ _ _ _ _ _ =>
      intro forces _ plainPhrase
      simp [plain] at plainPhrase
  | _ =>
      intro forces lowerable _
      exact lowerable

/-- A lowerable flat phrase holds no loop and no force, so it is lowered. -/
theorem lowered_of_lowerable_flat {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    ∀ (known : Known context) forces,
      Fragment.Lowerable phrase = true →
        Flat phrase known forces = true →
        phrase.lowered = true := by
  induction phrase with
  | bind source body sourceIH bodyIH =>
      intro known forces lowerable flatPhrase
      simp only [phrase_walk, Flat, Bool.and_eq_true] at lowerable flatPhrase ⊢
      exact ⟨sourceIH known forces lowerable.1 flatPhrase.1,
        bodyIH _ forces lowerable.2 flatPhrase.2⟩
  | sumCases scrutinee left right _ leftIH rightIH =>
      intro known forces lowerable flatPhrase
      simp only [phrase_walk, Flat, Bool.and_eq_true] at lowerable flatPhrase ⊢
      exact ⟨lowerable.1, leftIH _ forces lowerable.2.1 flatPhrase.2.1,
        rightIH _ forces lowerable.2.2 flatPhrase.2.2⟩
  | vmap values body _ bodyIH =>
      intro known forces lowerable flatPhrase
      simp only [phrase_walk, Flat, Bool.and_eq_true] at lowerable flatPhrase ⊢
      exact ⟨lowerable.1, bodyIH _ forces lowerable.2 flatPhrase.2⟩
  | promote code _ =>
      intro known forces _ flatPhrase
      simp only [Flat] at flatPhrase
      cases flatPhrase
  | lift code _ =>
      intro known forces _ flatPhrase
      simp only [Flat] at flatPhrase
      cases flatPhrase
  | fail =>
      intro known forces _ flatPhrase
      simp only [Flat] at flatPhrase
      cases flatPhrase
  | foldM _ _ _ _ _ _ =>
      intro known forces _ flatPhrase
      simp only [Flat] at flatPhrase
      cases flatPhrase
  | _ =>
      intro known forces lowerable _
      exact lowerable

end RePPL.Choir.Lower.Thunk

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
