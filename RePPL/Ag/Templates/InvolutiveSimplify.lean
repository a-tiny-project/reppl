import RePPL.Ag.Templates.Requests
import RePPL.Ch.HigherOrder.Rewrite
import RePPL.Ch.Semantics.Memo
import RePPL.Ch.Semantics.Renaming
import Trust.Claim

/-! A certified simplifier for template bodies.

A generic template's body is written once, and an instance fills its holes
with particular code. Filling a hole with a small value, such as the swap
`(v, x)` that turns the involutive template into Metropolis–Hastings, leaves
lets in the body that bind a pair of variables and then project from it. The
simplifier removes them, so the instance delivers the program a specialized
template would have written.

`Phrase.spine` walks the body's spine: the continuations of its binds. A bind
whose source returns a value is inlined when the value, after its head
projection is reduced (`Phrase.project`), is cheap to copy (`Phrase.cheap`: a
variable, or a pair of cheap values). Every other node is copied, with the
substitution the inlined lets built applied to it. The simplifier never
descends into a bind's source other than a return, but a hole whose code is a
return, such as a deterministic proposal, is itself such a source and would
be inlined. `Phrase.spineAfter` therefore keeps a body's first binds as
written, and a template whose body opens with its caller's code simplifies
only the suffix after it. That protects a hole only where the suffix holds it
inside a kept source that is not a return, as in `mh`, whose reverse density
reads sit inside the reverse flux. A suffix that binds a hole directly would
still inline a return there, so each template proves its own equation over
arbitrary holes (`Code.hastingsStep_eq` for `mh`).

The rewrites and their proofs:

* a bind of a returned cheap value is its continuation with the value
  substituted: `Interpretation.subst` reads the continuation at the
  substituted environment, and binding a return is a Dirac
  (`Meaning.bind_apply`);
* a projection of a pair is the pair's component: `Phrase.eval` equality, and
  `ValueMeasurable` is measurability of evaluation, so it transfers;
* every other node is its substitution (`Interpretation.subst`), and a bind
  keeps its source and simplifies its continuation (`Meaning.bind_apply`).

One theorem covers them (`Phrase.spineAfter_sound`): every interpretation of
a program gives one of its simplification with the same kernel. The binds kept
as written need only bind congruence. An invariant answer therefore moves to
its simplified exhibit with the same target, kernel and ledger
(`spineInvariant`).

With a hole left abstract, `spine` stops at the hole's code, so a
simplification is not the specialized program by computation alone. An
instance proves once, over arbitrary holes, that its simplified body is the
program it names, and re-exhibits the answer as that program
(`simplifiedInvariant`). A concrete call then delivers the named program, and
comparing it with another program never runs the simplifier.

Some delivered programs differ from a template's body by more than the spine
removes: a bind moved, or a product's factors exchanged. Two programs join when
both rewrite to one program (`Phrase.Joins`), and then they have one kernel
wherever both are interpreted, because an interpretation is unique. An answer
moves to any interpreted program that joins its exhibit (`joinedInvariant`).
`hmcWith` delivers `hmcCode` this way.

The rewrites of returned values are also stated on a program's law, against
the contracts of `RePPL.Ch.HigherOrder.Rewrite` (`LawRefines`), where a bind's
continuation may read a variable of any type, a thunk included.
-/

set_option autoImplicit false

namespace RePPL.Ch

/-- A value that is a variable or a pair of such values. Substituting it for a
bound variable copies no work. -/
def Phrase.cheap : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .var _ => true
  | _, _, .pair left right => left.cheap && right.cheap
  | _, _, _ => false
termination_by structural _ _ phrase => phrase

/-- Reduce a projection of a literal pair at the head of a value. -/
def Phrase.project {context : Ctx} {ty : Ty} : Val context ty → Val context ty
  | .projectFirst (.pair first _) => first
  | .projectSecond (.pair _ second) => second
  | value => value

/-- Send the new head variable to `replacement` and every other variable along
`substitution`. -/
def Substitution.cons {source target : Ctx} {bound : Ty}
    (substitution : Substitution source target) (replacement : Val target bound) :
    Substitution (bound :: source) target
  | _, .head => replacement
  | _, .tail boundVar => substitution boundVar

/-- A phrase substituted by two substitutions that agree at every variable is
one phrase. -/
theorem Phrase.subst_congr {source target : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) (first second : Substitution source target)
    (agree : ∀ {ty : Ty} (boundVar : Var source ty), first boundVar = second boundVar) :
    phrase.subst first = phrase.subst second := by
  have same : @first = @second := by
    funext ty boundVar
    exact agree boundVar
  rw [same]

/-- Exchange the two newest variables. -/
def Renaming.exchange {context : Ctx} {first second : Ty} :
    Renaming (second :: first :: context) (first :: second :: context)
  | _, .head => .tail .head
  | _, .tail .head => .head
  | _, .tail (.tail boundVar) => .tail (.tail boundVar)

/-- Exchanging the two newest variables reads the environment with its first
two values exchanged. -/
theorem Renaming.eval_exchange (evaluation : Base) {context : Ctx} {first second : Ty}
    (newest : first.denote evaluation) (next : second.denote evaluation)
    (input : Env evaluation context) :
    Renaming.eval evaluation (Renaming.exchange (context := context))
      ((newest, (next, input)) : Env evaluation (first :: second :: context)) =
      (next, (newest, input)) := by
  apply Env.ext
  intro ty boundVar
  simp only [Renaming.eval, Var.get_tabulate]
  rcases boundVar with _ | _ | boundVar <;> rfl

/-- A bind's simplification, from its continuation's simplification under any
substitution. A returned value whose reduction is cheap is inlined into the
substitution. Any other source is kept, with the substitution applied. The
match reads only the source, so it computes whatever the source's grade. -/
def Phrase.spineBind {source target : Ctx} {left right : Grade} {first ty : Ty}
    (program : Phrase source (.code left first))
    (body : {inner : Ctx} → Substitution (first :: source) inner → Phrase inner (.code right ty))
    (substitution : Substitution source target) :
    Phrase target (.code (Grade.join left right) ty) :=
  match program with
  | .ret value =>
      let replacement := (value.subst substitution).project
      if replacement.cheap then body (substitution.cons replacement)
      else .bind (.ret replacement) (body substitution.lift)
  | program => .bind (program.subst substitution) (body substitution.lift)

/-- Simplify a program's spine under a substitution: inline each bind of a
returned cheap value into the substitution, reduce the head projection of each
returned value, and substitute into every other node. -/
def Phrase.spineWith : {source : Ctx} → {judgment : Judgment} → Phrase source judgment →
    {target : Ctx} → Substitution source target → Phrase target judgment
  | _, _, .bind program body, _, substitution =>
      Phrase.spineBind program (fun bodySubstitution => body.spineWith bodySubstitution)
        substitution
  | _, _, .ret value, _, substitution => .ret (value.subst substitution).project
  | _, _, phrase, _, substitution => phrase.subst substitution
termination_by structural _ _ phrase => phrase

/-- A bind's simplification before any let is inlined: a returned cheap value
starts the substitution, and any other source is kept as written. The
continuation's own simplification is asked for only when the bind is kept. -/
def Phrase.spineBindHere {context : Ctx} {left right : Grade} {first ty : Ty}
    (program : Phrase context (.code left first)) (body : Phrase (first :: context) (.code right ty))
    (simplifiedBody : Unit → Phrase (first :: context) (.code right ty)) :
    Phrase context (.code (Grade.join left right) ty) :=
  match program with
  | .ret value =>
      let replacement := value.project
      if replacement.cheap then body.spineWith (Substitution.id.cons replacement)
      else .bind (.ret replacement) (simplifiedBody ())
  | program => .bind program (simplifiedBody ())

/-- Simplify a program's spine. Until the first inlined let, every bind's
source other than a return is kept as written. A returned value still has its
head projection reduced, so `.ret (fst (a, b))` becomes `.ret a` though nothing
is inlined. -/
def Phrase.spine : {context : Ctx} → {judgment : Judgment} → Phrase context judgment →
    Phrase context judgment
  | _, _, .bind program body => Phrase.spineBindHere program body fun _ => body.spine
  | _, _, .ret value => .ret value.project
  | _, _, phrase => phrase
termination_by structural _ _ phrase => phrase

/-- Keep a program's first `kept` binds as written, sources and all, and
simplify the spine after them. A template whose body opens with its caller's
code keeps those binds, so that code is never inlined or reduced. -/
def Phrase.spineAfter : Nat → {context : Ctx} → {judgment : Judgment} →
    Phrase context judgment → Phrase context judgment
  | 0, _, _, phrase => phrase.spine
  | kept + 1, _, _, .bind program body => .bind program (Phrase.spineAfter kept body)
  | _ + 1, _, _, phrase => phrase
termination_by structural kept _ _ _ => kept

end RePPL.Ch

namespace RePPL.Ch.Semantics

open Problib.Measure

/-! ### Soundness -/

/-- Reducing a head projection keeps a value's purity and its evaluation. -/
theorem project_spec (evaluation : Base) {context : Ctx} {ty : Ty} (value : Val context ty)
    (pure : Pure value) :
    ∃ reducedPure : Pure value.project,
      value.project.eval evaluation reducedPure = value.eval evaluation pure := by
  cases value
  case projectFirst child =>
    cases child
    case pair first second => exact ⟨Pure.left (Pure.right (Pure.right pure)), rfl⟩
    all_goals exact ⟨pure, rfl⟩
  case projectSecond child =>
    cases child
    case pair first second => exact ⟨Pure.right (Pure.right (Pure.right pure)), rfl⟩
    all_goals exact ⟨pure, rfl⟩
  all_goals exact ⟨pure, rfl⟩

/-- A substituted value with its head projection reduced is pure and
measurable, and it evaluates to the value read at the substituted
environment. -/
theorem project_subst {source target : Ctx} {ty : Ty}
    {sourceEnvironment : FirstOrderContext source} {targetEnvironment : FirstOrderContext target}
    {result : FirstOrder ty} {substitution : RePPL.Ch.Substitution source target}
    (measurableSubstitution :
      MeasurableSubstitution sourceEnvironment targetEnvironment substitution)
    {value : source ⊢ ty} {pure : Pure value}
    (measurable : ValueMeasurable sourceEnvironment result value pure) :
    ∃ reducedPure : Pure (value.subst substitution).project,
      ValueMeasurable targetEnvironment result (value.subst substitution).project reducedPure ∧
      ∀ input, (value.subst substitution).project.eval base reducedPure input =
        value.eval base pure (substitution.eval base measurableSubstitution.pure input) := by
  obtain ⟨reducedPure, same⟩ := project_spec base (value.subst substitution)
    (subst_pure pure substitution measurableSubstitution.pure)
  refine ⟨reducedPure, ?_, fun input => ?_⟩
  · show MeasurableMap _ _ _
    rw [same]
    exact ValueMeasurable.subst measurable substitution measurableSubstitution.pure
      measurableSubstitution.measurable
  · rw [same]
    exact eval_subst_pure pure substitution measurableSubstitution.pure _ input

/-- The identity substitution is measurable. -/
theorem MeasurableSubstitution.id {context : Ctx} (environment : FirstOrderContext context) :
    MeasurableSubstitution environment environment RePPL.Ch.Substitution.id :=
  MeasurableSubstitution.ofRenaming environment environment Renaming.id

/-- A measurable substitution extended by a measurable value for a new head
variable is measurable. -/
theorem MeasurableSubstitution.cons {source target : Ctx} {bound : Ty}
    {sourceEnvironment : FirstOrderContext source} {targetEnvironment : FirstOrderContext target}
    {substitution : RePPL.Ch.Substitution source target}
    (measurableSubstitution :
      MeasurableSubstitution sourceEnvironment targetEnvironment substitution)
    (carrier : FirstOrder bound) {replacement : target ⊢ bound} {pure : Pure replacement}
    (measurable : ValueMeasurable targetEnvironment carrier replacement pure) :
    MeasurableSubstitution (FirstOrderContext.cons carrier sourceEnvironment) targetEnvironment
      (substitution.cons replacement) where
  pure := fun boundVar => by
    cases boundVar with
    | head => exact pure
    | tail boundVar => exact measurableSubstitution.pure boundVar
  measurable := fun boundVar => by
    cases boundVar with
    | head => exact measurable
    | tail boundVar => exact measurableSubstitution.measurable boundVar

/-- What `spineWith` preserves at each judgment. At code, every interpretation
of the program gives one of its simplification that reads the environment the
substitution evaluates to. Values and argument tuples carry no kernel. -/
def SpineSound {source target : Ctx} (substitution : RePPL.Ch.Substitution source target) :
    {judgment : Judgment} → Phrase source judgment → Phrase target judgment → Prop
  | .code _ _, program, simplified =>
      ∀ {sourceEnvironment : FirstOrderContext source}
        {targetEnvironment : FirstOrderContext target} {result}
        (measurableSubstitution :
          MeasurableSubstitution sourceEnvironment targetEnvironment substitution)
        (interpretation : Interpretation sourceEnvironment result program),
        ∃ reading : Interpretation targetEnvironment result simplified,
          ∀ input, ⟦reading⟧ input =
            ⟦interpretation⟧ (substitution.eval base measurableSubstitution.pure input)
  | _, _, _ => True

/-- A bind whose continuation simplifies soundly simplifies soundly with its
source substituted. -/
theorem spine_bind_sound {source target : Ctx} {first ty : Ty} {left right : Grade}
    (program : Code source left first) (body : Code (first :: source) right ty)
    (substitution : RePPL.Ch.Substitution source target)
    (bodySound : SpineSound substitution.lift body (body.spineWith substitution.lift))
    (unfolds : (Phrase.bind program body).spineWith substitution =
      .bind (program.subst substitution) (body.spineWith substitution.lift)) :
    SpineSound substitution (.bind program body) ((Phrase.bind program body).spineWith substitution) := by
  rw [unfolds]
  intro sourceEnvironment targetEnvironment result measurableSubstitution interpretation
  obtain ⟨firstType, sourceMeaning, bodyMeaning, sourceDerivation, bodyDerivation, same⟩ :=
    interpretation.derivation
  obtain ⟨bodyReading, bodyAgrees⟩ :=
    bodySound (measurableSubstitution.lift firstType) ⟨bodyMeaning, bodyDerivation⟩
  refine ⟨(Interpretation.subst ⟨sourceMeaning, sourceDerivation⟩ targetEnvironment substitution
    measurableSubstitution).bind bodyReading, fun input => ?_⟩
  show (Meaning.bind _ _).kernel input = interpretation.meaning.kernel _
  rw [same, Meaning.bind_apply, Meaning.bind_apply]
  refine congrArg (Measure.bind _) (Kernel.ext fun value => ?_)
  rw [Kernel.precomp_apply, Kernel.precomp_apply]
  refine (bodyAgrees (value, input)).trans ?_
  exact congrArg bodyMeaning.kernel (RePPL.Ch.Substitution.eval_lift base substitution
    measurableSubstitution.pure (measurableSubstitution.lift firstType).pure value input)

/-- A return's kernel is the Dirac at its value. -/
theorem ret_kernel {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} (value : context ⊢ ty) {pure : Pure value}
    (measurable : ValueMeasurable environment result value pure) (input : Env base context) :
    (Meaning.ret value measurable).kernel input = Measure.dirac result.space (value.eval base pure input) :=
  rfl

/-- An interpretation of a bind of a returned value reads its continuation at
the value. -/
theorem return_bind_reads {context : Ctx} {first ty : Ty} {right : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {value : context ⊢ first} {body : Code (first :: context) right ty}
    (interpretation : Interpretation environment result (.bind (.ret value) body)) :
    ∃ (firstType : FirstOrder first) (pure : Pure value)
      (_ : ValueMeasurable environment firstType value pure)
      (bodyReading : Interpretation (FirstOrderContext.cons firstType environment) result body),
      ∀ input, ⟦interpretation⟧ input = ⟦bodyReading⟧ (value.eval base pure input, input) := by
  obtain ⟨firstType, sourceMeaning, bodyMeaning, ⟨pure, measurable, returned⟩, bodyDerivation,
    same⟩ := interpretation.derivation
  refine ⟨firstType, pure, measurable, ⟨bodyMeaning, bodyDerivation⟩, fun input => ?_⟩
  show interpretation.meaning.kernel _ = _
  rw [same, Meaning.bind_apply, returned, ret_kernel, Measure.dirac_bind, Kernel.precomp_apply]

/-- A bind of a returned value simplifies soundly: inlined when the reduced
value is cheap, and kept as a bind otherwise. -/
theorem spine_return_sound {source target : Ctx} {first ty : Ty} {right : Grade}
    (value : source ⊢ first) (body : Code (first :: source) right ty)
    (substitution : RePPL.Ch.Substitution source target)
    (bodySound : ∀ {inner : Ctx} (bodySubstitution : RePPL.Ch.Substitution (first :: source) inner),
      SpineSound bodySubstitution body (body.spineWith bodySubstitution)) :
    SpineSound substitution (.bind (.ret value) body)
      ((Phrase.bind (.ret value) body).spineWith substitution) := by
  show SpineSound substitution _
    (if ((value.subst substitution).project).cheap
      then body.spineWith (substitution.cons (value.subst substitution).project)
      else Phrase.bind (.ret (value.subst substitution).project) (body.spineWith substitution.lift))
  split
  · intro sourceEnvironment targetEnvironment result measurableSubstitution interpretation
    obtain ⟨firstType, pure, measurable, bodyReading, reads⟩ := return_bind_reads interpretation
    obtain ⟨_, reducedMeasurable, reducedEval⟩ :=
      project_subst (result := firstType) measurableSubstitution measurable
    obtain ⟨reading, agrees⟩ := bodySound (substitution.cons (value.subst substitution).project)
      (measurableSubstitution.cons firstType reducedMeasurable) bodyReading
    refine ⟨reading, fun input => ?_⟩
    rw [agrees, reads]
    exact congrArg (fun point => ⟦bodyReading⟧ (point, _)) (reducedEval input)
  · intro sourceEnvironment targetEnvironment result measurableSubstitution interpretation
    obtain ⟨firstType, pure, measurable, bodyReading, reads⟩ := return_bind_reads interpretation
    obtain ⟨_, reducedMeasurable, reducedEval⟩ :=
      project_subst (result := firstType) measurableSubstitution measurable
    obtain ⟨reading, agrees⟩ := bodySound substitution.lift
      (measurableSubstitution.lift firstType) bodyReading
    refine ⟨(Interpretation.ret _ reducedMeasurable).bind reading, fun input => ?_⟩
    show ((Meaning.ret _ reducedMeasurable).bind reading.meaning).kernel input = _
    rw [Meaning.ret_bind_apply, reads]
    refine (agrees _).trans ?_
    rw [RePPL.Ch.Substitution.eval_lift base substitution measurableSubstitution.pure
      (measurableSubstitution.lift firstType).pure]
    exact congrArg (fun point => ⟦bodyReading⟧ (point, _)) (reducedEval input)

/-- `spineWith` is sound at every judgment. -/
theorem Phrase.spineWith_sound {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment) :
    ∀ {target : Ctx} (substitution : RePPL.Ch.Substitution source target),
      SpineSound substitution phrase (phrase.spineWith substitution) := by
  induction phrase
  case ret value _ =>
    intro target substitution sourceEnvironment targetEnvironment result measurableSubstitution
      interpretation
    obtain ⟨pure, measurable, returned⟩ := interpretation.derivation
    obtain ⟨reducedPure, reducedMeasurable, reducedEval⟩ :=
      project_subst (result := result) measurableSubstitution measurable
    refine ⟨Interpretation.ret _ reducedMeasurable, fun input => ?_⟩
    show (Meaning.ret _ reducedMeasurable).kernel input = interpretation.meaning.kernel _
    rw [returned, ret_kernel, ret_kernel, reducedEval]
  case bind program body programSound bodySound =>
    intro target substitution
    clear programSound
    cases program
    case ret value => exact spine_return_sound value body substitution bodySound
    all_goals exact spine_bind_sound _ body substitution (bodySound substitution.lift) rfl
  all_goals
    intro target substitution
    first
      | exact fun measurableSubstitution interpretation =>
          ⟨interpretation.subst _ substitution measurableSubstitution, fun _ => rfl⟩
      | trivial

/-- A program refines to a rewritten one when every interpretation of the
program gives one of the rewrite with the same kernel. It is what `spine`
preserves at code; values and argument tuples carry no kernel. -/
def Phrase.Refines {context : Ctx} :
    {judgment : Judgment} → Phrase context judgment → Phrase context judgment → Prop
  | .code _ _, program, simplified =>
      ∀ ⦃environment : FirstOrderContext context⦄ ⦃result⦄
        (interpretation : Interpretation environment result program),
        ∃ reading : Interpretation environment result simplified,
          ∀ input, ⟦reading⟧ input = ⟦interpretation⟧ input
  | _, _, _ => True

/-- A value with its head projection reduced is pure, measurable, and
evaluates as the value does. -/
theorem project_measurable {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {value : context ⊢ ty} {pure : Pure value}
    (measurable : ValueMeasurable environment result value pure) :
    ∃ reducedPure : Pure value.project,
      ValueMeasurable environment result value.project reducedPure ∧
      ∀ input, value.project.eval base reducedPure input = value.eval base pure input := by
  obtain ⟨reducedPure, same⟩ := project_spec base value pure
  refine ⟨reducedPure, ?_, fun input => congrFun same input⟩
  show MeasurableMap _ _ _
  rw [same]
  exact measurable

/-- Evaluating a consed substitution reads the replacement at the head. -/
theorem eval_cons {source target : Ctx} {bound : Ty}
    (substitution : RePPL.Ch.Substitution source target) (replacement : target ⊢ bound)
    (images : ∀ {ty : Ty} (boundVar : Var (bound :: source) ty),
      Pure (substitution.cons replacement boundVar))
    (input : Env base target) :
    RePPL.Ch.Substitution.eval base (substitution.cons replacement) images input =
      (replacement.eval base (images .head) input,
        RePPL.Ch.Substitution.eval base substitution (fun boundVar => images (.tail boundVar))
          input) :=
  rfl

/-- A bind of a returned value, simplified before any inlining, is sound. -/
theorem spine_here_return_sound {context : Ctx} {first ty : Ty} {right : Grade}
    (value : context ⊢ first) (body : Code (first :: context) right ty)
    (bodySound : Phrase.Refines body body.spine) :
    Phrase.Refines (.bind (.ret value) body)
      (Phrase.spineBindHere (.ret value) body fun _ => body.spine) := by
  show Phrase.Refines _
    (if (value.project).cheap then body.spineWith (RePPL.Ch.Substitution.id.cons value.project)
      else Phrase.bind (.ret value.project) body.spine)
  split
  · intro environment result interpretation
    obtain ⟨firstType, pure, measurable, bodyReading, reads⟩ := return_bind_reads interpretation
    obtain ⟨_, reducedMeasurable, reducedEval⟩ := project_measurable measurable
    obtain ⟨reading, agrees⟩ := Phrase.spineWith_sound body
      (RePPL.Ch.Substitution.id.cons value.project)
      ((MeasurableSubstitution.id environment).cons firstType reducedMeasurable) bodyReading
    refine ⟨reading, fun input => ?_⟩
    rw [agrees, reads, eval_cons _ _
      ((MeasurableSubstitution.id environment).cons firstType reducedMeasurable).pure]
    exact congrArg (fun point => ⟦bodyReading⟧ point)
      (Prod.ext (reducedEval input) (RePPL.Ch.Substitution.eval_id base
        (MeasurableSubstitution.id environment).pure input))
  · intro environment result interpretation
    obtain ⟨firstType, pure, measurable, bodyReading, reads⟩ := return_bind_reads interpretation
    obtain ⟨_, reducedMeasurable, reducedEval⟩ := project_measurable measurable
    obtain ⟨reading, agrees⟩ := bodySound bodyReading
    refine ⟨(Interpretation.ret _ reducedMeasurable).bind reading, fun input => ?_⟩
    show ((Meaning.ret _ reducedMeasurable).bind reading.meaning).kernel input = _
    rw [Meaning.ret_bind_apply, reads, reducedEval]
    exact agrees _

/-- A bind whose continuation simplifies soundly, with its source kept as
written, is sound: bind congruence. -/
theorem bind_congr_sound {context : Ctx} {first ty : Ty} {left right : Grade}
    (program : Code context left first) {body simplified : Code (first :: context) right ty}
    (bodySound : Phrase.Refines body simplified) :
    Phrase.Refines (.bind program body) (.bind program simplified) := by
  intro environment result interpretation
  obtain ⟨firstType, sourceMeaning, bodyMeaning, sourceDerivation, bodyDerivation, same⟩ :=
    interpretation.derivation
  obtain ⟨bodyReading, bodyAgrees⟩ := bodySound ⟨bodyMeaning, bodyDerivation⟩
  refine ⟨Interpretation.bind ⟨sourceMeaning, sourceDerivation⟩ bodyReading, fun input => ?_⟩
  show (Meaning.bind _ _).kernel input = interpretation.meaning.kernel _
  rw [same, Meaning.bind_apply, Meaning.bind_apply]
  refine congrArg (Measure.bind _) (Kernel.ext fun value => ?_)
  rw [Kernel.precomp_apply, Kernel.precomp_apply]
  exact bodyAgrees _

/-- `spine` is sound at every judgment. -/
theorem Phrase.spine_sound_at {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Phrase.Refines phrase phrase.spine := by
  induction phrase
  case ret value _ =>
    intro environment result interpretation
    obtain ⟨pure, measurable, returned⟩ := interpretation.derivation
    obtain ⟨_, reducedMeasurable, reducedEval⟩ := project_measurable measurable
    refine ⟨Interpretation.ret _ reducedMeasurable, fun input => ?_⟩
    show (Meaning.ret _ reducedMeasurable).kernel input = interpretation.meaning.kernel _
    rw [returned, ret_kernel, ret_kernel, reducedEval]
  case bind program body programSound bodySound =>
    clear programSound
    cases program
    case ret value => exact spine_here_return_sound value body bodySound
    all_goals exact bind_congr_sound _ bodySound
  all_goals
    first
      | exact fun _ _ interpretation => ⟨interpretation, fun _ => rfl⟩
      | trivial

/-- `spineAfter` is sound at every judgment: the kept binds by congruence, and
the rest as `spine`. -/
theorem Phrase.spineAfter_sound_at (kept : Nat) :
    ∀ {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment),
      Phrase.Refines phrase (phrase.spineAfter kept) := by
  induction kept with
  | zero => exact Phrase.spine_sound_at
  | succ kept keptSound =>
    intro context judgment phrase
    cases phrase
    case bind program body => exact bind_congr_sound program (keptSound body)
    all_goals
      first
        | exact fun _ _ interpretation => ⟨interpretation, fun _ => rfl⟩
        | trivial

/-- Every interpretation of a program gives one of its simplification after
its first `kept` binds with the same kernel. -/
theorem Phrase.spineAfter_sound {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty} (kept : Nat)
    (program : Code context grade ty) (interpretation : Interpretation environment result program) :
    ∃ reading : Interpretation environment result (program.spineAfter kept),
      ⟦reading⟧ = ⟦interpretation⟧ := by
  obtain ⟨reading, agrees⟩ := Phrase.spineAfter_sound_at kept program interpretation
  exact ⟨reading, Kernel.ext agrees⟩

/-! ### Rewrites between programs

`Phrase.Refines` is what every rewrite keeps, so rewrites compose. Beside the
spine's, five rewrites are named: a bind's source rewritten in place, a
returned value inlined, a returned value bound before a bind that it does not
read, a returned value replaced by one that evaluates as it does, and its
instance that exchanges a returned product's factors. Inlining a value into a
weakened phrase gives the phrase back (`weaken_subst_cons`). Two programs that both
rewrite to one program have one kernel wherever both are interpreted
(`Phrase.Joins.kernel_eq`), because an interpretation of a program is unique.
-/

theorem Phrase.Refines.refl {context : Ctx} {grade : Grade} {ty : Ty}
    (program : Code context grade ty) : Phrase.Refines program program :=
  fun _ _ interpretation => ⟨interpretation, fun _ => rfl⟩

theorem Phrase.Refines.of_eq {context : Ctx} {grade : Grade} {ty : Ty}
    {program rewritten : Code context grade ty} (same : program = rewritten) :
    Phrase.Refines program rewritten :=
  same ▸ Phrase.Refines.refl program

theorem Phrase.Refines.trans {context : Ctx} {grade : Grade} {ty : Ty}
    {program middle rewritten : Code context grade ty}
    (first : Phrase.Refines program middle) (second : Phrase.Refines middle rewritten) :
    Phrase.Refines program rewritten := by
  intro environment result interpretation
  obtain ⟨middleReading, middleAgrees⟩ := first interpretation
  obtain ⟨reading, agrees⟩ := second middleReading
  exact ⟨reading, fun input => (agrees input).trans (middleAgrees input)⟩

/-- A bind whose source rewrites, with its continuation kept, rewrites. -/
theorem bind_source_refines {context : Ctx} {first ty : Ty} {left right : Grade}
    {program rewritten : Code context left first} (body : Code (first :: context) right ty)
    (sourceSound : Phrase.Refines program rewritten) :
    Phrase.Refines (.bind program body) (.bind rewritten body) := by
  intro environment result interpretation
  obtain ⟨firstType, sourceMeaning, bodyMeaning, sourceDerivation, bodyDerivation, same⟩ :=
    interpretation.derivation
  obtain ⟨sourceReading, sourceAgrees⟩ := sourceSound ⟨sourceMeaning, sourceDerivation⟩
  refine ⟨Interpretation.bind sourceReading ⟨bodyMeaning, bodyDerivation⟩, fun input => ?_⟩
  show (Meaning.bind _ _).kernel input = interpretation.meaning.kernel _
  rw [same, Meaning.bind_apply, Meaning.bind_apply]
  exact congrArg (fun measure => Measure.bind measure _) (sourceAgrees input)

/-- A bind of a returned value rewrites to its continuation with the value,
its head projection reduced, substituted for the bound variable. -/
theorem ret_bind_refines {context : Ctx} {first ty : Ty} {right : Grade}
    (value : context ⊢ first) (body : Code (first :: context) right ty) :
    Phrase.Refines (.bind (.ret value) body)
      (body.subst (RePPL.Ch.Substitution.id.cons value.project)) := by
  intro environment result interpretation
  obtain ⟨firstType, pure, measurable, bodyReading, reads⟩ := return_bind_reads interpretation
  obtain ⟨_, reducedMeasurable, reducedEval⟩ := project_measurable measurable
  let measurableSubstitution :=
    (MeasurableSubstitution.id environment).cons firstType reducedMeasurable
  refine ⟨bodyReading.subst environment _ measurableSubstitution, fun input => ?_⟩
  rw [reads]
  change ⟦bodyReading⟧ (RePPL.Ch.Substitution.eval base _ measurableSubstitution.pure input) = _
  rw [eval_cons _ _ measurableSubstitution.pure]
  exact congrArg (fun point => ⟦bodyReading⟧ point)
    (Prod.ext (reducedEval input) (RePPL.Ch.Substitution.eval_id base
      (MeasurableSubstitution.id environment).pure input))

/-- A returned value that does not read a bind's value may be bound before the
bind: the continuation then reads the two in exchanged order. The value's
evidence is asked for because the bind's source may have no value to read it
beneath. -/
theorem ret_interchange_refines {context : Ctx} {first bound ty : Ty} {left right : Grade}
    (program : Code context left first) (value : context ⊢ bound)
    (body : Code (bound :: first :: context) right ty)
    (evidence : ∀ environment : FirstOrderContext context,
      ∃ (boundType : FirstOrder bound) (pure : Pure value),
        ValueMeasurable environment boundType value pure) :
    Phrase.Refines (.bind program (.bind (.ret (value.weaken first)) body))
      (@Phrase.bind context bound ty .prob (Grade.join left right) (.ret value)
        (.bind (program.weaken bound) (body.rename Renaming.exchange))) := by
  intro environment result interpretation
  obtain ⟨firstType, sourceMeaning, innerMeaning, sourceDerivation, innerDerivation, same⟩ :=
    interpretation.derivation
  obtain ⟨_, weakenedPure, _, bodyReading, reads⟩ :=
    return_bind_reads (⟨innerMeaning, innerDerivation⟩ : Interpretation _ result _)
  obtain ⟨boundType, pure, measurable⟩ := evidence environment
  let sourceReading : Interpretation environment firstType program :=
    ⟨sourceMeaning, sourceDerivation⟩
  refine ⟨(Interpretation.ret value measurable).bind
    ((sourceReading.rename (FirstOrderContext.cons boundType environment)
        (Renaming.weaken bound)).bind
      (bodyReading.rename
        (FirstOrderContext.cons firstType (FirstOrderContext.cons boundType environment))
        Renaming.exchange)), fun input => ?_⟩
  show ((Meaning.ret value measurable).bind _).kernel input = interpretation.meaning.kernel input
  rw [Meaning.ret_bind_apply, same, Meaning.bind_apply]
  change (Meaning.bind _ _).kernel _ = _
  rw [Meaning.bind_apply]
  change (sourceMeaning.kernel (Renaming.eval base (Renaming.weaken bound)
    (value.eval base pure input, input))).bind _ = _
  rw [Renaming.eval_weaken]
  refine congrArg (Measure.bind _) (Kernel.ext fun point => ?_)
  rw [Kernel.precomp_apply, Kernel.precomp_apply]
  change ⟦bodyReading⟧ (Renaming.eval base Renaming.exchange
    (point, (value.eval base pure input, input))) =
      ⟦⟨innerMeaning, innerDerivation⟩⟧ (point, input)
  rw [reads, Renaming.eval_exchange]
  have evaluates := congrFun (Phrase.eval_rename base value (Renaming.weaken first) weakenedPure)
    (point, input)
  simp only [JDen.comap, Renaming.eval_weaken] at evaluates
  exact congrArg (fun image => ⟦bodyReading⟧ (image, point, input)) evaluates.symm

/-- Weakening a phrase beneath a new head, then substituting a value for that
head, gives the phrase back: it never reads the head. -/
@[trust_claim] theorem weaken_subst_cons {context : Ctx} {judgment : Judgment} {bound : Ty}
    (phrase : Phrase context judgment) (value : context ⊢ bound) :
    (phrase.weaken bound).subst (RePPL.Ch.Substitution.id.cons value) = phrase := by
  rw [Phrase.weaken, Phrase.subst_rename]
  exact (Phrase.subst_congr phrase _ RePPL.Ch.Substitution.id fun _ => rfl).trans
    phrase.subst_id

/-- A returned value rewrites to any value that is pure wherever it is and
evaluates as it does: the second value's measurability is the first's. -/
@[trust_claim] theorem ret_congr_refines {context : Ctx} {ty : Ty} {value rewritten : context ⊢ ty}
    (evaluates : ∀ pure : Pure value, ∃ rewrittenPure : Pure rewritten,
      rewritten.eval base rewrittenPure = value.eval base pure) :
    Phrase.Refines (.ret value) (.ret rewritten) := by
  intro environment result interpretation
  obtain ⟨pure, measurable, returned⟩ := interpretation.derivation
  obtain ⟨rewrittenPure, same⟩ := evaluates pure
  have rewrittenMeasurable : ValueMeasurable environment result rewritten rewrittenPure := by
    show MeasurableMap _ _ _
    rw [same]
    exact measurable
  refine ⟨Interpretation.ret _ rewrittenMeasurable, fun input => ?_⟩
  show (Meaning.ret _ rewrittenMeasurable).kernel input = interpretation.meaning.kernel _
  rw [returned, ret_kernel, ret_kernel, same]

/-- A returned product of weights rewrites to the product in the other
order. -/
theorem nnrealMul_comm_refines {context : Ctx} (left right : context ⊢ ℝ≥0) :
    Phrase.Refines (.ret (.nnrealMul left right)) (.ret (.nnrealMul right left)) :=
  ret_congr_refines fun pure =>
    ⟨Bool.and_eq_true_iff.mpr ⟨Pure.right pure, Pure.left pure⟩,
      funext fun _ => Problib.Real.NNReal.mul_comm _ _⟩

/-- Two programs join when both rewrite to one program. -/
def Phrase.Joins {context : Ctx} {grade : Grade} {ty : Ty}
    (program other : Code context grade ty) : Prop :=
  ∃ common : Code context grade ty, Phrase.Refines program common ∧ Phrase.Refines other common

/-- Programs that join have one kernel wherever both are interpreted. -/
theorem Phrase.Joins.kernel_eq {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {program other : Code context grade ty} (joins : Phrase.Joins program other)
    (interpretation : Interpretation environment result program)
    (reading : Interpretation environment result other) :
    ⟦reading⟧ = ⟦interpretation⟧ := by
  obtain ⟨_, programRefines, otherRefines⟩ := joins
  obtain ⟨programReading, programAgrees⟩ := programRefines interpretation
  obtain ⟨otherReading, otherAgrees⟩ := otherRefines reading
  apply Kernel.ext
  intro input
  rw [← programAgrees, ← otherAgrees]
  exact congrArg (fun kernel : Kernel _ _ => kernel input)
    (Interpretation.unique otherReading programReading)

end RePPL.Ch.Semantics

namespace RePPL.Ch.HigherOrder

open Problib
open RePPL.Ch

/-! ### Rewrites of returned values, on laws

A returned value inlined, bound before a bind it does not read, or replaced by
one with the same meaning, stated on laws (`LawRefines`). These read the
simplifier's syntax (`Phrase.project`, `Substitution.cons`,
`Renaming.exchange`), so they stand beside it.
-/

/-- Reducing a head projection keeps a value's interpretability and its
meaning. A reduced pair drops one factor, whose condition the pair's own
includes. -/
@[trust_claim] theorem project_interpret {context : Ctx} {ty : Ty} (value : Val context ty)
    (interpretable : Interpretable value) :
    ∃ reduced : Interpretable value.project,
      interpret value.project reduced = interpret value interpretable := by
  cases value
  case projectFirst child =>
    cases child
    case pair first second => exact ⟨interpretable.1, rfl⟩
    all_goals exact ⟨interpretable, rfl⟩
  case projectSecond child =>
    cases child
    case pair first second => exact ⟨interpretable.2, rfl⟩
    all_goals exact ⟨interpretable, rfl⟩
  all_goals exact ⟨interpretable, rfl⟩

/-- A substitution extended at the head by an interpretable value has
interpretable images. -/
@[trust_claim] theorem SubstitutionInterpretable.cons {source target : Ctx} {bound : Ty}
    {substitution : RePPL.Ch.Substitution source target}
    (images : SubstitutionInterpretable substitution) {replacement : Val target bound}
    (interpretable : Interpretable replacement) :
    SubstitutionInterpretable (substitution.cons replacement) := by
  intro ty boundVar
  cases boundVar with
  | head => exact interpretable
  | tail boundVar => exact images boundVar

/-- A bind of a returned value rewrites to its continuation with the value,
its head projection reduced, substituted for the bound variable. -/
@[trust_claim] theorem ret_bind_lawRefines {context : Ctx} {first ty : Ty} {right : Grade}
    (value : Val context first) (body : Code (first :: context) right ty) :
    LawRefines (Phrase.bind (.ret value) body)
      (body.subst (RePPL.Ch.Substitution.id.cons value.project)) := by
  intro interpretable
  have valueInterpretable : Interpretable value := interpretable.1
  have bodyInterpretable : Interpretable body := interpretable.2
  obtain ⟨reduced, reducedSame⟩ := project_interpret value valueInterpretable
  have images : SubstitutionInterpretable (RePPL.Ch.Substitution.id.cons value.project) :=
    SubstitutionInterpretable.cons
      (substitution := RePPL.Ch.Substitution.id (context := context)) (fun _ => trivial) reduced
  refine ⟨bodyInterpretable.subst _ images, ?_⟩
  rw [interpret_bind_ret value body interpretable]
  refine QuasiBorel.Hom.ext fun input => ?_
  refine (interpret_subst_at body bodyInterpretable _ images _ input
    (interpret value valueInterpretable input, input) fun boundVar => ?_).trans
    (interpret_subst_at body bodyInterpretable _
      (SubstitutionInterpretable.single valueInterpretable) _ input
      (interpret value valueInterpretable input, input)
      (single_agreement value valueInterpretable input)).symm
  cases boundVar with
  | head => exact congrArg (fun hom => QuasiBorel.Hom.toFun hom input) reducedSame
  | tail boundVar => rfl

/-- A returned value that does not read a bind's value may be bound before the
bind: the continuation then reads the two in exchanged order. The value's own
interpretability is asked for, because the program holds it only beneath the
bind's variable. -/
@[trust_claim] theorem ret_interchange_lawRefines {context : Ctx} {first bound ty : Ty}
    {left right : Grade} (program : Code context left first) (value : Val context bound)
    (body : Code (bound :: first :: context) right ty)
    (valueInterpretable : Interpretable value) :
    LawRefines (Phrase.bind program (.bind (.ret (value.weaken first)) body))
      (@Phrase.bind context bound ty .prob (Grade.join left right) (.ret value)
        (.bind (program.weaken bound) (body.rename Renaming.exchange))) := by
  intro interpretable
  exact ⟨_, (interpret_bind_exchange program (Phrase.ret value) body interpretable.1
    valueInterpretable interpretable.2.2).symm⟩

/-- A returned value rewrites to any value that is interpretable wherever it
is, with the same meaning. -/
@[trust_claim] theorem ret_congr_lawRefines {context : Ctx} {ty : Ty}
    {value rewritten : Val context ty}
    (evaluates : ∀ interpretable : Interpretable value,
      ∃ rewrittenInterpretable : Interpretable rewritten,
        interpret rewritten rewrittenInterpretable = interpret value interpretable) :
    LawRefines (Phrase.ret value) (Phrase.ret rewritten) := by
  intro interpretable
  obtain ⟨rewrittenInterpretable, same⟩ := evaluates interpretable
  exact ⟨rewrittenInterpretable, congrArg (QuasiBorel.Hom.comp (Laws.unit .prob _)) same⟩

/-- A returned product of weights rewrites to the product in the other
order. -/
@[trust_claim] theorem nnrealMul_comm_lawRefines {context : Ctx}
    (left right : Val context .nnreal) :
    LawRefines (Phrase.ret (.nnrealMul left right)) (Phrase.ret (.nnrealMul right left)) :=
  ret_congr_lawRefines fun interpretable =>
    ⟨⟨interpretable.2, interpretable.1⟩,
      QuasiBorel.Hom.ext fun _ => Problib.Real.NNReal.mul_comm _ _⟩

end RePPL.Ch.HigherOrder

namespace RePPL.Ag.Templates

open Problib.Measure
open Ch Ch.Semantics
open RePPL.Ag.Continuous

variable {α : Type} {source : Space α} {context : Ctx} {current : Ty}
  {environment : FirstOrderContext context} {currentType : FirstOrder current}
  {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}

/-- An invariant answer whose exhibit's spine after its first `kept` binds is
simplified. The target, the kernel at every parameter, and the ledger are the
answer's own. Like a template, it inlines at its caller, so it asks the
compiler for none of its indices. -/
@[macro_inline] def spineInvariant {grade : Grade} {target : Code context grade current}
    (kept : Nat)
    (answer : ChurchInvariantAnswer source environment currentType encode measurable target) :
    ChurchInvariantAnswer source environment currentType encode measurable target where
  exhibit := Phrase.spineAfter kept (answer.exhibit : (context, current) ⊢ Prob current)
  ledger := answer.ledger
  holds := by
    obtain ⟨denoted, kernel, semantics, satisfaction, interpretation, sections⟩ := answer.holds
    obtain ⟨reading, same⟩ := Phrase.spineAfter_sound kept _ interpretation
    exact ⟨denoted, kernel, semantics, satisfaction, reading, fun parameter => by
      rw [← sections parameter, same]⟩

/-- An invariant answer delivered as `exhibit`, the program its spine after the
first `kept` binds simplifies to. The simplified answer appears only in the
proof (`Answer.reexhibit`), so a call delivers `exhibit` as written and never
runs the simplifier. -/
@[macro_inline] def simplifiedInvariant {grade : Grade} {target : Code context grade current}
    (kept : Nat)
    (answer : ChurchInvariantAnswer source environment currentType encode measurable target)
    (exhibit : (context, current) ⊢ Prob current)
    (simplifies : Phrase.spineAfter kept (answer.exhibit : (context, current) ⊢ Prob current) =
      exhibit) :
    ChurchInvariantAnswer source environment currentType encode measurable target :=
  Answer.reexhibit (spineInvariant kept answer) exhibit answer.ledger simplifies rfl

/-- An invariant answer delivered as `exhibit`, a program with an
interpretation that joins the answer's exhibit. The target, the kernel at every
parameter and the ledger are the answer's own. -/
@[macro_inline] def joinedInvariant {grade : Grade} {target : Code context grade current}
    (answer : ChurchInvariantAnswer source environment currentType encode measurable target)
    (exhibit : (context, current) ⊢ Prob current)
    (reading : Nonempty
      (Interpretation (FirstOrderContext.cons currentType environment) currentType exhibit))
    (joins : Phrase.Joins (answer.exhibit : (context, current) ⊢ Prob current) exhibit) :
    ChurchInvariantAnswer source environment currentType encode measurable target where
  exhibit := exhibit
  ledger := answer.ledger
  holds := by
    obtain ⟨denoted, kernel, semantics, satisfaction, interpretation, sections⟩ := answer.holds
    obtain ⟨reading⟩ := reading
    exact ⟨denoted, kernel, semantics, satisfaction, reading, fun parameter => by
      rw [← sections parameter, joins.kernel_eq interpretation reading]⟩

/-- Deliver an independently interpreted Markov program whose kernel agrees
with the invariant answer almost everywhere under the target itself. This
transports invariance, not all-start trajectories or a Church refinement.
The new program and the original ledger are delivered without rewriting the
caller's holes. Its interpretation makes it Markov even at target-null states. -/
@[macro_inline] def aeInvariant {grade : Grade} {target : Code context grade current}
    (answer : ChurchInvariantAnswer source environment currentType encode measurable target)
    (exhibit : (context, current) ⊢ Prob current)
    (reading : Nonempty
      (Interpretation (FirstOrderContext.cons currentType environment) currentType exhibit))
    (equal : ∀ (coreReading : Interpretation (FirstOrderContext.cons currentType environment)
        currentType answer.exhibit)
      (deliveredReading : Interpretation (FirstOrderContext.cons currentType environment)
        currentType exhibit) (parameter : α),
      (familyView source environment currentType encode measurable answer.target parameter).AEEq
        (fun point => sectionAt ⟦coreReading⟧ (encode parameter) point)
        (fun point => sectionAt ⟦deliveredReading⟧ (encode parameter) point)) :
    ChurchInvariantAnswer source environment currentType encode measurable target where
  exhibit := exhibit
  ledger := answer.ledger
  holds := by
    obtain ⟨coreReading, sections⟩ := answer.realization
    obtain ⟨deliveredReading⟩ := reading
    have kept := (Request.pullback_sat _ _ _ _).mp answer.satisfaction
    refine ⟨answer.target, fun parameter => sectionAt ⟦deliveredReading⟧ (encode parameter),
      answer.denotation, ⟨?_, ?_⟩, deliveredReading, fun _ => rfl⟩
    · intro parameter point
      rw [sectionAt_apply]
      exact deliveredReading.probability _
    · intro parameter
      have agrees := equal coreReading deliveredReading parameter
      change Problib.Inference.KernelInvariant
        (familyView source environment currentType encode measurable answer.target parameter)
        (sectionAt ⟦deliveredReading⟧ (encode parameter))
      unfold Problib.Inference.KernelInvariant
      rw [← Measure.bind_congr_ae _
        (left := sectionAt ⟦coreReading⟧ (encode parameter))
        (right := sectionAt ⟦deliveredReading⟧ (encode parameter)) agrees]
      have preserved := kept.2 parameter
      rw [← sections parameter] at preserved
      exact preserved

end RePPL.Ag.Templates
