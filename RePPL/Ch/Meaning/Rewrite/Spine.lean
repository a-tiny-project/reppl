module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Rewrite
public import RePPL.Ch.Meaning.Memo.Carrier
public import RePPL.Ch.Meaning.Measurable.Substitution
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch

/-- A value that is a variable or a pair of such values. Substituting it for a
bound variable copies no work. -/
def Syntax.Core.Phrase.cheap :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .var _ => true
  | _, _, .pair left right => left.cheap && right.cheap
  | _, _, _ => false
termination_by structural _ _ phrase => phrase

/-- Reduce a projection of a literal pair at the head of a value. -/
def Syntax.Core.Phrase.project {context : Ctx} {ty : Type.Ty} : Val context ty → Val context ty
  | .projectFirst (.pair first _) => first
  | .projectSecond (.pair _ second) => second
  | value => value

/-- A phrase substituted by two substitutions that agree at every variable is
one phrase. -/
theorem Syntax.Core.Phrase.subst_congr {source target : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) (first second : Binding.Substitution source target)
    (agree : ∀ {ty : Type.Ty} (boundVar : Var source ty), first boundVar = second boundVar) :
    phrase.subst first = phrase.subst second := by
  have same : @first = @second := by
    funext ty boundVar
    exact agree boundVar
  rw [same]

/-- A bind's simplification, from its continuation's simplification under any
substitution. A returned value whose reduction is cheap is inlined into the
substitution. Any other source is kept, with the substitution applied. The
match reads only the source, so it computes whatever the source's grade. -/
def Syntax.Core.Phrase.spineBind {source target : Ctx} {left right : Type.Grade}
    {first ty : Type.Ty} (program : Phrase source (.code left first))
    (body : {inner : Ctx} →
      Binding.Substitution (first :: source) inner →
      Phrase inner (.code right ty))
    (substitution : Binding.Substitution source target) :
    Phrase target (.code (Type.Grade.join left right) ty) :=
  match program with
  | .ret value =>
      let replacement := (value.subst substitution).project
      if replacement.cheap then body (substitution.push replacement)
      else
        let continuation := body substitution.lift
        ch% do
          let kept := replacement
          continuation
  | program =>
      let source := program.subst substitution
      let continuation := body substitution.lift
      ch% do
        let kept ← source
        continuation

/-- Simplify a program's spine under a substitution: inline each bind of a
returned cheap value into the substitution, reduce the head projection of each
returned value, and substitute into every other node. -/
def Syntax.Core.Phrase.spineWith :
    {source : Ctx} →
      {judgment : Judgment} →
      Phrase source judgment →
      {target : Ctx} →
      Binding.Substitution source target →
      Phrase target judgment
  | _, _, .bind program body, _, substitution =>
      Syntax.Core.Phrase.spineBind program (fun bodySubstitution => body.spineWith bodySubstitution)
        substitution
  | _, _, .ret value, _, substitution =>
      let projected := (value.subst substitution).project
      ch% pure projected
  | _, _, phrase, _, substitution => phrase.subst substitution
termination_by structural _ _ phrase => phrase

/-- A bind's simplification before any let is inlined: a returned cheap value
starts the substitution, and any other source is kept as written. The
continuation's own simplification is asked for only when the bind is kept. -/
def Syntax.Core.Phrase.spineBindHere {context : Ctx} {left right : Type.Grade} {first ty : Type.Ty}
    (program : Phrase context (.code left first))
    (body : Phrase (first :: context) (.code right ty))
    (simplifiedBody : Unit → Phrase (first :: context) (.code right ty)) :
    Phrase context (.code (Type.Grade.join left right) ty) :=
  match program with
  | .ret value =>
      let replacement := value.project
      if replacement.cheap then body.spineWith (Binding.Substitution.single replacement)
      else
        let continuation := simplifiedBody ()
        ch% do
          let kept := replacement
          continuation
  | program =>
      let continuation := simplifiedBody ()
      ch% do
        let kept ← program
        continuation

/-- Simplify a program's spine. Until the first inlined let, every bind's
source other than a return is kept as written. A returned value still has its
head projection reduced, so `.ret (fst (a, b))` becomes `.ret a` though nothing
is inlined. -/
def Syntax.Core.Phrase.spine :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Phrase context judgment
  | _, _, .bind program body => Syntax.Core.Phrase.spineBindHere program body fun _ => body.spine
  | _, _, .ret value =>
      let projected := value.project
      ch% pure projected
  | _, _, phrase => phrase
termination_by structural _ _ phrase => phrase

/-- Keep a program's first `kept` binds as written, sources and all, and
simplify the spine after them. A template whose body opens with its caller's
code keeps those binds, so that code is never inlined or reduced. -/
def Syntax.Core.Phrase.spineAfter :
    Nat →
      {context : Ctx} →
      {judgment : Judgment} →
      Phrase context judgment →
      Phrase context judgment
  | 0, _, _, phrase => phrase.spine
  | kept + 1, _, _, .bind program body =>
      let continuation := Syntax.Core.Phrase.spineAfter kept body
      ch% do
        let kept ← program
        continuation
  | _ + 1, _, _, phrase => phrase
termination_by structural kept _ _ _ => kept

end RePPL.Ch

namespace RePPL.Ch.Meaning.Rewrite.Spine

open Probability.Measure

/-! ### First-order facts of the simplifier's syntax

A reduced projection and a consed substitution keep purity, measurability and
evaluation. They state nothing about an interpreter.
-/

/-- Reducing a head projection keeps a value's purity and its evaluation. -/
theorem project_spec (evaluation : Syntax.Core.Base) {context : Syntax.Core.Ctx}
    {ty : Syntax.Type.Ty} (value : Syntax.Core.Val context ty) (pure : Syntax.Core.Pure value) :
    ∃ reducedPure : Syntax.Core.Pure value.project,
      value.project.eval evaluation reducedPure = value.eval evaluation pure := by
  cases value
  case projectFirst child =>
    cases child
    case pair first second => exact ⟨Syntax.Core.Pure.left (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)), by
      show Syntax.Core.Phrase.eval evaluation first _ = _
      simp only [phrase_eval]⟩
    all_goals exact ⟨pure, rfl⟩
  case projectSecond child =>
    cases child
    case pair first second => exact ⟨Syntax.Core.Pure.right (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)), by
      show Syntax.Core.Phrase.eval evaluation second _ = _
      simp only [phrase_eval]⟩
    all_goals exact ⟨pure, rfl⟩
  all_goals exact ⟨pure, rfl⟩

/-- The identity substitution is measurable. -/
theorem _root_.RePPL.Ch.Meaning.Measurable.Substitution.MeasurableSubstitution.id
    {context : Syntax.Core.Ctx} (environment : Carrier.Space.FirstOrderContext context) :
    Measurable.Substitution.MeasurableSubstitution environment environment
      RePPL.Ch.Syntax.Binding.Substitution.id where
  pure boundVar := (environment.lookup boundVar).total
  measurable boundVar := Space.ValueMeasurable.var environment boundVar

/-- A measurable substitution extended by a measurable value for a new head
variable is measurable. -/
theorem _root_.RePPL.Ch.Meaning.Measurable.Substitution.MeasurableSubstitution.cons
    {source target : Syntax.Core.Ctx} {bound : Syntax.Type.Ty}
    {sourceEnvironment : Carrier.Space.FirstOrderContext source}
    {targetEnvironment : Carrier.Space.FirstOrderContext target}
    {substitution : RePPL.Ch.Syntax.Binding.Substitution source target}
    (measurableSubstitution : Measurable.Substitution.MeasurableSubstitution sourceEnvironment
      targetEnvironment substitution)
    (carrier : Syntax.FirstOrder bound) {replacement : target ⊢ bound}
    {pure : Syntax.Core.Pure replacement}
    (measurable : Space.ValueMeasurable targetEnvironment carrier replacement pure) :
    Measurable.Substitution.MeasurableSubstitution
      (Carrier.Space.FirstOrderContext.cons carrier sourceEnvironment) targetEnvironment
      (substitution.push replacement) where
  pure := fun boundVar => by
    cases boundVar with
    | head => exact pure
    | tail boundVar => exact measurableSubstitution.pure boundVar
  measurable := fun boundVar => by
    cases boundVar with
    | head => exact measurable
    | tail boundVar => exact measurableSubstitution.measurable boundVar

/-- Evaluating a consed substitution reads the replacement at the head. -/
theorem eval_cons {source target : Syntax.Core.Ctx} {bound : Syntax.Type.Ty}
    (substitution : RePPL.Ch.Syntax.Binding.Substitution source target)
    (replacement : target ⊢ bound)
    (images : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (bound :: source) ty),
      Syntax.Core.Pure (substitution.push replacement boundVar))
    (input : Syntax.Core.Env Carrier.Base.base target) :
    RePPL.Ch.Syntax.Binding.Substitution.eval Carrier.Base.base (substitution.push replacement)
        images input =
      (replacement.eval Carrier.Base.base (images .head) input,
        RePPL.Ch.Syntax.Binding.Substitution.eval Carrier.Base.base substitution
          (fun boundVar => images (.tail boundVar)) input) :=
  rfl

open Probability

/-- Reducing a head projection keeps a value's meaning on every region where
the value is safe. A reduced pair drops one factor, whose safety the pair's own
includes. -/
@[trust_claim] theorem project_lawRefines {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (value : Syntax.Core.Val context ty) : LawRefines value value.project := by
  cases value
  case projectFirst child =>
    cases child
    case pair first second =>
      exact fun _ safe =>
        ⟨safe.projectFirst_child.pair_first, QuasiBorel.Hom.ext fun point =>
          ((Safe.projectFirstOn_apply _ safe safe.projectFirst_child point).trans
            (congrArg Prod.fst (Safe.pairOn_apply first second safe.projectFirst_child
              safe.projectFirst_child.pair_first safe.projectFirst_child.pair_second
              point))).symm⟩
    all_goals exact LawRefines.refl _
  case projectSecond child =>
    cases child
    case pair first second =>
      exact fun _ safe =>
        ⟨safe.projectSecond_child.pair_second, QuasiBorel.Hom.ext fun point =>
          ((Safe.projectSecondOn_apply _ safe safe.projectSecond_child point).trans
            (congrArg Prod.snd (Safe.pairOn_apply first second safe.projectSecond_child
              safe.projectSecond_child.pair_first safe.projectSecond_child.pair_second
              point))).symm⟩
    all_goals exact LawRefines.refl _
  all_goals exact LawRefines.refl _

/-- A returned product of weights rewrites to the product in the other
order. -/
@[trust_claim] theorem nnrealMul_comm_lawRefines {context : Syntax.Core.Ctx}
    (left right : Syntax.Core.Val context (.real .nonneg)) :
    LawRefines (Syntax.Core.Phrase.ret (.mul rfl left right))
      (Syntax.Core.Phrase.ret (.mul rfl right left)) :=
  ret_congr_lawRefines fun _ safe =>
    ⟨Safe.binary _ safe.binary_right safe.binary_left,
      QuasiBorel.Hom.ext fun point =>
        (Safe.binaryOn_apply _ right left _ safe.binary_right safe.binary_left point).trans
          ((Probability.Real.NNReal.mul_comm _ _).trans
            (Safe.binaryOn_apply _ left right safe safe.binary_left safe.binary_right point).symm)⟩

/-! ### Rewrites at first-order readings

The rewrites above take a premise about every region where a program is safe.
A premise that speaks only of pure values, or of one first-order reading of a
bind's child, is weaker: a safe value may hold a `thunk`, so it need not be
pure, and a callback about pure values says nothing about it. The rewrites
below consume exactly such premises, at the first-order readings they speak
of: a returned pure value, and a bind whose bound type is first-order, with the
rewritten child's reading given at the child's own reading. A bind's reading
gives its source's reading (`FirstOrderInterpretation.source`) but not its
continuation's, which is safe only where the source puts its mass, so a
continuation's reading is asked for. -/

/-- A returned pure value rewrites, at every first-order reading, to any value
that is pure wherever it is and evaluates as it does. -/
@[trust_claim] theorem ret_congr_firstOrder {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    {value rewritten : Syntax.Core.Val context ty}
    (evaluates : ∀ pure : Syntax.Core.Pure value,
      ∃ rewrittenPure : Syntax.Core.Pure rewritten,
        rewritten.eval Carrier.Base.base rewrittenPure = value.eval Carrier.Base.base pure)
    (pure : Syntax.Core.Pure value) :
    KernelRefines (Syntax.Core.Phrase.ret value) (Syntax.Core.Phrase.ret rewritten) := by
  intro environment result reading
  obtain ⟨rewrittenPure, same⟩ := evaluates pure
  refine ⟨Safe.FirstOrder.FirstOrderInterpretation.ret rewrittenPure, fun input => ?_⟩
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_eval rewrittenPure,
    Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_eval pure reading, same]

/-- The rewrite of a returned value keeps the value's evidence: it is pure, and
measurable wherever the value is, since it evaluates as the value does. -/
@[trust_claim] theorem ret_congr_evidence {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    {value rewritten : Syntax.Core.Val context ty}
    (evaluates : ∀ pure : Syntax.Core.Pure value,
      ∃ rewrittenPure : Syntax.Core.Pure rewritten,
        rewritten.eval Carrier.Base.base rewrittenPure = value.eval Carrier.Base.base pure)
    {environment : Carrier.Space.FirstOrderContext context} {result : Syntax.FirstOrder ty}
    (evidence : Measurable.ValueEvidence environment result value) :
    ∃ rewrittenEvidence : Measurable.ValueEvidence environment result rewritten,
      rewritten.eval Carrier.Base.base rewrittenEvidence.pure =
        value.eval Carrier.Base.base evidence.pure := by
  obtain ⟨rewrittenPure, same⟩ := evaluates evidence.pure
  refine ⟨⟨rewrittenPure, ?_⟩, same⟩
  show Measure.MeasurableMap _ _ _
  rw [same]
  exact evidence.measurable

/-- A bind whose continuation's reading has a rewrite with its kernel, with its
source kept, rewrites at the bind's reading. -/
@[trust_claim] theorem bind_congr_firstOrder {context : Syntax.Core.Ctx} {first ty : Syntax.Type.Ty}
    {left right : Syntax.Type.Grade} (program : Syntax.Core.Code context left first)
    {body rewritten : Syntax.Core.Code (first :: context) right ty}
    {environment : Carrier.Space.FirstOrderContext context} {result : Syntax.FirstOrder ty}
    (bound : Syntax.FirstOrder first)
    (reading : Safe.FirstOrder.FirstOrderInterpretation environment result
      (Syntax.Core.Phrase.bind program body))
    (bodyReading : Safe.FirstOrder.FirstOrderInterpretation
      (Carrier.Space.FirstOrderContext.cons bound environment) result body)
    (bodySound : ∃ rewrittenBody : Safe.FirstOrder.FirstOrderInterpretation
        (Carrier.Space.FirstOrderContext.cons bound environment) result rewritten,
      ∀ input, rewrittenBody.kernel input = bodyReading.kernel input) :
    ∃ rewrittenReading : Safe.FirstOrder.FirstOrderInterpretation environment result
        (Syntax.Core.Phrase.bind program rewritten),
      ∀ input, rewrittenReading.kernel input = reading.kernel input := by
  obtain ⟨rewrittenBody, same⟩ := bodySound
  have rewrittenReading : Safe.FirstOrder.FirstOrderInterpretation environment result
      (Syntax.Core.Phrase.bind program rewritten) :=
    Safe.FirstOrder.FirstOrderInterpretation.bind (reading.source (a := bound)) rewrittenBody
  refine ⟨rewrittenReading, fun input => ?_⟩
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply bound rewrittenReading
      rewrittenBody input,
    Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply bound reading bodyReading input]
  refine congrArg (Measure.Measure.bind _) (Measure.Kernel.ext fun point => ?_)
  rw [Measure.Kernel.precomp_apply, Measure.Kernel.precomp_apply]
  exact same _

/-- A bind whose source's reading has a rewrite with its kernel, with its
continuation kept, rewrites at the bind's reading. -/
@[trust_claim] theorem bind_source_firstOrder {context : Syntax.Core.Ctx}
    {first ty : Syntax.Type.Ty} {left right : Syntax.Type.Grade}
    {program rewritten : Syntax.Core.Code context left first}
    (body : Syntax.Core.Code (first :: context) right ty)
    {environment : Carrier.Space.FirstOrderContext context} {result : Syntax.FirstOrder ty}
    (bound : Syntax.FirstOrder first)
    (reading : Safe.FirstOrder.FirstOrderInterpretation environment result
      (Syntax.Core.Phrase.bind program body))
    (bodyReading : Safe.FirstOrder.FirstOrderInterpretation
      (Carrier.Space.FirstOrderContext.cons bound environment) result body)
    (sourceSound :
      ∃ rewrittenSource : Safe.FirstOrder.FirstOrderInterpretation environment bound rewritten,
        ∀ input, rewrittenSource.kernel input = (reading.source (a := bound)).kernel input) :
    ∃ rewrittenReading : Safe.FirstOrder.FirstOrderInterpretation environment result
        (Syntax.Core.Phrase.bind rewritten body),
      ∀ input, rewrittenReading.kernel input = reading.kernel input := by
  obtain ⟨rewrittenSource, same⟩ := sourceSound
  have rewrittenReading : Safe.FirstOrder.FirstOrderInterpretation environment result
      (Syntax.Core.Phrase.bind rewritten body) :=
    Safe.FirstOrder.FirstOrderInterpretation.bind rewrittenSource bodyReading
  refine ⟨rewrittenReading, fun input => ?_⟩
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply bound rewrittenReading bodyReading
      input,
    Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply bound reading bodyReading input]
  exact congrArg (fun measure => Measure.Measure.bind measure _) (same input)

/-! ### The spine, on regions

`spineWith` simplifies under a substitution. What it keeps is the substituted
phrase's law: wherever the phrase with the substitution applied is safe, so is
the simplification, with the same meaning (`spineWith_lawSound`). It rewrites
only at `bind` and `ret` and substitutes into every other node, so there the
simplification is the substituted phrase itself. -/

/-- A bind of a returned value simplifies soundly under a substitution, inlined
when the reduced value is cheap and kept as a bind otherwise. -/
@[trust_claim] theorem spine_return_lawSound {source target : Syntax.Core.Ctx}
    {first ty : Syntax.Type.Ty} {right : Syntax.Type.Grade} (value : Syntax.Core.Val source first)
    (body : Syntax.Core.Code (first :: source) right ty)
    (substitution : RePPL.Ch.Syntax.Binding.Substitution source target)
    (bodySound : ∀ {inner : Syntax.Core.Ctx}
      (bodySubstitution : RePPL.Ch.Syntax.Binding.Substitution (first :: source) inner),
      LawRefines (body.subst bodySubstitution) (body.spineWith bodySubstitution)) :
    LawRefines ((Syntax.Core.Phrase.bind (.ret value) body).subst substitution)
      ((Syntax.Core.Phrase.bind (.ret value) body).spineWith substitution) := by
  show LawRefines
    (Syntax.Core.Phrase.bind (.ret (value.subst substitution)) (body.subst substitution.lift))
    (if ((value.subst substitution).project).cheap then
      body.spineWith (substitution.push (value.subst substitution).project)
    else
      Syntax.Core.Phrase.bind (.ret (value.subst substitution).project)
        (body.spineWith substitution.lift))
  split
  · refine (ret_bind_lawRefines (project_lawRefines (value.subst substitution))
        (body.subst substitution.lift)).trans
      ?_
    rw [Syntax.Core.Phrase.instantiate, Syntax.Core.Phrase.subst_comp,
      RePPL.Ch.Syntax.Binding.Substitution.comp_lift_single]
    exact bodySound _
  · exact (bind_source_lawRefines _
        (ret_congr_lawRefines (project_lawRefines (value.subst substitution)))).trans
      (bind_congr_lawRefines _ (bodySound substitution.lift))

/-- `spineWith` is sound on regions at every judgment, against the phrase with
the substitution applied. At a node other than `bind` and `ret` it substitutes,
so there the two are one phrase. -/
@[trust_claim] theorem spineWith_lawSound {source : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase source judgment) :
    ∀ {target : Syntax.Core.Ctx}
      (substitution : RePPL.Ch.Syntax.Binding.Substitution source target),
      LawRefines (phrase.subst substitution) (phrase.spineWith substitution) := by
  induction phrase
  case ret value _ =>
    intro target substitution
    exact ret_congr_lawRefines (project_lawRefines (value.subst substitution))
  case bind program body programSound bodySound =>
    intro target substitution
    clear programSound
    cases program
    case ret value => exact spine_return_lawSound value body substitution bodySound
    all_goals exact bind_congr_lawRefines _ (bodySound substitution.lift)
  all_goals
    intro target substitution
    exact LawRefines.refl _

/-- A bind of a returned value, simplified before any inlining, is sound on
regions. -/
@[trust_claim] theorem spine_here_return_lawSound {context : Syntax.Core.Ctx}
    {first ty : Syntax.Type.Ty} {right : Syntax.Type.Grade} (value : Syntax.Core.Val context first)
    (body : Syntax.Core.Code (first :: context) right ty) (bodySound : LawRefines body body.spine) :
    LawRefines (.bind (.ret value) body)
      (Syntax.Core.Phrase.spineBindHere (.ret value) body fun _ => body.spine) := by
  show LawRefines _
    (if (value.project).cheap then
      body.spineWith (RePPL.Ch.Syntax.Binding.Substitution.single value.project)
    else Syntax.Core.Phrase.bind (.ret value.project) body.spine)
  split
  · exact (ret_bind_lawRefines (project_lawRefines value) body).trans
      (spineWith_lawSound body (RePPL.Ch.Syntax.Binding.Substitution.single value.project))
  · exact (bind_source_lawRefines _ (ret_congr_lawRefines (project_lawRefines value))).trans
      (bind_congr_lawRefines _ bodySound)

/-- `spine` is sound on regions at every judgment. -/
@[trust_claim] theorem spine_lawSound {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) : LawRefines phrase phrase.spine := by
  induction phrase
  case ret value _ => exact ret_congr_lawRefines (project_lawRefines value)
  case bind program body programSound bodySound =>
    clear programSound
    cases program
    case ret value => exact spine_here_return_lawSound value body bodySound
    all_goals exact bind_congr_lawRefines _ bodySound
  all_goals exact LawRefines.refl _

/-- `spineAfter` is sound on regions at every judgment: the kept binds by
congruence, and the rest as `spine`. -/
@[trust_claim] theorem spineAfter_lawSound_at (kept : Nat) :
    ∀ {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
      (phrase : Syntax.Core.Phrase context judgment),
      LawRefines phrase (phrase.spineAfter kept) := by
  induction kept with
  | zero => exact spine_lawSound
  | succ kept keptSound =>
      intro context judgment phrase
      cases phrase
      case bind program body => exact bind_congr_lawRefines program (keptSound body)
      all_goals exact LawRefines.refl _

/-- Every first-order reading of a program gives one of its simplification
after its first `kept` binds with the same kernel. -/
@[trust_claim] theorem spineAfter_lawSound {context : Syntax.Core.Ctx} {grade : Syntax.Type.Grade}
    {ty : Syntax.Type.Ty} {environment : Carrier.Space.FirstOrderContext context}
    {result : Syntax.FirstOrder ty} (kept : Nat) (program : Syntax.Core.Code context grade ty)
    (reading : Safe.FirstOrder.FirstOrderInterpretation environment result program) :
    ∃ simplifiedReading : Safe.FirstOrder.FirstOrderInterpretation environment result
        (program.spineAfter kept),
      simplifiedReading.kernel = reading.kernel := by
  obtain ⟨simplifiedReading, same⟩ :=
    LawRefines.kernel (spineAfter_lawSound_at kept program) reading
  exact ⟨simplifiedReading, Measure.Kernel.ext same⟩

end RePPL.Ch.Meaning.Rewrite.Spine
