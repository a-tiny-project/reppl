module

public import RePPL.Ch.Meaning.Safe.Rules
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Meaning.Safe.Equations
public import RePPL.Ch.Meaning.Safe.Substituted
meta import Trust.Claim

@[expose] public section

set_option compiler.relaxedMetaCheck true
set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.Tactic

open Probability

variable {context : Syntax.Core.Ctx}

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.atGrade {result : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade} {body : Syntax.Core.Code context .prob result}
    {region : Region context} (bodySafe : Safe body region) :
    Safe (Syntax.Core.Code.atGrade grade body) region := by
  cases grade
  · exact bodySafe
  · exact Safe.lift bodySafe

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.seq {first result : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade} {source : Syntax.Core.Code context grade first}
    {body : Syntax.Core.Code (first :: context) grade result} {region : Region context}
    (sourceSafe : Safe source region) (bodySafe : Safe body (region.extend first)) :
    Safe (Syntax.Core.Code.seq source body) region := by
  cases grade <;> exact Meaning.bind_safe source body sourceSafe bodySafe

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.promoteLift {result : Syntax.Type.Ty}
    {program : Syntax.Core.Code context .prob result} {region : Region context}
    (source : Safe program region) : Safe (.promote (.lift program)) region := by
  refine Safe.promoteOn (Safe.lift source) fun point => ?_
  rw [Safe.lift_apply]
  exact QuasiBorel.SFinite.ofProbability_probability _

/-- A phrase safe everywhere is safe on every region. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.of_univ {judgment : Syntax.Core.Judgment}
    {phrase : Syntax.Core.Phrase context judgment} {region : Region context}
    (safe : Safe phrase Measure.Set.univ) : Safe phrase region :=
  safe_restrict phrase (fun _ _ => trivial) safe

/-- The newest variable reads the first component. -/
theorem lookup_head {ty : Syntax.Type.Ty}
    (point : (Space.Types.environment (ty :: context)).Carrier) :
    Space.Types.lookup (Syntax.Core.Var.head : Syntax.Core.Var (ty :: context) ty) point =
      point.1 :=
  rfl

/-- An older variable reads the rest of the environment. -/
theorem lookup_tail {bound ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var context ty)
    (point : (Space.Types.environment (bound :: context)).Carrier) :
    Space.Types.lookup (Syntax.Core.Var.tail boundVar : Syntax.Core.Var (bound :: context) ty)
        point = Space.Types.lookup boundVar point.2 :=
  rfl

/-- A weakened phrase is safe everywhere when the phrase is. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.weaken {judgment : Syntax.Core.Judgment}
    {phrase : Syntax.Core.Phrase context judgment} {bound : Syntax.Type.Ty}
    (safe : Safe phrase Measure.Set.univ) : Safe (phrase.weaken bound) Measure.Set.univ :=
  Safe.rename phrase _ safe

/-- The closed Uniform draw is safe on every region. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.uniform {region : Region context} :
    Safe (Syntax.Core.Uniform : Syntax.Core.Code context .prob (.real .unitInterval)) region :=
  Safe.prim _ Safe.argsNil

/-- A mean is safe where its tensor is. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.mean {shape : Syntax.Type.Shape}
    {element : Syntax.Type.Ty} (numeric : Syntax.Core.Numeric element)
    {tensor : Syntax.Core.Val context (.tensor shape element)} {region : Region context}
    (tensorSafe : Safe tensor region) : Safe (Syntax.Core.Val.mean numeric tensor) region := by
  cases numeric with
  | real domain row => exact Safe.binary _ (Safe.literal _ _) (Safe.reduce _ _ tensorSafe)

/-- A conditioned computation is safe where its source is and its likelihood is
beside the source's values. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.condition {result : Syntax.Type.Ty}
    {source : Syntax.Core.Code context .prob result}
    {likelihood : Syntax.Core.Val (result :: context) (.real .nonneg)} {region : Region context}
    (sourceSafe : Safe source region) (likelihoodSafe : Safe likelihood (region.extend result)) :
    Safe (Syntax.Core.Code.condition source likelihood) region :=
  Meaning.bind_safe _ _ sourceSafe
    (Meaning.bind_safe _ _ (Safe.score likelihoodSafe) (Safe.ret (Safe.var _)))

/-- The real Uniform draw is safe on every region. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.uniformReal {region : Region context} :
    Safe (Syntax.Core.Code.uniformReal : Syntax.Core.Code context .prob (.real .all)) region :=
  Meaning.bind_safe _ _ Safe.uniform (Safe.ret (Safe.unary _ (Safe.var _)))

/-! The images premise of `Safe.subst`, `∀ boundVar, Safe (substitution boundVar)`,
read one variable at a time, at each combinator of
`Syntax.Binding.Substitution`. A substitution out of the empty context has no
variable (`safeBeneath?`). -/

/-- The identity's image is a variable. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.idImage {context : Syntax.Core.Ctx}
    {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var context ty) :
    Safe (Syntax.Binding.Substitution.id boundVar) Measure.Set.univ :=
  Safe.var boundVar

/-- A renaming's image is a variable. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.ofRenamingImage {source target : Syntax.Core.Ctx}
    {ty : Syntax.Type.Ty} {contextMap : Syntax.Binding.Renaming source target}
    (boundVar : Syntax.Core.Var source ty) :
    Safe (Syntax.Binding.Substitution.ofRenaming contextMap boundVar) Measure.Set.univ :=
  Safe.var _

/-- A pushed substitution's image is the pushed value or the substitution's. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.pushImage {source target : Syntax.Core.Ctx}
    {bound ty : Syntax.Type.Ty} {substitution : Syntax.Binding.Substitution source target}
    {value : Syntax.Core.Val target bound} (boundVar : Syntax.Core.Var (bound :: source) ty)
    (head : Safe value Measure.Set.univ)
    (tail : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
      Safe (substitution boundVar) Measure.Set.univ) :
    Safe (substitution.push value boundVar) Measure.Set.univ :=
  Safe.Substituted.push_safe head tail

/-- A lifted substitution's image is the new variable or a weakened image. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.liftImage {source target : Syntax.Core.Ctx}
    {bound ty : Syntax.Type.Ty} {substitution : Syntax.Binding.Substitution source target}
    (boundVar : Syntax.Core.Var (bound :: source) ty)
    (images : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
      Safe (substitution boundVar) Measure.Set.univ) :
    Safe (substitution.lift (bound := bound) boundVar) Measure.Set.univ := by
  cases boundVar with
  | head => exact Safe.var _
  | tail boundVar => exact Safe.weaken (images boundVar)

/-- A single substitution's image is the replacement or a variable. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.singleImage {context : Syntax.Core.Ctx}
    {bound ty : Syntax.Type.Ty} {replacement : Syntax.Core.Val context bound}
    (boundVar : Syntax.Core.Var (bound :: context) ty) (head : Safe replacement Measure.Set.univ) :
    Safe (Syntax.Binding.Substitution.single replacement boundVar) Measure.Set.univ :=
  Safe.Substituted.single_safe head

/-- A head replacement's image is the replacement or a variable. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.replaceHeadImage {context : Syntax.Core.Ctx}
    {bound other ty : Syntax.Type.Ty} {replacement : Syntax.Core.Val (other :: context) bound}
    (boundVar : Syntax.Core.Var (bound :: context) ty) (head : Safe replacement Measure.Set.univ) :
    Safe (Syntax.Binding.Substitution.replaceHead replacement boundVar) Measure.Set.univ := by
  cases boundVar with
  | head => exact head
  | tail boundVar => exact Safe.var _

/-- A composed substitution's image is the first's image substituted by the
second. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.compImage {source middle target : Syntax.Core.Ctx}
    {ty : Syntax.Type.Ty} {first : Syntax.Binding.Substitution source middle}
    {second : Syntax.Binding.Substitution middle target} (boundVar : Syntax.Core.Var source ty)
    (head : Safe (first boundVar) Measure.Set.univ)
    (images : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var middle ty),
      Safe (second boundVar) Measure.Set.univ) :
    Safe (first.comp second boundVar) Measure.Set.univ :=
  Safe.Substituted.comp_safe head images

/-- A renamed substitution's image is the substitution's, renamed. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.renameImage {source middle target : Syntax.Core.Ctx}
    {ty : Syntax.Type.Ty} {substitution : Syntax.Binding.Substitution source middle}
    {contextMap : Syntax.Binding.Renaming middle target} (boundVar : Syntax.Core.Var source ty)
    (head : Safe (substitution boundVar) Measure.Set.univ) :
    Safe (substitution.rename contextMap boundVar) Measure.Set.univ :=
  Safe.rename _ contextMap head

/-- A pre-renamed substitution's image is the substitution's at the renamed
variable. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.preRenameImage {source middle target : Syntax.Core.Ctx}
    {ty : Syntax.Type.Ty} {contextMap : Syntax.Binding.Renaming source middle}
    {substitution : Syntax.Binding.Substitution middle target} (boundVar : Syntax.Core.Var source ty)
    (images : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var middle ty),
      Safe (substitution boundVar) Measure.Set.univ) :
    Safe (Syntax.Binding.Substitution.preRename contextMap substitution boundVar) Measure.Set.univ :=
  images _

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.phraseCall
    {source target : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (callee : Syntax.Core.Phrase source judgment)
    (arguments : Syntax.Binding.Assignment target source)
    (safe : Safe callee Measure.Set.univ)
    (images : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
      Safe (arguments.substitution boundVar) Measure.Set.univ) :
    Safe (callee.call arguments) Measure.Set.univ :=
  Safe.Substituted.phraseCall_safe safe images

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.assignmentConsImage
    {source target : Syntax.Core.Ctx} {bound ty : Syntax.Type.Ty}
    {value : Syntax.Core.Val target bound} {rest : Syntax.Binding.Assignment target source}
    (boundVar : Syntax.Core.Var (bound :: source) ty)
    (head : Safe value Measure.Set.univ)
    (tail : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
      Safe (rest.substitution boundVar) Measure.Set.univ) :
    Safe ((Syntax.Binding.Assignment.cons value rest).substitution boundVar) Measure.Set.univ :=
  Safe.Substituted.assignmentCons_safe head tail

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.assignmentBaseImage
    {source target : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    {images : Syntax.Binding.Substitution source target}
    (boundVar : Syntax.Core.Var source ty)
    (held : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
      Safe (images boundVar) Measure.Set.univ) :
    Safe ((Syntax.Binding.Assignment.base images).substitution boundVar) Measure.Set.univ :=
  Safe.Substituted.assignmentBase_safe held

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.assignmentSubstImage
    {source middle target : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    {arguments : Syntax.Binding.Assignment middle source}
    {after : Syntax.Binding.Substitution middle target}
    (boundVar : Syntax.Core.Var source ty)
    (head : Safe (arguments.substitution boundVar) Measure.Set.univ)
    (images : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var middle ty),
      Safe (after boundVar) Measure.Set.univ) :
    Safe ((arguments.subst after).substitution boundVar) Measure.Set.univ :=
  Safe.Substituted.assignmentSubst_safe head images

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.assignmentRenameImage
    {source middle target : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    {arguments : Syntax.Binding.Assignment middle source}
    {contextMap : Syntax.Binding.Renaming middle target}
    (boundVar : Syntax.Core.Var source ty)
    (head : Safe (arguments.substitution boundVar) Measure.Set.univ) :
    Safe ((arguments.rename contextMap).substitution boundVar) Measure.Set.univ := by
  rw [Syntax.Binding.Assignment.substitution_apply, Syntax.Binding.Assignment.get_rename]
  exact Safe.rename _ contextMap head

end RePPL.Ch.Meaning.Safe.Tactic
