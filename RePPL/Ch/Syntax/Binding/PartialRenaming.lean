module
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Ch.Syntax.Binding.Substitution
public meta import RePPL.Ch.Syntax.Walk.Step
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Binding.PartialRenaming

abbrev _root_.RePPL.Ch.Syntax.Binding.PartialRenaming (source target : Core.Ctx) :=
  {ty : Type.Ty} → Core.Var source ty → Option (Core.Var target ty)

/-- A partial renaming beneath one more binder. Its clauses:
- `lift rename .head = some .head`: the bound variable is kept;
- `lift rename (.tail boundVar) = .tail <$> rename boundVar`: a variable beneath
  it is read by `rename`, one binder deeper.

It splits on the variable alone, with motives computed from the context, so a
step involves no equation between contexts. Each clause states its result's
type, so a reduct names its contexts as lists, not as `headD` or `tail` of one. -/
def lift {source target : Core.Ctx} {bound : Type.Ty} (rename : PartialRenaming source target) :
    PartialRenaming (bound :: source) (bound :: target) :=
  fun {_} boundVar =>
    Core.Var.casesOn (motive := fun context ty _ =>
        (∀ {inner : Type.Ty}, Core.Var context.tail inner → Option (Core.Var target inner)) →
          Option (Core.Var (context.headD bound :: target) ty))
      boundVar
      (fun {_} {ty} _ => (some (Core.Var.head (context := target) (ty := ty)) :
        Option (Core.Var (ty :: target) ty)))
      (fun {_} {ty} {other} boundVar rename =>
        (Option.map (Core.Var.tail (context := target) (other := other) (ty := ty))
          (rename boundVar) : Option (Core.Var (other :: target) ty)))
      rename

theorem lift_head {source target : Core.Ctx} {bound : Type.Ty}
    (rename : PartialRenaming source target) :
    lift rename (Core.Var.head : Core.Var (bound :: source) bound) = some .head :=
  rfl

theorem lift_tail {source target : Core.Ctx} {bound ty : Type.Ty}
    (rename : PartialRenaming source target) (boundVar : Core.Var source ty) :
    lift (bound := bound) rename (.tail boundVar) = Core.Var.tail <$> rename boundVar :=
  rfl

def renameOptionAlgebra :
    Core.Phrase.Algebra (fun source judgment _ =>
      {target : Core.Ctx} →
        PartialRenaming source target →
        Option (Core.Phrase target judgment)) where
  var := fun {_} {_} boundVar {_} rename => Core.Phrase.var <$> rename boundVar
  unit := fun {_} {_} _ => some .unit
  atomEq := fun {_} _ _ left right {_} rename =>
    Core.Phrase.atomEq <$> (left rename) <*> (right rename)
  indexEq := fun {_} {_} _ _ left right {_} rename =>
    Core.Phrase.indexEq <$> (left rename) <*> (right rename)
  indexArith := fun {_} {_} {_} op _ _ left right {_} rename =>
    Core.Phrase.indexArith op <$> (left rename) <*> (right rename)
  literal := fun {_} {_} form value {_} _ => some (.literal form value)
  pair := fun {_} {_} {_} _ _ left right {_} rename =>
    Core.Phrase.pair <$> (left rename) <*> (right rename)
  projectFirst := fun {_} {_} {_} _ child {_} rename => Core.Phrase.projectFirst <$> (child rename)
  projectSecond := fun {_} {_} {_} _ child {_} rename =>
    Core.Phrase.projectSecond <$> (child rename)
  inl := fun {_} {_} {_} _ child {_} rename => Core.Phrase.inl <$> (child rename)
  inr := fun {_} {_} {_} _ child {_} rename => Core.Phrase.inr <$> (child rename)
  valueSumCases := fun {_} {_} {_} {_} _ _ _ scrutinee left right {_} rename =>
    Core.Phrase.valueSumCases <$> (scrutinee rename) <*> (left rename.lift) <*> (right rename.lift)
  lam := fun {_} {_} {_} _ body {_} rename => Core.Phrase.lam <$> (body rename.lift)
  app := fun {_} {_} {_} _ _ function argument {_} rename =>
    Core.Phrase.app <$> (function rename) <*> (argument rename)
  ite := fun {_} {_} _ _ _ condition left right {_} rename =>
    Core.Phrase.ite <$> (condition rename) <*> (left rename) <*> (right rename)
  nullary := fun {_} {_} op {_} _ => some (.nullary op)
  unary := fun {_} {_} {_} op _ operand {_} rename => Core.Phrase.unary op <$> (operand rename)
  binary := fun {_} {_} {_} {_} op _ _ leftOperand rightOperand {_} rename =>
    Core.Phrase.binary op <$> (leftOperand rename) <*> (rightOperand rename)
  reduce := fun {_} {_} {_} op numeric _ child {_} rename =>
    Core.Phrase.reduce op numeric <$> (child rename)
  tabulate := fun {_} {_} {_} _ body {_} rename => Core.Phrase.tabulate <$> (body rename.lift)
  tensorIndex := fun {_} {_} {_} _ _ tensor index {_} rename =>
    Core.Phrase.tensorIndex <$> (tensor rename) <*> (index rename)
  dotGeneral := fun {_} {_} {_} {_} {_} spec numeric valid _ _ lhs rhs {_} rename =>
    Core.Phrase.dotGeneral spec numeric valid <$> (lhs rename) <*> (rhs rename)
  scatterAdd := fun {_} {_} {_} {_} numeric _ _ _ baseTensor indices updates {_} rename =>
    Core.Phrase.scatterAdd numeric <$> (baseTensor rename) <*> (indices rename) <*> (updates rename)
  roll := fun {_} {_} {_} {_} _ child {_} rename => Core.Phrase.roll <$> child rename
  unroll := fun {_} {_} {_} {_} {_} _ same child {_} rename =>
    (fun child => Core.Phrase.unroll child same) <$> child rename
  fold := fun {_} {_} {_} {_} {_} {_} _ _ same algebra tree {_} rename =>
    (fun algebra tree => Core.Phrase.fold algebra tree same) <$> algebra rename <*> tree rename
  argsNil := fun {_} {_} _ => some .argsNil
  argsCons := fun {_} {_} {_} _ _ first rest {_} rename =>
    Core.Phrase.argsCons <$> (first rename) <*> (rest rename)
  ret := fun {_} {_} _ value {_} rename => Core.Phrase.ret <$> (value rename)
  prim := fun {_} primitive _ arguments {_} rename =>
    Core.Phrase.prim primitive <$> (arguments rename)
  lift := fun {_} {_} _ body {_} rename => Core.Phrase.lift <$> (body rename)
  bind := fun {_} {_} {_} {_} {_} _ _ source body {_} rename =>
    Core.Phrase.bind <$> (source rename) <*> (body rename.lift)
  score := fun {_} _ weight {_} rename => Core.Phrase.score <$> (weight rename)
  sumCases := fun {_} {_} {_} {_} {_} _ _ _ scrutinee left right {_} rename =>
    Core.Phrase.sumCases <$> (scrutinee rename) <*> (left rename.lift) <*> (right rename.lift)
  superpose := fun {_} {_} {_} countable _ body {_} rename =>
    Core.Phrase.superpose countable <$> (body rename.lift)
  mem := fun {_} {_} {_} key _ body {_} rename => Core.Phrase.mem key <$> (body rename.lift)
  memRec := fun {_} {_} {_} {_} key order rank _ _ body {_} rename => Core.Phrase.memRec key order rank <$> (body (PartialRenaming.lift rename.lift))
  vmap := fun {_} {_} {_} {_} {_} _ _ values body {_} rename =>
    Core.Phrase.vmap <$> (values rename) <*> (body rename.lift)
  thunk := fun {_} {_} {_} _ body {_} rename => Core.Phrase.thunk <$> (body rename)
  force := fun {_} {_} {_} _ value {_} rename => Core.Phrase.force <$> (value rename)
  promote := fun {_} {_} _ body {_} rename => Core.Phrase.promote <$> (body rename)
  fail := fun {_} {_} {_} _ => some .fail
  fix := fun {_} {_} {_} _ _ initial body {_} rename =>
    Core.Phrase.fix <$> (initial rename) <*> (body (PartialRenaming.lift rename.lift))
  rankFix := fun {_} {_} {_} {_} {_} order rank _ _ _ initial body {_} rename =>
    Core.Phrase.rankFix order rank <$> (initial rename) <*> (body (PartialRenaming.lift rename.lift))
  foldM := fun {_} {_} {_} {_} _ _ _ initial step rows {_} rename =>
    Core.Phrase.foldM <$> (initial rename) <*> (step (PartialRenaming.lift rename.lift)) <*>
      (rows rename)
  normalizeTotal := fun {_} {_} _ body {_} rename => Core.Phrase.normalizeTotal <$> (body rename)

def renameOption {source : Core.Ctx} {judgment : Core.Judgment}
    (phrase : Core.Phrase source judgment) {target : Core.Ctx}
    (rename : PartialRenaming source target) : Option (Core.Phrase target judgment) :=
  Core.Phrase.walk renameOptionAlgebra phrase rename

run_meta Walk.Step.addFoldUnfolding ``renameOption

dsimproc [phrase_walk] renameOption_step (renameOption _ _) := fun e => Walk.Step.foldStep e

theorem lift_agree {source middle target : Core.Ctx} {bound : Type.Ty}
    {rename : Renaming source middle} {reading : PartialRenaming middle target}
    {composite : PartialRenaming source target}
    (agree : ∀ {ty : Type.Ty} (boundVar : Core.Var source ty),
      reading (rename boundVar) = composite boundVar) :
    ∀ {ty : Type.Ty} (boundVar : Core.Var (bound :: source) ty),
      reading.lift (rename.lift boundVar) = composite.lift boundVar
  | _, .head => rfl
  | _, .tail boundVar => by
      show reading.lift (.tail (rename boundVar)) = composite.lift (.tail boundVar)
      rw [lift_tail, lift_tail, agree]

theorem renameOption_rename {source : Core.Ctx} {judgment : Core.Judgment}
    (phrase : Core.Phrase source judgment) :
    ∀ {middle target : Core.Ctx} (rename : Renaming source middle)
      (reading : PartialRenaming middle target) (composite : PartialRenaming source target),
      (∀ {ty : Type.Ty} (boundVar : Core.Var source ty),
          reading (rename boundVar) = composite boundVar) →
        renameOption (phrase.rename rename) reading = renameOption phrase composite := by
  induction phrase with
  | var boundVar =>
      intro _ _ rename reading composite agree
      simp only [phrase_walk, agree]
  | valueSumCases _ _ _ scrutineeIH leftIH rightIH | sumCases _ _ _ scrutineeIH leftIH rightIH =>
      intro _ _ rename reading composite agree
      simp only [phrase_walk, scrutineeIH rename reading composite agree,
        leftIH _ _ _ (lift_agree agree), rightIH _ _ _ (lift_agree agree)]
  | memRec _ _ _ _ _ bodyIH =>
      intro _ _ rename reading composite agree
      simp only [phrase_walk, bodyIH _ _ _ (lift_agree (lift_agree agree))]
  | lam _ bodyIH | tabulate _ bodyIH | superpose _ _ bodyIH | mem _ _ bodyIH =>
      intro _ _ rename reading composite agree
      simp only [phrase_walk, bodyIH _ _ _ (lift_agree agree)]
  | bind _ _ firstIH bodyIH | vmap _ _ firstIH bodyIH =>
      intro _ _ rename reading composite agree
      simp only [phrase_walk, firstIH rename reading composite agree,
        bodyIH _ _ _ (lift_agree agree)]
  | fix _ _ firstIH bodyIH | rankFix _ _ _ _ _ firstIH bodyIH =>
      intro _ _ rename reading composite agree
      simp only [phrase_walk, firstIH rename reading composite agree,
        bodyIH _ _ _ (lift_agree (lift_agree agree))]
  | foldM _ _ _ initialIH stepIH rowsIH =>
      intro _ _ rename reading composite agree
      simp only [phrase_walk, initialIH rename reading composite agree,
        stepIH _ _ _ (lift_agree (lift_agree agree)), rowsIH rename reading composite agree]
  | _ =>
      intro _ _ rename reading composite agree
      simp_all only [phrase_walk]

theorem lift_mapped {source middle target : Core.Ctx} {bound : Type.Ty}
    {reading : PartialRenaming source middle} {rename : Renaming middle target}
    {composite : PartialRenaming source target}
    (agree : ∀ {ty : Type.Ty} (boundVar : Core.Var source ty),
      (reading boundVar).map rename = composite boundVar) :
    ∀ {ty : Type.Ty} (boundVar : Core.Var (bound :: source) ty),
      (reading.lift boundVar).map rename.lift = composite.lift boundVar
  | _, .head => rfl
  | _, .tail boundVar => by
      rw [lift_tail, lift_tail, ← agree]
      cases reading boundVar <;> rfl

theorem rename_renameOption {source : Core.Ctx} {judgment : Core.Judgment}
    (phrase : Core.Phrase source judgment) :
    ∀ {middle target : Core.Ctx} (reading : PartialRenaming source middle)
      (rename : Renaming middle target) (composite : PartialRenaming source target),
      (∀ {ty : Type.Ty} (boundVar : Core.Var source ty),
          (reading boundVar).map rename = composite boundVar) →
        (renameOption phrase reading).map (fun renamed => renamed.rename rename) =
          renameOption phrase composite := by
  induction phrase with
  | var boundVar =>
      intro _ _ reading rename composite agree
      simp only [phrase_walk, ← agree]
      cases reading boundVar <;> rfl
  | unit | literal _ _ | nullary _ | argsNil | fail =>
      intro _ _ _ _ _ _
      rfl
  | projectFirst child childIH
  | projectSecond child childIH
  | inl child childIH
  | inr child childIH
  | unary _ child childIH
  | roll child childIH
  | unroll child _ childIH
  | ret child childIH
  | lift child childIH
  | score child childIH
  | thunk child childIH
  | force child childIH
  | prim _ child childIH
  | reduce _ _ child childIH
  | promote child childIH
  | normalizeTotal child childIH =>
      intro _ _ reading rename composite agree
      simp only [phrase_walk]
      rw [← childIH reading rename composite agree]
      cases renameOption child reading <;> rfl
  | memRec _ _ _ child _ childIH =>
      intro _ _ reading rename composite agree
      simp only [phrase_walk]
      rw [← childIH (PartialRenaming.lift reading.lift) (Renaming.lift rename.lift)
        (PartialRenaming.lift composite.lift) (lift_mapped (lift_mapped agree))]
      cases renameOption child (PartialRenaming.lift reading.lift) <;> rfl
  | lam child childIH | tabulate child childIH | superpose _ child childIH | mem _ child childIH =>
      intro _ _ reading rename composite agree
      simp only [phrase_walk]
      rw [← childIH reading.lift rename.lift composite.lift (lift_mapped agree)]
      cases renameOption child reading.lift <;> rfl
  | atomEq left right leftIH rightIH
  | pair left right leftIH rightIH
  | indexEq left right leftIH rightIH
  | indexArith _ left right leftIH rightIH
  | app left right leftIH rightIH
  | binary _ left right leftIH rightIH
  | tensorIndex left right leftIH rightIH
  | dotGeneral _ _ _ left right leftIH rightIH
  | fold left right _ leftIH rightIH
  | argsCons left right leftIH rightIH =>
      intro _ _ reading rename composite agree
      simp only [phrase_walk]
      rw [← leftIH reading rename composite agree, ← rightIH reading rename composite agree]
      cases renameOption left reading <;> cases renameOption right reading <;> rfl
  | bind left right leftIH rightIH | vmap left right leftIH rightIH =>
      intro _ _ reading rename composite agree
      simp only [phrase_walk]
      rw [← leftIH reading rename composite agree,
        ← rightIH reading.lift rename.lift composite.lift (lift_mapped agree)]
      cases renameOption left reading <;> cases renameOption right reading.lift <;> rfl
  | fix left right leftIH rightIH | rankFix _ _ left right _ leftIH rightIH =>
      intro _ _ reading rename composite agree
      simp only [phrase_walk]
      rw [← leftIH reading rename composite agree,
        ← rightIH (PartialRenaming.lift reading.lift) (Renaming.lift rename.lift)
          (PartialRenaming.lift composite.lift) (lift_mapped (lift_mapped agree))]
      cases renameOption left reading <;>
        cases renameOption right (PartialRenaming.lift reading.lift) <;>
        rfl
  | foldM first second third firstIH secondIH thirdIH =>
      intro _ _ reading rename composite agree
      simp only [phrase_walk]
      rw [← firstIH reading rename composite agree,
        ← secondIH (PartialRenaming.lift reading.lift) (Renaming.lift rename.lift)
          (PartialRenaming.lift composite.lift) (lift_mapped (lift_mapped agree)),
        ← thirdIH reading rename composite agree]
      cases renameOption first reading <;>
        cases renameOption second (PartialRenaming.lift reading.lift) <;>
        cases renameOption third reading <;>
        rfl
  | ite first second third firstIH secondIH thirdIH
  | scatterAdd _ first second third firstIH secondIH thirdIH =>
      intro _ _ reading rename composite agree
      simp only [phrase_walk]
      rw [← firstIH reading rename composite agree, ← secondIH reading rename composite agree,
        ← thirdIH reading rename composite agree]
      cases renameOption first reading <;>
        cases renameOption second reading <;>
        cases renameOption third reading <;>
        rfl
  | valueSumCases first second third firstIH secondIH thirdIH
  | sumCases first second third firstIH secondIH thirdIH =>
      intro _ _ reading rename composite agree
      simp only [phrase_walk]
      rw [← firstIH reading rename composite agree,
        ← secondIH reading.lift rename.lift composite.lift (lift_mapped agree),
        ← thirdIH reading.lift rename.lift composite.lift (lift_mapped agree)]
      cases renameOption first reading <;>
        cases renameOption second reading.lift <;>
        cases renameOption third reading.lift <;>
        rfl

/-- Weakening commutes with a partial renaming beneath the new binder. -/
theorem renameOption_weaken {source target : Core.Ctx} {judgment : Core.Judgment}
    (phrase : Core.Phrase source judgment) (reading : PartialRenaming source target) (bound : Type.Ty) :
    renameOption (phrase.weaken bound) (PartialRenaming.lift reading) =
      (renameOption phrase reading).map (fun kept => kept.weaken bound) :=
  (renameOption_rename phrase (Renaming.weaken bound) (PartialRenaming.lift reading)
    (fun {_} boundVar => Core.Var.tail <$> reading boundVar) (fun _ => rfl)).trans
    (rename_renameOption phrase reading (Renaming.weaken bound)
      (fun {_} boundVar => Core.Var.tail <$> reading boundVar)
      (fun boundVar => by cases reading boundVar <;> rfl)).symm

theorem renameOption_identity {context : Core.Ctx} {judgment : Core.Judgment}
    (phrase : Core.Phrase context judgment) :
    renameOption phrase (fun {_} boundVar => some boundVar) = some phrase := by
  have lift_identity {context : Core.Ctx} {bound : Type.Ty} : (PartialRenaming.lift
        (source := context) (target := context) (bound := bound)
        (fun {value} (boundVar : Core.Var context value) => some boundVar) :
        PartialRenaming (bound :: context) (bound :: context)) =
      ((fun {value} (boundVar : Core.Var (bound :: context) value) => some boundVar) :
        PartialRenaming (bound :: context) (bound :: context)) := by
    funext value boundVar
    cases boundVar <;> rfl
  induction phrase <;> simp_all [phrase_walk] <;> rfl

def dropHead? {context : Core.Ctx} {bound : Type.Ty} {judgment : Core.Judgment}
    (phrase : Core.Phrase (bound :: context) judgment) : Option (Core.Phrase context judgment) :=
  renameOption phrase fun {_} boundVar =>
    match boundVar with
    | .head => none
    | .tail outer => some outer

private theorem lift_inverse {source target : Core.Ctx} {bound : Type.Ty}
    {reading : PartialRenaming source target} {back : Renaming target source}
    (inverse : ∀ {ty : Type.Ty} (boundVar : Core.Var source ty) (image : Core.Var target ty),
      reading boundVar = some image → back image = boundVar) :
    ∀ {ty : Type.Ty} (boundVar : Core.Var (bound :: source) ty)
      (image : Core.Var (bound :: target) ty),
      reading.lift boundVar = some image → back.lift image = boundVar
  | _, .head, _, defined => by
      cases defined
      rfl
  | _, .tail boundVar, image, defined => by
      rw [lift_tail] at defined
      revert defined
      cases found : reading boundVar with
      | none => intro defined; cases defined
      | some outer =>
          intro defined
          cases defined
          exact congrArg Core.Var.tail (inverse boundVar outer found)

@[trust_claim] theorem rename_of_renameOption {source : Core.Ctx} {judgment : Core.Judgment}
    (phrase : Core.Phrase source judgment) :
    ∀ {target : Core.Ctx} (reading : PartialRenaming source target) (back : Renaming target source),
      (∀ {ty : Type.Ty} (boundVar : Core.Var source ty) (image : Core.Var target ty),
          reading boundVar = some image → back image = boundVar) →
        ∀ {renamed : Core.Phrase target judgment},
          renameOption phrase reading = some renamed → renamed.rename back = phrase := by
  induction phrase with
  | var boundVar =>
      intro _ reading back inverse renamed defined
      change Core.Phrase.var <$> reading boundVar = some renamed at defined
      revert defined
      cases found : reading boundVar with
      | none => intro defined; cases defined
      | some image =>
          intro defined
          cases defined
          exact congrArg Core.Phrase.var (inverse boundVar image found)
  | unit | literal _ _ | nullary _ | argsNil | fail =>
      intro _ _ _ _ _ defined
      cases defined
      rfl
  | projectFirst child childIH
  | projectSecond child childIH
  | inl child childIH
  | inr child childIH
  | roll child childIH
  | unroll child _ childIH
  | ret child childIH
  | lift child childIH
  | score child childIH
  | thunk child childIH
  | force child childIH
  | prim _ child childIH
  | reduce _ _ child childIH
  | unary _ child childIH
  | promote child childIH
  | normalizeTotal child childIH =>
      intro _ reading back inverse renamed defined
      dsimp only [phrase_walk] at defined
      revert defined
      cases found : renameOption child reading with
      | none => intro defined; cases defined
      | some image =>
          intro defined
          cases defined
          simp only [phrase_walk, childIH reading back inverse found]
  | memRec _ _ _ child _ childIH =>
      intro _ reading back inverse renamed defined
      dsimp only [phrase_walk] at defined
      revert defined
      cases found : renameOption child (PartialRenaming.lift reading.lift) with
      | none => intro defined; cases defined
      | some image =>
          intro defined
          cases defined
          simp only [phrase_walk, childIH (PartialRenaming.lift reading.lift)
            (Renaming.lift back.lift) (lift_inverse (lift_inverse inverse)) found]
  | lam child childIH | tabulate child childIH | superpose _ child childIH | mem _ child childIH =>
      intro _ reading back inverse renamed defined
      dsimp only [phrase_walk] at defined
      revert defined
      cases found : renameOption child reading.lift with
      | none => intro defined; cases defined
      | some image =>
          intro defined
          cases defined
          simp only [phrase_walk, childIH reading.lift back.lift (lift_inverse inverse) found]
  | atomEq left right leftIH rightIH
  | pair left right leftIH rightIH
  | indexEq left right leftIH rightIH
  | indexArith _ left right leftIH rightIH
  | binary _ left right leftIH rightIH
  | app left right leftIH rightIH
  | tensorIndex left right leftIH rightIH
  | dotGeneral _ _ _ left right leftIH rightIH
  | fold left right _ leftIH rightIH
  | argsCons left right leftIH rightIH =>
      intro _ reading back inverse renamed defined
      dsimp only [phrase_walk] at defined
      revert defined
      cases leftFound : renameOption left reading <;>
        cases rightFound : renameOption right reading <;>
        intro defined <;>
        cases defined
      simp only [phrase_walk, leftIH reading back inverse leftFound,
        rightIH reading back inverse rightFound]
  | bind left right leftIH rightIH | vmap left right leftIH rightIH =>
      intro _ reading back inverse renamed defined
      dsimp only [phrase_walk] at defined
      revert defined
      cases leftFound : renameOption left reading <;>
        cases rightFound : renameOption right reading.lift <;>
        intro defined <;>
        cases defined
      simp only [phrase_walk, leftIH reading back inverse leftFound,
        rightIH reading.lift back.lift (lift_inverse inverse) rightFound]
  | fix left right leftIH rightIH | rankFix _ _ left right _ leftIH rightIH =>
      intro _ reading back inverse renamed defined
      dsimp only [phrase_walk] at defined
      revert defined
      cases leftFound : renameOption left reading <;>
        cases rightFound : renameOption right (PartialRenaming.lift reading.lift) <;>
        intro defined <;>
        cases defined
      simp only [phrase_walk, leftIH reading back inverse leftFound,
        rightIH (PartialRenaming.lift reading.lift) (Renaming.lift back.lift)
          (lift_inverse (lift_inverse inverse)) rightFound]
  | foldM first second third firstIH secondIH thirdIH =>
      intro _ reading back inverse renamed defined
      dsimp only [phrase_walk] at defined
      revert defined
      cases firstFound : renameOption first reading <;>
        cases secondFound : renameOption second (PartialRenaming.lift reading.lift) <;>
        cases thirdFound : renameOption third reading <;>
        intro defined <;>
        cases defined
      simp only [phrase_walk, firstIH reading back inverse firstFound,
        secondIH (PartialRenaming.lift reading.lift) (Renaming.lift back.lift)
          (lift_inverse (lift_inverse inverse)) secondFound,
        thirdIH reading back inverse thirdFound]
  | ite first second third firstIH secondIH thirdIH
  | scatterAdd _ first second third firstIH secondIH thirdIH =>
      intro _ reading back inverse renamed defined
      dsimp only [phrase_walk] at defined
      revert defined
      cases firstFound : renameOption first reading <;>
        cases secondFound : renameOption second reading <;>
        cases thirdFound : renameOption third reading <;>
        intro defined <;>
        cases defined
      simp only [phrase_walk, firstIH reading back inverse firstFound,
        secondIH reading back inverse secondFound, thirdIH reading back inverse thirdFound]
  | valueSumCases first second third firstIH secondIH thirdIH
  | sumCases first second third firstIH secondIH thirdIH =>
      intro _ reading back inverse renamed defined
      dsimp only [phrase_walk] at defined
      revert defined
      cases firstFound : renameOption first reading <;>
        cases secondFound : renameOption second reading.lift <;>
        cases thirdFound : renameOption third reading.lift <;>
        intro defined <;>
        cases defined
      simp only [phrase_walk, firstIH reading back inverse firstFound,
        secondIH reading.lift back.lift (lift_inverse inverse) secondFound,
        thirdIH reading.lift back.lift (lift_inverse inverse) thirdFound]

theorem isSome_fmap {α β : Type} (map : α → β) (option : Option α) :
    (map <$> option).isSome = option.isSome := by
  cases option <;> rfl

theorem isSome_seq {α β : Type} (map : Option (α → β)) (option : Option α) :
    (map <*> option).isSome = (map.isSome && option.isSome) := by
  cases map <;> cases option <;> rfl

theorem lift_isSome {source target wide : Core.Ctx} {bound : Type.Ty}
    {reading : PartialRenaming source target} {wider : PartialRenaming source wide}
    (widens : ∀ {ty : Type.Ty} (boundVar : Core.Var source ty),
      (reading boundVar).isSome → (wider boundVar).isSome) :
    ∀ {ty : Type.Ty} (boundVar : Core.Var (bound :: source) ty),
      (lift reading boundVar).isSome → (lift wider boundVar).isSome
  | _, .head, _ => rfl
  | _, .tail boundVar, found => by
      rw [lift_tail, isSome_fmap] at found ⊢
      exact widens boundVar found

/-- A partial renaming defined wherever another is renames whatever that one
renames. -/
theorem renameOption_isSome_of {source : Core.Ctx} {judgment : Core.Judgment}
    (phrase : Core.Phrase source judgment) :
    ∀ {target wide : Core.Ctx} (reading : PartialRenaming source target)
      (wider : PartialRenaming source wide),
      (∀ {ty : Type.Ty} (boundVar : Core.Var source ty),
          (reading boundVar).isSome → (wider boundVar).isSome) →
        (renameOption phrase reading).isSome → (renameOption phrase wider).isSome := by
  induction phrase with
  | var boundVar =>
      intro _ _ reading wider widens found
      change (Core.Phrase.var <$> reading boundVar).isSome at found
      change (Core.Phrase.var <$> wider boundVar).isSome
      rw [isSome_fmap] at found ⊢
      exact widens boundVar found
  | unit | literal _ _ | nullary _ | argsNil | fail =>
      intro _ _ _ _ _ _
      rfl
  | projectFirst child childIH
  | projectSecond child childIH
  | inl child childIH
  | inr child childIH
  | roll child childIH
  | unroll child _ childIH
  | ret child childIH
  | lift child childIH
  | score child childIH
  | thunk child childIH
  | force child childIH
  | prim _ child childIH
  | reduce _ _ child childIH
  | unary _ child childIH
  | promote child childIH
  | normalizeTotal child childIH =>
      intro _ _ reading wider widens found
      dsimp only [phrase_walk] at found ⊢
      rw [isSome_fmap] at found ⊢
      exact childIH reading wider widens found
  | memRec _ _ _ child _ childIH =>
      intro _ _ reading wider widens found
      dsimp only [phrase_walk] at found ⊢
      rw [isSome_fmap] at found ⊢
      exact childIH _ _ (lift_isSome (lift_isSome widens)) found
  | lam child childIH | tabulate child childIH | superpose _ child childIH | mem _ child childIH =>
      intro _ _ reading wider widens found
      dsimp only [phrase_walk] at found ⊢
      rw [isSome_fmap] at found ⊢
      exact childIH _ _ (lift_isSome widens) found
  | atomEq left right leftIH rightIH
  | pair left right leftIH rightIH
  | indexEq left right leftIH rightIH
  | indexArith _ left right leftIH rightIH
  | binary _ left right leftIH rightIH
  | app left right leftIH rightIH
  | tensorIndex left right leftIH rightIH
  | dotGeneral _ _ _ left right leftIH rightIH
  | fold left right _ leftIH rightIH
  | argsCons left right leftIH rightIH =>
      intro _ _ reading wider widens found
      dsimp only [phrase_walk] at found ⊢
      rw [isSome_seq, isSome_fmap] at found ⊢
      exact Bool.and_eq_true_iff.2 ⟨leftIH reading wider widens (Bool.and_eq_true_iff.1 found).1,
        rightIH reading wider widens (Bool.and_eq_true_iff.1 found).2⟩
  | bind left right leftIH rightIH | vmap left right leftIH rightIH =>
      intro _ _ reading wider widens found
      dsimp only [phrase_walk] at found ⊢
      rw [isSome_seq, isSome_fmap] at found ⊢
      exact Bool.and_eq_true_iff.2 ⟨leftIH reading wider widens (Bool.and_eq_true_iff.1 found).1,
        rightIH _ _ (lift_isSome widens) (Bool.and_eq_true_iff.1 found).2⟩
  | fix left right leftIH rightIH | rankFix _ _ left right _ leftIH rightIH =>
      intro _ _ reading wider widens found
      dsimp only [phrase_walk] at found ⊢
      rw [isSome_seq, isSome_fmap] at found ⊢
      exact Bool.and_eq_true_iff.2 ⟨leftIH reading wider widens (Bool.and_eq_true_iff.1 found).1,
        rightIH _ _ (lift_isSome (lift_isSome widens)) (Bool.and_eq_true_iff.1 found).2⟩
  | foldM first second third firstIH secondIH thirdIH =>
      intro _ _ reading wider widens found
      dsimp only [phrase_walk] at found ⊢
      rw [isSome_seq, isSome_seq, isSome_fmap] at found ⊢
      obtain ⟨⟨firstFound, secondFound⟩, thirdFound⟩ :=
        And.imp_left Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 found)
      exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2
        ⟨firstIH reading wider widens firstFound,
          secondIH _ _ (lift_isSome (lift_isSome widens)) secondFound⟩,
        thirdIH reading wider widens thirdFound⟩
  | ite first second third firstIH secondIH thirdIH
  | scatterAdd _ first second third firstIH secondIH thirdIH =>
      intro _ _ reading wider widens found
      dsimp only [phrase_walk] at found ⊢
      rw [isSome_seq, isSome_seq, isSome_fmap] at found ⊢
      obtain ⟨⟨firstFound, secondFound⟩, thirdFound⟩ :=
        And.imp_left Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 found)
      exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2
        ⟨firstIH reading wider widens firstFound, secondIH reading wider widens secondFound⟩,
        thirdIH reading wider widens thirdFound⟩
  | valueSumCases first second third firstIH secondIH thirdIH
  | sumCases first second third firstIH secondIH thirdIH =>
      intro _ _ reading wider widens found
      dsimp only [phrase_walk] at found ⊢
      rw [isSome_seq, isSome_seq, isSome_fmap] at found ⊢
      obtain ⟨⟨firstFound, secondFound⟩, thirdFound⟩ :=
        And.imp_left Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 found)
      exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2
        ⟨firstIH reading wider widens firstFound,
          secondIH _ _ (lift_isSome widens) secondFound⟩,
        thirdIH _ _ (lift_isSome widens) thirdFound⟩

theorem lift_substitution_agree {source erased target targetErased : Core.Ctx} {bound : Type.Ty}
    (reading : PartialRenaming source erased) (targetReading : PartialRenaming target targetErased)
    (substitution : Substitution source target)
    (erasedSubstitution : Substitution erased targetErased)
    (agree : ∀ {ty : Type.Ty} (boundVar : Core.Var source ty),
      renameOption (substitution boundVar) targetReading =
        (reading boundVar).map (fun image => erasedSubstitution image)) :
    ∀ {ty : Type.Ty} (boundVar : Core.Var (bound :: source) ty),
      renameOption (substitution.lift boundVar) targetReading.lift =
        (reading.lift boundVar).map (fun image => erasedSubstitution.lift image)
  | _, .head => rfl
  | _, .tail boundVar => by
      simp only [Substitution.lift, Core.Phrase.weaken]
      have first :=
        renameOption_rename (substitution boundVar) (Renaming.weaken bound) targetReading.lift
          (fun {ty} (var : Core.Var target ty) => Core.Var.tail <$> targetReading var)
          (by intro ty var; exact lift_tail targetReading var)
      rw [first]
      have second :=
        rename_renameOption (substitution boundVar) targetReading (Renaming.weaken bound)
          (fun {ty} (var : Core.Var target ty) => Core.Var.tail <$> targetReading var)
          (by intro ty var; cases targetReading var <;> rfl)
      rw [← second]
      rw [agree boundVar]
      cases found : reading boundVar <;>
        simp [lift_tail, found]

theorem renameOption_subst {source : Core.Ctx} {judgment : Core.Judgment}
    (phrase : Core.Phrase source judgment) :
    ∀ {erased target targetErased : Core.Ctx} (reading : PartialRenaming source erased)
      (targetReading : PartialRenaming target targetErased)
      (substitution : Substitution source target)
      (erasedSubstitution : Substitution erased targetErased),
      (∀ {ty : Type.Ty} (boundVar : Core.Var source ty),
          renameOption (substitution boundVar) targetReading =
            (reading boundVar).map (fun image => erasedSubstitution image)) →
        renameOption (phrase.subst substitution) targetReading =
          (renameOption phrase reading).map (fun dropped => dropped.subst erasedSubstitution) := by
  induction phrase with
  | var boundVar =>
      intro _ _ _ reading targetReading substitution erasedSubstitution agree
      simp only [phrase_walk]
      rw [agree boundVar]
      cases reading boundVar <;> rfl
  | unit | literal _ _ | nullary _ | argsNil | fail =>
      intro _ _ _ _ _ _ _ _
      rfl
  | projectFirst child childIH
  | projectSecond child childIH
  | inl child childIH
  | inr child childIH
  | roll child childIH
  | unroll child _ childIH
  | ret child childIH
  | lift child childIH
  | score child childIH
  | thunk child childIH
  | force child childIH
  | prim _ child childIH
  | reduce _ _ child childIH
  | unary _ child childIH
  | promote child childIH
  | normalizeTotal child childIH =>
      intro _ _ _ reading targetReading substitution erasedSubstitution agree
      simp only [phrase_walk, childIH reading targetReading substitution erasedSubstitution agree]
      cases renameOption child reading <;> rfl
  | memRec _ _ _ child _ childIH =>
      intro _ _ _ reading targetReading substitution erasedSubstitution agree
      simp only [phrase_walk, childIH (PartialRenaming.lift reading.lift)
        (PartialRenaming.lift targetReading.lift) (Substitution.lift substitution.lift)
        (Substitution.lift erasedSubstitution.lift)
        (lift_substitution_agree reading.lift targetReading.lift substitution.lift
          erasedSubstitution.lift
          (lift_substitution_agree reading targetReading substitution erasedSubstitution agree))]
      cases renameOption child (PartialRenaming.lift reading.lift) <;> rfl
  | lam child childIH | tabulate child childIH | superpose _ child childIH | mem _ child childIH =>
      intro _ _ _ reading targetReading substitution erasedSubstitution agree
      simp only [phrase_walk, childIH reading.lift targetReading.lift substitution.lift
        erasedSubstitution.lift
        (lift_substitution_agree reading targetReading substitution erasedSubstitution agree)]
      cases renameOption child reading.lift <;> rfl
  | atomEq left right leftIH rightIH
  | pair left right leftIH rightIH
  | indexEq left right leftIH rightIH
  | indexArith _ left right leftIH rightIH
  | binary _ left right leftIH rightIH
  | app left right leftIH rightIH
  | tensorIndex left right leftIH rightIH
  | dotGeneral _ _ _ left right leftIH rightIH
  | fold left right _ leftIH rightIH
  | argsCons left right leftIH rightIH =>
      intro _ _ _ reading targetReading substitution erasedSubstitution agree
      simp only [phrase_walk, leftIH reading targetReading substitution erasedSubstitution agree,
        rightIH reading targetReading substitution erasedSubstitution agree]
      cases renameOption left reading <;> cases renameOption right reading <;> rfl
  | bind left right leftIH rightIH | vmap left right leftIH rightIH =>
      intro _ _ _ reading targetReading substitution erasedSubstitution agree
      simp only [phrase_walk, leftIH reading targetReading substitution erasedSubstitution agree,
        rightIH reading.lift targetReading.lift substitution.lift
          erasedSubstitution.lift
          (lift_substitution_agree reading targetReading substitution erasedSubstitution agree)]
      cases renameOption left reading <;> cases renameOption right reading.lift <;> rfl
  | fix left right leftIH rightIH | rankFix _ _ left right _ leftIH rightIH =>
      intro _ _ _ reading targetReading substitution erasedSubstitution agree
      simp only [phrase_walk, leftIH reading targetReading substitution erasedSubstitution agree,
        rightIH (PartialRenaming.lift reading.lift) (PartialRenaming.lift targetReading.lift)
          (Substitution.lift substitution.lift) (Substitution.lift erasedSubstitution.lift)
          (lift_substitution_agree reading.lift targetReading.lift substitution.lift
            erasedSubstitution.lift
            (lift_substitution_agree reading targetReading substitution erasedSubstitution agree))]
      cases renameOption left reading <;>
        cases renameOption right (PartialRenaming.lift reading.lift) <;>
        rfl
  | foldM first second third firstIH secondIH thirdIH =>
      intro _ _ _ reading targetReading substitution erasedSubstitution agree
      simp only [phrase_walk, firstIH reading targetReading substitution erasedSubstitution agree,
        secondIH (PartialRenaming.lift reading.lift) (PartialRenaming.lift targetReading.lift)
          (Substitution.lift substitution.lift) (Substitution.lift erasedSubstitution.lift)
          (lift_substitution_agree reading.lift targetReading.lift substitution.lift
            erasedSubstitution.lift
            (lift_substitution_agree reading targetReading substitution erasedSubstitution agree)),
        thirdIH reading targetReading substitution erasedSubstitution agree]
      cases renameOption first reading <;>
        cases renameOption second (PartialRenaming.lift reading.lift) <;>
        cases renameOption third reading <;>
        rfl
  | ite first second third firstIH secondIH thirdIH
  | scatterAdd _ first second third firstIH secondIH thirdIH =>
      intro _ _ _ reading targetReading substitution erasedSubstitution agree
      simp only [phrase_walk, firstIH reading targetReading substitution erasedSubstitution agree,
        secondIH reading targetReading substitution erasedSubstitution agree,
        thirdIH reading targetReading substitution erasedSubstitution agree]
      cases renameOption first reading <;>
        cases renameOption second reading <;>
        cases renameOption third reading <;>
        rfl
  | valueSumCases first second third firstIH secondIH thirdIH
  | sumCases first second third firstIH secondIH thirdIH =>
      intro _ _ _ reading targetReading substitution erasedSubstitution agree
      simp only [phrase_walk, firstIH reading targetReading substitution erasedSubstitution agree,
        secondIH reading.lift targetReading.lift substitution.lift
          erasedSubstitution.lift
          (lift_substitution_agree reading targetReading substitution erasedSubstitution agree),
        thirdIH reading.lift targetReading.lift substitution.lift
          erasedSubstitution.lift
          (lift_substitution_agree reading targetReading substitution erasedSubstitution agree)]
      cases renameOption first reading <;>
        cases renameOption second reading.lift <;>
        cases renameOption third reading.lift <;>
        rfl

def dropping {context : Core.Ctx} {bound : Type.Ty} : PartialRenaming (bound :: context) context
  | _, .head => none
  | _, .tail outer => some outer

theorem dropHead?_eq {context : Core.Ctx} {bound : Type.Ty} {judgment : Core.Judgment}
    (phrase : Core.Phrase (bound :: context) judgment) :
    dropHead? phrase = renameOption phrase dropping := by
  unfold dropHead?
  congr

@[trust_claim] theorem weaken_of_dropHead? {context : Core.Ctx} {bound : Type.Ty}
    {judgment : Core.Judgment} {phrase : Core.Phrase (bound :: context) judgment}
    {dropped : Core.Phrase context judgment} (defined : dropHead? phrase = some dropped) :
    dropped.rename (Renaming.weaken bound) = phrase :=
  rename_of_renameOption phrase _ (Renaming.weaken bound) (fun boundVar image found => by
      cases boundVar with
      | head => cases found
      | tail outer =>
          cases found
          rfl) defined

/-- A phrase without the binder beneath its head, where it does not read that
binder. -/
def dropSecond? {context : Core.Ctx} {first bound : Type.Ty} {judgment : Core.Judgment}
    (phrase : Core.Phrase (first :: bound :: context) judgment) :
    Option (Core.Phrase (first :: context) judgment) :=
  renameOption phrase (lift dropping)

/-- Dropping the binder beneath the head commutes with a change of the
surrounding context. -/
theorem dropSecond?_rename {context target : Core.Ctx} {first bound : Type.Ty}
    {judgment : Core.Judgment} (phrase : Core.Phrase (first :: bound :: context) judgment)
    (rename : Renaming context target) :
    dropSecond? (phrase.rename (Renaming.lift (Renaming.lift rename))) =
      (dropSecond? phrase).map (·.rename (Renaming.lift rename)) := by
  unfold dropSecond?
  rw [renameOption_rename phrase (Renaming.lift (Renaming.lift rename)) (lift dropping)
      (fun boundVar => ((lift dropping) boundVar).map (Renaming.lift rename))
      (fun boundVar => by
        cases boundVar with
        | head => rfl
        | tail boundVar => cases boundVar <;> rfl),
    rename_renameOption phrase (lift dropping) (Renaming.lift rename) _ (fun _ => rfl)]

@[trust_claim] theorem lift_weaken_of_dropSecond? {context : Core.Ctx} {first bound : Type.Ty}
    {judgment : Core.Judgment} {phrase : Core.Phrase (first :: bound :: context) judgment}
    {dropped : Core.Phrase (first :: context) judgment}
    (defined : dropSecond? phrase = some dropped) :
    dropped.rename (Renaming.lift (Renaming.weaken bound)) = phrase :=
  rename_of_renameOption phrase (lift dropping) (Renaming.lift (Renaming.weaken bound))
    (fun boundVar image found => by
      cases boundVar with
      | head => cases found; rfl
      | tail boundVar =>
          cases boundVar with
          | head => cases found
          | tail boundVar => cases found; rfl) defined

end RePPL.Ch.Syntax.Binding.PartialRenaming
