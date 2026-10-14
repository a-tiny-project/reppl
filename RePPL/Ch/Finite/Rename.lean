import RePPL.Ch.Substitution
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! # Partial renaming of phrases

The finite evaluators read a phrase under a binder only when the phrase does
not mention that binder. `renameOption` renames through a partial context map
and fails at a variable outside its domain, so `dropHead?` removes the newest
binder exactly when nothing reads it. The laws below say that partial renaming
commutes with renaming and with substitution, and that a phrase with its binder
dropped is the phrase it came from, weakened back. `drawScale?` reads the one
syntactic shape a draw-scaled real takes. None of this reads a number, so every
evaluator shares it.
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite

/-! ### Dropping the newest binder -/

/-- A context map that may leave variables without an image. -/
abbrev PartialRenaming (source target : Ctx) :=
  {ty : Ty} → Var source ty → Option (Var target ty)

def PartialRenaming.lift {source target : Ctx} {bound : Ty}
    (rename : PartialRenaming source target) :
    PartialRenaming (bound :: source) (bound :: target)
  | _, .head => some .head
  | _, .tail boundVar => Var.tail <$> rename boundVar

/-- Rename through a partial map. A variable outside its domain leaves the
result undefined. -/
def renameOption : {source : Ctx} → {judgment : Judgment} → Phrase source judgment →
    {target : Ctx} → PartialRenaming source target → Option (Phrase target judgment)
  | _, _, .var boundVar, _, rename => Phrase.var <$> rename boundVar
  | _, _, .unit, _, _ => some .unit
  | _, _, .bool value, _, _ => some (.bool value)
  | _, _, .atom value, _, _ => some (.atom value)
  | _, _, .atomEq left right, _, rename =>
      Phrase.atomEq <$> renameOption left rename <*> renameOption right rename
  | _, _, .indexEq left right, _, rename =>
      Phrase.indexEq <$> renameOption left rename <*> renameOption right rename
  | _, _, .indexArith op left right, _, rename =>
      (Phrase.indexArith op) <$> renameOption left rename <*> renameOption right rename
  | _, _, .nat value, _, _ => some (.nat value)
  | _, _, .real value, _, _ => some (.real value)
  | _, _, .nnrat value, _, _ => some (.nnrat value)
  | _, _, .positive value, _, _ => some (.positive value)
  | _, _, .interval value, _, _ => some (.interval value)
  | _, _, .literal form value, _, _ => some (.literal form value)
  | _, _, .nullary op, _, _ => some (.nullary op)
  | _, _, .pair left right, _, rename =>
      Phrase.pair <$> renameOption left rename <*> renameOption right rename
  | _, _, .projectFirst child, _, rename => Phrase.projectFirst <$> renameOption child rename
  | _, _, .projectSecond child, _, rename => Phrase.projectSecond <$> renameOption child rename
  | _, _, .inl child, _, rename => Phrase.inl <$> renameOption child rename
  | _, _, .inr child, _, rename => Phrase.inr <$> renameOption child rename
  | _, _, .valueSumCases scrutinee left right, _, rename =>
      Phrase.valueSumCases <$> renameOption scrutinee rename <*>
        renameOption left rename.lift <*> renameOption right rename.lift
  | _, _, .lam body, _, rename => Phrase.lam <$> renameOption body rename.lift
  | _, _, .app function argument, _, rename =>
      Phrase.app <$> renameOption function rename <*> renameOption argument rename
  | _, _, .ite condition left right, _, rename =>
      Phrase.ite <$> renameOption condition rename <*> renameOption left rename <*>
        renameOption right rename
  | _, _, .binary op left right, _, rename =>
      Phrase.binary op <$> renameOption left rename <*> renameOption right rename
  | _, _, .unary op child, _, rename => Phrase.unary op <$> renameOption child rename
  | _, _, .reduce op numeric child, _, rename =>
      Phrase.reduce op numeric <$> renameOption child rename
  | _, _, .tabulate body, _, rename => Phrase.tabulate <$> renameOption body rename.lift
  | _, _, .tensorIndex tensor index, _, rename =>
      Phrase.tensorIndex <$> renameOption tensor rename <*> renameOption index rename
  | _, _, .listNil, _, _ => some .listNil
  | _, _, .listCons head tail, _, rename =>
      Phrase.listCons <$> renameOption head rename <*> renameOption tail rename
  | _, _, .listView child, _, rename => Phrase.listView <$> renameOption child rename
  | _, _, .listFold step initial values, _, rename =>
      Phrase.listFold <$> renameOption step rename <*> renameOption initial rename <*>
        renameOption values rename
  | _, _, .argsNil, _, _ => some .argsNil
  | _, _, .argsCons first rest, _, rename =>
      Phrase.argsCons <$> renameOption first rename <*> renameOption rest rename
  | _, _, .ret value, _, rename => Phrase.ret <$> renameOption value rename
  | _, _, .realFn function argument, _, rename =>
      Phrase.realFn function <$> renameOption argument rename
  | _, _, .prim primitive arguments, _, rename =>
      Phrase.prim primitive <$> renameOption arguments rename
  | _, _, .lift body, _, rename => Phrase.lift <$> renameOption body rename
  | _, _, .bind source body, _, rename =>
      Phrase.bind <$> renameOption source rename <*> renameOption body rename.lift
  | _, _, .score weight, _, rename => Phrase.score <$> renameOption weight rename
  | _, _, .normalize body, _, rename => Phrase.normalize <$> renameOption body rename
  | _, _, .sumCases scrutinee left right, _, rename =>
      Phrase.sumCases <$> renameOption scrutinee rename <*>
        renameOption left rename.lift <*> renameOption right rename.lift
  | _, _, .superpose countable body, _, rename =>
      Phrase.superpose countable <$> renameOption body rename.lift
  | _, _, .mem key body, _, rename => Phrase.mem key <$> renameOption body rename.lift
  | _, _, .vmap values body, _, rename =>
      Phrase.vmap <$> renameOption values rename <*> renameOption body rename.lift
  | _, _, .thunk body, _, rename => Phrase.thunk <$> renameOption body rename
  | _, _, .force value, _, rename => Phrase.force <$> renameOption value rename
  | _, _, .recur body, _, rename => Phrase.recur <$> renameOption body rename.lift
termination_by structural _ _ phrase => phrase

arm_equations renameOption

/-! ### Partial renaming commutes with renaming and substitution -/

/-- A partial renaming that agrees with a composite agrees with it past a binder. -/
theorem lift_agree {source middle target : Ctx} {bound : Ty}
    {rename : Renaming source middle} {reading : PartialRenaming middle target}
    {composite : PartialRenaming source target}
    (agree : ∀ {ty : Ty} (boundVar : Var source ty),
      reading (rename boundVar) = composite boundVar) :
    ∀ {ty : Ty} (boundVar : Var (bound :: source) ty),
      reading.lift (rename.lift boundVar) = composite.lift boundVar
  | _, .head => rfl
  | _, .tail boundVar => by
      show Var.tail <$> reading (rename boundVar) = Var.tail <$> composite boundVar
      rw [agree]

/-- A partial renaming after a renaming is one partial renaming. -/
theorem renameOption_rename {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment) :
    ∀ {middle target : Ctx} (rename : Renaming source middle)
      (reading : PartialRenaming middle target) (composite : PartialRenaming source target),
      (∀ {ty : Ty} (boundVar : Var source ty), reading (rename boundVar) = composite boundVar) →
      renameOption (phrase.rename rename) reading = renameOption phrase composite := by
  induction phrase with
  | var boundVar =>
      intro _ _ rename reading composite agree
      simp only [Phrase.rename, renameOption, agree]
  | valueSumCases _ _ _ scrutineeIH leftIH rightIH | sumCases _ _ _ scrutineeIH leftIH rightIH =>
      intro _ _ rename reading composite agree
      simp only [Phrase.rename, renameOption, scrutineeIH rename reading composite agree,
        leftIH _ _ _ (lift_agree agree), rightIH _ _ _ (lift_agree agree)]
  | lam _ bodyIH | tabulate _ bodyIH | superpose _ _ bodyIH | mem _ _ bodyIH | recur _ bodyIH =>
      intro _ _ rename reading composite agree
      simp only [Phrase.rename, renameOption, bodyIH _ _ _ (lift_agree agree)]
  | bind _ _ firstIH bodyIH | vmap _ _ firstIH bodyIH =>
      intro _ _ rename reading composite agree
      simp only [Phrase.rename, renameOption, firstIH rename reading composite agree,
        bodyIH _ _ _ (lift_agree agree)]
  | _ =>
      intro _ _ rename reading composite agree
      simp_all only [Phrase.rename, renameOption]

/-- A renaming after a partial one agrees with a composite past a binder. -/
theorem lift_mapped {source middle target : Ctx} {bound : Ty}
    {reading : PartialRenaming source middle} {rename : Renaming middle target}
    {composite : PartialRenaming source target}
    (agree : ∀ {ty : Ty} (boundVar : Var source ty),
      (reading boundVar).map rename = composite boundVar) :
    ∀ {ty : Ty} (boundVar : Var (bound :: source) ty),
      (reading.lift boundVar).map rename.lift = composite.lift boundVar
  | _, .head => rfl
  | _, .tail boundVar => by
      show (Var.tail <$> reading boundVar).map rename.lift = Var.tail <$> composite boundVar
      rw [← agree]
      cases reading boundVar <;> rfl

/-- A renaming after a partial renaming is one partial renaming. -/
theorem rename_renameOption {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment) :
    ∀ {middle target : Ctx} (reading : PartialRenaming source middle)
      (rename : Renaming middle target) (composite : PartialRenaming source target),
      (∀ {ty : Ty} (boundVar : Var source ty),
        (reading boundVar).map rename = composite boundVar) →
      (renameOption phrase reading).map (fun renamed => renamed.rename rename) =
        renameOption phrase composite := by
  induction phrase with
  | var boundVar =>
      intro _ _ reading rename composite agree
      simp only [renameOption, ← agree]
      cases reading boundVar <;> rfl
  | unit | bool _ | atom _ | nat _ | real _ | nnrat _ | positive _ | interval _ | literal _ _
    | nullary _ | listNil | argsNil =>
      intro _ _ _ _ _ _
      rfl
  | projectFirst child childIH | projectSecond child childIH | inl child childIH
  | inr child childIH | unary _ child childIH
  | listView child childIH | ret child childIH | lift child childIH
  | score child childIH | normalize child childIH | thunk child childIH | force child childIH
  | prim _ child childIH | realFn _ child childIH | reduce _ _ child childIH =>
      intro _ _ reading rename composite agree
      simp only [renameOption]
      rw [← childIH reading rename composite agree]
      cases renameOption child reading <;> rfl
  | lam child childIH | tabulate child childIH | superpose _ child childIH | mem _ child childIH
  | recur child childIH =>
      intro _ _ reading rename composite agree
      simp only [renameOption]
      rw [← childIH reading.lift rename.lift composite.lift (lift_mapped agree)]
      cases renameOption child reading.lift <;> rfl
  | atomEq left right leftIH rightIH | pair left right leftIH rightIH
  | indexEq left right leftIH rightIH
  | indexArith _ left right leftIH rightIH
  | app left right leftIH rightIH | binary _ left right leftIH rightIH
  | tensorIndex left right leftIH rightIH
  | listCons left right leftIH rightIH | argsCons left right leftIH rightIH =>
      intro _ _ reading rename composite agree
      simp only [renameOption]
      rw [← leftIH reading rename composite agree, ← rightIH reading rename composite agree]
      cases renameOption left reading <;> cases renameOption right reading <;> rfl
  | bind left right leftIH rightIH | vmap left right leftIH rightIH =>
      intro _ _ reading rename composite agree
      simp only [renameOption]
      rw [← leftIH reading rename composite agree,
        ← rightIH reading.lift rename.lift composite.lift (lift_mapped agree)]
      cases renameOption left reading <;> cases renameOption right reading.lift <;> rfl
  | ite first second third firstIH secondIH thirdIH
  | listFold first second third firstIH secondIH thirdIH =>
      intro _ _ reading rename composite agree
      simp only [renameOption]
      rw [← firstIH reading rename composite agree, ← secondIH reading rename composite agree,
        ← thirdIH reading rename composite agree]
      cases renameOption first reading <;> cases renameOption second reading <;>
        cases renameOption third reading <;> rfl
  | valueSumCases first second third firstIH secondIH thirdIH
  | sumCases first second third firstIH secondIH thirdIH =>
      intro _ _ reading rename composite agree
      simp only [renameOption]
      rw [← firstIH reading rename composite agree,
        ← secondIH reading.lift rename.lift composite.lift (lift_mapped agree),
        ← thirdIH reading.lift rename.lift composite.lift (lift_mapped agree)]
      cases renameOption first reading <;> cases renameOption second reading.lift <;>
        cases renameOption third reading.lift <;> rfl

/-- Renaming through the partial identity gives the phrase back. -/
theorem renameOption_identity {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    renameOption phrase (fun {_} boundVar => some boundVar) = some phrase := by
  have lift_identity {context : Ctx} {bound : Ty} :
      (PartialRenaming.lift (source := context) (target := context)
        (bound := bound)
        (fun {value} (boundVar : Var context value) => some boundVar) :
        PartialRenaming (bound :: context) (bound :: context)) =
        ((fun {value} (boundVar : Var (bound :: context) value) => some boundVar) :
          PartialRenaming (bound :: context) (bound :: context)) := by
    funext value boundVar
    cases boundVar <;> rfl
  induction phrase <;> simp_all [renameOption] <;> rfl

/-- Remove the newest binder when the phrase does not mention it. -/
def dropHead? {context : Ctx} {bound : Ty} {judgment : Judgment}
    (phrase : Phrase (bound :: context) judgment) : Option (Phrase context judgment) :=
  renameOption phrase fun {_} boundVar =>
    match boundVar with
    | .head => none
    | .tail outer => some outer

private theorem lift_inverse {source target : Ctx} {bound : Ty}
    {reading : Finite.PartialRenaming source target} {back : Renaming target source}
    (inverse : ∀ {ty : Ty} (boundVar : Var source ty) (image : Var target ty),
      reading boundVar = some image → back image = boundVar) :
    ∀ {ty : Ty} (boundVar : Var (bound :: source) ty) (image : Var (bound :: target) ty),
      reading.lift boundVar = some image → back.lift image = boundVar
  | _, .head, _, defined => by
      cases defined
      rfl
  | _, .tail boundVar, image, defined => by
      change Var.tail <$> reading boundVar = some image at defined
      revert defined
      cases found : reading boundVar with
      | none => intro defined; cases defined
      | some outer =>
          intro defined
          cases defined
          exact congrArg Var.tail (inverse boundVar outer found)

/-- A partial renaming that a total one undoes gives the phrase back under that
total renaming. -/
@[trust_claim] theorem rename_of_renameOption {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) :
    ∀ {target : Ctx} (reading : Finite.PartialRenaming source target)
      (back : Renaming target source),
      (∀ {ty : Ty} (boundVar : Var source ty) (image : Var target ty),
        reading boundVar = some image → back image = boundVar) →
      ∀ {renamed : Phrase target judgment},
        Finite.renameOption phrase reading = some renamed → renamed.rename back = phrase := by
  induction phrase with
  | var boundVar =>
      intro _ reading back inverse renamed defined
      change Phrase.var <$> reading boundVar = some renamed at defined
      revert defined
      cases found : reading boundVar with
      | none => intro defined; cases defined
      | some image =>
          intro defined
          cases defined
          exact congrArg Phrase.var (inverse boundVar image found)
  | unit | bool _ | atom _ | nat _ | real _ | nnrat _ | positive _ | interval _ | literal _ _
    | nullary _ | listNil | argsNil =>
      intro _ _ _ _ _ defined
      cases defined
      rfl
  | projectFirst child childIH | projectSecond child childIH | inl child childIH
  | inr child childIH | listView child childIH | ret child childIH | lift child childIH
  | score child childIH | normalize child childIH | thunk child childIH | force child childIH
  | prim _ child childIH | realFn _ child childIH | reduce _ _ child childIH
  | unary _ child childIH =>
      intro _ reading back inverse renamed defined
      simp only [Finite.renameOption] at defined
      revert defined
      cases found : Finite.renameOption child reading with
      | none => intro defined; cases defined
      | some image =>
          intro defined
          cases defined
          simp only [Phrase.rename, childIH reading back inverse found]
  | lam child childIH | tabulate child childIH | superpose _ child childIH | mem _ child childIH
  | recur child childIH =>
      intro _ reading back inverse renamed defined
      simp only [Finite.renameOption] at defined
      revert defined
      cases found : Finite.renameOption child reading.lift with
      | none => intro defined; cases defined
      | some image =>
          intro defined
          cases defined
          simp only [Phrase.rename, childIH reading.lift back.lift (lift_inverse inverse) found]
  | atomEq left right leftIH rightIH | pair left right leftIH rightIH
  | indexEq left right leftIH rightIH
  | indexArith _ left right leftIH rightIH
  | binary _ left right leftIH rightIH
  | app left right leftIH rightIH | tensorIndex left right leftIH rightIH
  | listCons left right leftIH rightIH | argsCons left right leftIH rightIH =>
      intro _ reading back inverse renamed defined
      simp only [Finite.renameOption] at defined
      revert defined
      cases leftFound : Finite.renameOption left reading <;>
        cases rightFound : Finite.renameOption right reading <;> intro defined <;>
        cases defined
      simp only [Phrase.rename, leftIH reading back inverse leftFound,
        rightIH reading back inverse rightFound]
  | bind left right leftIH rightIH | vmap left right leftIH rightIH =>
      intro _ reading back inverse renamed defined
      simp only [Finite.renameOption] at defined
      revert defined
      cases leftFound : Finite.renameOption left reading <;>
        cases rightFound : Finite.renameOption right reading.lift <;> intro defined <;>
        cases defined
      simp only [Phrase.rename, leftIH reading back inverse leftFound,
        rightIH reading.lift back.lift (lift_inverse inverse) rightFound]
  | ite first second third firstIH secondIH thirdIH
  | listFold first second third firstIH secondIH thirdIH =>
      intro _ reading back inverse renamed defined
      simp only [Finite.renameOption] at defined
      revert defined
      cases firstFound : Finite.renameOption first reading <;>
        cases secondFound : Finite.renameOption second reading <;>
        cases thirdFound : Finite.renameOption third reading <;> intro defined <;>
        cases defined
      simp only [Phrase.rename, firstIH reading back inverse firstFound,
        secondIH reading back inverse secondFound, thirdIH reading back inverse thirdFound]
  | valueSumCases first second third firstIH secondIH thirdIH
  | sumCases first second third firstIH secondIH thirdIH =>
      intro _ reading back inverse renamed defined
      simp only [Finite.renameOption] at defined
      revert defined
      cases firstFound : Finite.renameOption first reading <;>
        cases secondFound : Finite.renameOption second reading.lift <;>
        cases thirdFound : Finite.renameOption third reading.lift <;> intro defined <;>
        cases defined
      simp only [Phrase.rename, firstIH reading back inverse firstFound,
        secondIH reading.lift back.lift (lift_inverse inverse) secondFound,
        thirdIH reading.lift back.lift (lift_inverse inverse) thirdFound]

/-- Substitution of a binder preserves agreement with a partial erasure. -/
theorem lift_substitution_agree {source erased target targetErased : Ctx} {bound : Ty}
    (reading : PartialRenaming source erased)
    (targetReading : PartialRenaming target targetErased)
    (substitution : Substitution source target)
    (erasedSubstitution : Substitution erased targetErased)
    (agree : ∀ {ty : Ty} (boundVar : Var source ty),
      renameOption (substitution boundVar) targetReading =
        (reading boundVar).map (fun image => erasedSubstitution image)) :
    ∀ {ty : Ty} (boundVar : Var (bound :: source) ty),
      renameOption (substitution.lift boundVar) targetReading.lift =
        (reading.lift boundVar).map (fun image => erasedSubstitution.lift image)
  | _, .head => rfl
  | _, .tail boundVar => by
      simp only [Substitution.lift, Phrase.weaken]
      have first := renameOption_rename (substitution boundVar)
        (Renaming.weaken bound) targetReading.lift
        (fun {ty} (var : Var target ty) => Var.tail <$> targetReading var)
        (by intro ty var; rfl)
      rw [first]
      have second := Finite.rename_renameOption (substitution boundVar)
        targetReading (Renaming.weaken bound)
        (fun {ty} (var : Var target ty) => Var.tail <$> targetReading var)
        (by intro ty var; cases targetReading var <;> rfl)
      rw [← second]
      rw [agree boundVar]
      cases found : reading boundVar <;> simp [PartialRenaming.lift, found]

/-- Erasing a phrase after substitution equals substituting its erased form. -/
theorem renameOption_subst {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) :
    ∀ {erased target targetErased : Ctx}
      (reading : PartialRenaming source erased)
      (targetReading : PartialRenaming target targetErased)
      (substitution : Substitution source target)
      (erasedSubstitution : Substitution erased targetErased),
      (∀ {ty : Ty} (boundVar : Var source ty),
        renameOption (substitution boundVar) targetReading =
          (reading boundVar).map (fun image => erasedSubstitution image)) →
      renameOption (phrase.subst substitution) targetReading =
        (renameOption phrase reading).map (fun dropped => dropped.subst erasedSubstitution) := by
  induction phrase with
  | var boundVar =>
      intro _ _ _ reading targetReading substitution erasedSubstitution agree
      simp only [Phrase.subst, renameOption]
      rw [agree boundVar]
      cases reading boundVar <;> rfl
  | unit | bool _ | atom _ | nat _ | real _ | nnrat _ | positive _ | interval _ | literal _ _
    | nullary _ | listNil | argsNil =>
      intro _ _ _ _ _ _ _ _
      rfl
  | projectFirst child childIH | projectSecond child childIH | inl child childIH
  | inr child childIH | listView child childIH
  | ret child childIH | lift child childIH | score child childIH
  | normalize child childIH | thunk child childIH | force child childIH
  | prim _ child childIH | realFn _ child childIH | reduce _ _ child childIH
  | unary _ child childIH =>
      intro _ _ _ reading targetReading substitution erasedSubstitution agree
      simp only [Phrase.subst, renameOption,
        childIH reading targetReading substitution erasedSubstitution agree]
      cases renameOption child reading <;> rfl
  | lam child childIH | tabulate child childIH | superpose _ child childIH
  | mem _ child childIH | recur child childIH =>
      intro _ _ _ reading targetReading substitution erasedSubstitution agree
      simp only [Phrase.subst, renameOption,
        childIH reading.lift targetReading.lift substitution.lift
          erasedSubstitution.lift
          (lift_substitution_agree reading targetReading substitution erasedSubstitution agree)]
      cases renameOption child reading.lift <;> rfl
  | atomEq left right leftIH rightIH | pair left right leftIH rightIH
  | indexEq left right leftIH rightIH
  | indexArith _ left right leftIH rightIH
  | binary _ left right leftIH rightIH
  | app left right leftIH rightIH | tensorIndex left right leftIH rightIH
  | listCons left right leftIH rightIH | argsCons left right leftIH rightIH =>
      intro _ _ _ reading targetReading substitution erasedSubstitution agree
      simp only [Phrase.subst, renameOption,
        leftIH reading targetReading substitution erasedSubstitution agree,
        rightIH reading targetReading substitution erasedSubstitution agree]
      cases renameOption left reading <;>
        cases renameOption right reading <;> rfl
  | bind left right leftIH rightIH | vmap left right leftIH rightIH =>
      intro _ _ _ reading targetReading substitution erasedSubstitution agree
      simp only [Phrase.subst, renameOption,
        leftIH reading targetReading substitution erasedSubstitution agree,
        rightIH reading.lift targetReading.lift substitution.lift
          erasedSubstitution.lift
          (lift_substitution_agree reading targetReading substitution erasedSubstitution agree)]
      cases renameOption left reading <;>
        cases renameOption right reading.lift <;> rfl
  | ite first second third firstIH secondIH thirdIH
  | listFold first second third firstIH secondIH thirdIH =>
      intro _ _ _ reading targetReading substitution erasedSubstitution agree
      simp only [Phrase.subst, renameOption,
        firstIH reading targetReading substitution erasedSubstitution agree,
        secondIH reading targetReading substitution erasedSubstitution agree,
        thirdIH reading targetReading substitution erasedSubstitution agree]
      cases renameOption first reading <;>
        cases renameOption second reading <;>
        cases renameOption third reading <;> rfl
  | valueSumCases first second third firstIH secondIH thirdIH
  | sumCases first second third firstIH secondIH thirdIH =>
      intro _ _ _ reading targetReading substitution erasedSubstitution agree
      simp only [Phrase.subst, renameOption,
        firstIH reading targetReading substitution erasedSubstitution agree,
        secondIH reading.lift targetReading.lift substitution.lift
          erasedSubstitution.lift
          (lift_substitution_agree reading targetReading substitution erasedSubstitution agree),
        thirdIH reading.lift targetReading.lift substitution.lift
          erasedSubstitution.lift
          (lift_substitution_agree reading targetReading substitution erasedSubstitution agree)]
      cases renameOption first reading <;>
        cases renameOption second reading.lift <;>
        cases renameOption third reading.lift <;> rfl

/-! ### Dropping by a partial renaming -/

/-- The partial map `dropHead?` renames through. -/
def dropping {context : Ctx} {bound : Ty} : PartialRenaming (bound :: context) context
  | _, .head => none
  | _, .tail outer => some outer

/-- `dropHead?` is a partial renaming by `dropping`. -/
theorem dropHead?_eq {context : Ctx} {bound : Ty} {judgment : Judgment}
    (phrase : Phrase (bound :: context) judgment) :
    dropHead? phrase = renameOption phrase dropping := by
  unfold dropHead?
  congr

/-- Dropping the newest binder commutes with a renaming lifted past it. -/
theorem dropHead?_rename {context target : Ctx} {bound : Ty} {judgment : Judgment}
    (phrase : Phrase (bound :: context) judgment) (rename : Renaming context target) :
    dropHead? (phrase.rename rename.lift) = (dropHead? phrase).map (·.rename rename) := by
  rw [dropHead?_eq, dropHead?_eq,
    renameOption_rename phrase rename.lift dropping (fun boundVar => (dropping boundVar).map rename)
      (fun boundVar => by cases boundVar <;> rfl),
    rename_renameOption phrase dropping rename _ (fun _ => rfl)]

/-! ### A dropped binder was never read -/

/-- A phrase with its newest binder dropped is the phrase it came from, once
weakened back. -/
@[trust_claim] theorem weaken_of_dropHead? {context : Ctx} {bound : Ty} {judgment : Judgment}
    {phrase : Phrase (bound :: context) judgment} {dropped : Phrase context judgment}
    (defined : Finite.dropHead? phrase = some dropped) :
    dropped.rename (Renaming.weaken bound) = phrase :=
  rename_of_renameOption phrase _ (Renaming.weaken bound)
    (fun boundVar image found => by
      cases boundVar with
      | head => cases found
      | tail outer =>
          cases found
          rfl)
    defined

/-! ### Draw-scaled reals -/

/-- The draw-free factor of a real that is the Uniform draw times it. -/
def drawScale? {context : Ctx} : (context ⊢ ℝ) → Option (context ⊢ ℝ)
  | .realMul (.intervalToReal (.var .head)) scale => some scale
  | _ => none

/- The three independent consumers of `drawScale?` case-split its matcher.
Materialize the catch-all equation here so they import one declaration. -/
run_cmd do
  let _ ← Lean.Elab.Command.liftTermElabM <|
    Lean.Meta.getSparseCasesOnEq ``RePPL.Ch.Finite.drawScale?._sparseCasesOn_1

/-- A real `drawScale?` reads is the draw times its factor. -/
theorem drawScale?_some {context : Ctx} {value scale : (context, 𝕀) ⊢ ℝ}
    (found : drawScale? value = some scale) :
    value = .realMul (.intervalToReal (.var .head)) scale := by
  cases value <;> try (cases found; done)
  rename_i left right op
  cases op <;> try (cases found; done)
  cases left <;> try (cases found; done)
  rename_i child op
  cases op <;> try (cases found; done)
  cases child <;> try (cases found; done)
  rename_i boundVar
  cases boundVar <;> try (cases found; done)
  cases found
  rfl

/-- The draw-scaled operand keeps its shape under a renaming lifted past the
draw, with its factor renamed. -/
theorem drawScale?_rename {context target : Ctx} (rename : Renaming context target)
    (value : (context, 𝕀) ⊢ ℝ) :
    drawScale? (value.rename rename.lift) = (drawScale? value).map (·.rename rename.lift) := by
  cases value <;> try rfl
  rename_i left right op
  cases op <;> try rfl
  cases left <;> try rfl
  rename_i child op
  cases op <;> try rfl
  cases child <;> try rfl
  case var boundVar =>
    cases boundVar <;> rfl

end RePPL.Ch.Finite
