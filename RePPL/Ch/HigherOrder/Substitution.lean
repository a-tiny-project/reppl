import RePPL.Ch.HigherOrder.Renaming
import RePPL.Ch.TypeNotation
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.HigherOrder

open Problib

/-- A substitution with pure images evaluates to a QBS environment morphism. -/
noncomputable def substituteEnvironment {source target : Ctx}
    (substitution : RePPL.Ch.Substitution source target)
    (images : ∀ {ty : Ty} (boundVar : Var source ty), Supported (substitution boundVar)) :
    QuasiBorel.Hom (environment target) (environment source) :=
  assemble (fun boundVar => meaning (substitution boundVar) (images boundVar))

/-- Binder lifting leaves the new semantic head intact and transforms the tail.
Only pure images carry an obligation, since a variable is pure only at a total type. -/
@[trust_claim] theorem lifted_agreement {source target : Ctx} {bound : Ty}
    (substitution : RePPL.Ch.Substitution source target)
    (input : (environment target).Carrier) (original : (environment source).Carrier)
    (agreement : ∀ {ty : Ty} (boundVar : Var source ty) (supported : Supported (substitution
        boundVar)),
      meaning (substitution boundVar) supported input = lookup boundVar original)
    (argument : (space bound).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (bound :: source) ty)
      (supported : Supported (substitution.lift boundVar)),
      meaning (substitution.lift boundVar) supported (argument, input) =
        lookup boundVar (argument, original) := by
  intro ty boundVar supported
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      have pure : Supported (substitution boundVar) :=
        (Phrase.admitted_rename _ (Renaming.weaken bound)).symm.trans supported
      exact (meaning_rename_at (substitution boundVar) pure (Renaming.weaken bound)
        (argument, input) input (fun _ => rfl)).trans (agreement boundVar pure)

/-- Hygienic substitution commutes with the source interpretation at related inputs. -/
@[trust_claim] theorem meaning_subst_at {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) (supported : Supported phrase) [notCode : NotCode judgment]
    {target : Ctx}
    (substitution : RePPL.Ch.Substitution source target) (images : SubstitutionSupported
        substitution)
    (input : (environment target).Carrier) (original : (environment source).Carrier)
    (agreement : ∀ {ty : Ty} (boundVar : Var source ty) (supported : Supported (substitution
        boundVar)),
      meaning (substitution boundVar) supported input = lookup boundVar original) :
    meaning (phrase.subst substitution) (supported.subst substitution images) input =
      meaning phrase supported original := by
  induction phrase generalizing target notCode with
  | var boundVar => exact agreement boundVar _
  | unit | bool | atom | nat | real | nnrat | positive | interval | literal | argsNil
    | listNil => rfl
  | nullary op => rfl
  | ret | realFn | prim | lift | bind | score | normalize | sumCases | superpose | mem | vmap
    | force | recur => exact (notCode.notCode _ _ rfl).elim
  | thunk => nomatch supported
  | atomEq left right leftIH rightIH =>
      exact congr (congrArg atomEqual
        (leftIH (Pure.left supported) substitution images input original agreement))
        (rightIH (Pure.right supported) substitution images input original agreement)
  | indexEq left right leftIH rightIH =>
      exact congr (congrArg (Shape.indexEqual _)
        (leftIH (Pure.left supported) substitution images input original agreement))
        (rightIH (Pure.right supported) substitution images input original agreement)
  | indexArith op left right leftIH rightIH =>
      exact congr (congrArg (IndexArith.eval op)
        (leftIH (Pure.left supported) substitution images input original agreement))
        (rightIH (Pure.right supported) substitution images input original agreement)
  | pair left right leftIH rightIH =>
      exact Prod.ext (leftIH (Pure.left supported) substitution images input original agreement)
        (rightIH (Pure.right supported) substitution images input original agreement)
  | listCons head tail headIH tailIH =>
      exact congr (congrArg List.cons
        (headIH (Pure.left supported) substitution images input original agreement))
        (tailIH (Pure.right supported) substitution images input original agreement)
  | listView child induction =>
      simp only [Phrase.subst, meaning_listView]
      rw [induction supported substitution images input original agreement]
  | listFold step initial values stepIH initialIH valuesIH =>
      simp only [Phrase.subst, meaning_listFold]
      rw [stepIH (Pure.left supported) substitution images input original agreement,
        initialIH (Pure.left (Pure.right supported)) substitution images input original agreement,
        valuesIH (Pure.right (Pure.right supported)) substitution images input original agreement]
  | argsCons first rest firstIH restIH =>
      exact Prod.ext (firstIH (Pure.left supported) substitution images input original agreement)
        (restIH (Pure.right supported) substitution images input original agreement)
  | projectFirst child induction =>
      exact congrArg Prod.fst (induction (Pure.right (Pure.right supported))
        substitution images input original agreement)
  | projectSecond child induction =>
      exact congrArg Prod.snd (induction (Pure.right (Pure.right supported))
        substitution images input original agreement)
  | inl child induction =>
      exact congrArg Sum.inl (induction (Pure.right (Pure.right supported))
        substitution images input original agreement)
  | inr child induction =>
      exact congrArg Sum.inr (induction (Pure.right (Pure.right supported))
        substitution images input original agreement)
  | valueSumCases scrutinee left right scrutineeIH leftIH rightIH =>
      have scrutineeEqual :=
        scrutineeIH (Pure.left supported) substitution images input original agreement
      change sumCases
          (meaning (scrutinee.subst substitution)
            (Supported.subst (Pure.left supported) substitution images))
          (meaning (left.subst substitution.lift)
            (Supported.subst (Pure.left (Pure.right supported)) substitution.lift images.lift))
          (meaning (right.subst substitution.lift)
            (Supported.subst (Pure.right (Pure.right supported)) substitution.lift images.lift))
          input =
        sumCases (meaning scrutinee (Pure.left supported))
          (meaning left (Pure.left (Pure.right supported)))
          (meaning right (Pure.right (Pure.right supported))) original
      simp only [sumCases_apply]
      rw [scrutineeEqual]
      cases meaning scrutinee (Pure.left supported) original with
      | inl argument =>
          exact leftIH (Pure.left (Pure.right supported)) substitution.lift images.lift _ _
            (lifted_agreement substitution input original agreement argument)
      | inr argument =>
          exact rightIH (Pure.right (Pure.right supported)) substitution.lift images.lift _ _
            (lifted_agreement substitution input original agreement argument)
  | lam body induction =>
      apply QuasiBorel.Hom.ext
      intro argument
      exact induction (Pure.right (Pure.right supported)) substitution.lift images.lift _ _
        (lifted_agreement substitution input original agreement argument)
  | app function argument functionIH argumentIH =>
      exact congr (congrArg QuasiBorel.Hom.toFun
        (functionIH (Pure.left supported) substitution images input original agreement))
        (argumentIH (Pure.right supported) substitution images input original agreement)
  | ite condition left right conditionIH leftIH rightIH =>
      have conditionEqual :=
        conditionIH (Pure.left supported) substitution images input original agreement
      change (match meaning (condition.subst substitution)
          (Supported.subst (Pure.left supported) substitution images) input with
        | true => meaning (left.subst substitution)
            (Supported.subst (Pure.left (Pure.right supported)) substitution images) input
        | false => meaning (right.subst substitution)
            (Supported.subst (Pure.right (Pure.right supported)) substitution images) input) =
        (match meaning condition (Pure.left supported) original with
        | true => meaning left (Pure.left (Pure.right supported)) original
        | false => meaning right (Pure.right (Pure.right supported)) original)
      rw [conditionEqual]
      cases meaning condition (Pure.left supported) original
      · exact rightIH (Pure.right (Pure.right supported)) substitution images input original
          agreement
      · exact leftIH (Pure.left (Pure.right supported)) substitution images input original
          agreement
  | binary op left right leftIH rightIH =>
      exact congr (congrArg (fun left right => (binaryValue op).toFun (left, right))
        (leftIH (Pure.left supported) substitution images input original agreement))
        (rightIH (Pure.right supported) substitution images input original agreement)
  | unary op child childIH =>
      exact congrArg (unaryValue op).toFun
        (childIH supported substitution images input original agreement)
  | reduce op numeric child childIH =>
      exact congrArg (reduce _ op numeric).toFun
        (childIH supported substitution images input original agreement)
  | @tabulate context shape element body induction =>
      apply QuasiBorel.Hom.ext
      intro argument
      exact induction supported substitution.lift images.lift _ _
        (lifted_agreement (bound := .index shape) substitution input original agreement argument)
  | tensorIndex tensor index tensorIH indexIH =>
      exact congr (congrArg QuasiBorel.Hom.toFun
        (tensorIH (Pure.left supported) substitution images input original agreement))
        (indexIH (Pure.right supported) substitution images input original agreement)

/-- Simultaneous source substitution with pure images denotes QBS morphism composition. -/
@[trust_claim] theorem meaning_subst {source target : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) (supported : Supported phrase) [NotCode judgment]
    (substitution : RePPL.Ch.Substitution source target)
    (images : ∀ {ty : Ty} (boundVar : Var source ty), Supported (substitution boundVar)) :
    meaning (phrase.subst substitution)
        (supported.subst substitution (SubstitutionSupported.of_pure images)) =
      QuasiBorel.Hom.comp (meaning phrase supported) (substituteEnvironment substitution images) :=
          by
  apply QuasiBorel.Hom.ext
  intro input
  exact meaning_subst_at phrase supported substitution (SubstitutionSupported.of_pure images)
    input (substituteEnvironment substitution images input) (fun boundVar _ =>
      (lookup_assemble (fun boundVar => meaning (substitution boundVar) (images boundVar))
        boundVar input).symm)

/-- Beta reduction is equality of QBS morphisms for the actual instantiated body. -/
@[trust_claim] theorem meaning_beta {context : Ctx} {argument result : Ty}
    (body : (context, argument) ⊢ result) (value : context ⊢ argument)
    (supported : Supported (Val.app (Val.lam body) value)) :
    meaning (Val.app (Val.lam body) value) supported =
      meaning (body.instantiate value)
        (Supported.subst (Pure.right (Pure.right (Pure.left supported))) _
          (SubstitutionSupported.single (Pure.right supported))) := by
  apply QuasiBorel.Hom.ext
  intro input
  symm
  change meaning (body.subst (RePPL.Ch.Substitution.single value)) _ input =
    meaning body (Pure.right (Pure.right (Pure.left supported)))
      (meaning value (Pure.right supported) input, input)
  apply meaning_subst_at body _ (RePPL.Ch.Substitution.single value)
    (SubstitutionSupported.single (Pure.right supported))
  intro ty boundVar _
  cases boundVar <;> rfl

/-- Substitution may put any interpretable value for a variable. -/
@[trust_claim] def Kit.substitution : Kit where
  Admits value := Interpretable value
  var _ := trivial
  weaken admits := admits.rename (Renaming.weaken _)
  interpretable admits := admits
  interpret_weaken admits argument input :=
    interpret_rename_at _ admits (Renaming.weaken _) _ (argument, input) input (fun _ => rfl)

namespace SubstitutionInterpretable

@[trust_claim] theorem lift {source target : Ctx} {bound : Ty}
    {substitution : RePPL.Ch.Substitution source target}
    (images : SubstitutionInterpretable substitution) :
    SubstitutionInterpretable (RePPL.Ch.Substitution.lift (bound := bound) substitution) :=
  Kit.Images.lift (kit := Kit.substitution) images

@[trust_claim] theorem single {context : Ctx} {bound : Ty} {value : Val context bound}
    (interpretable : Interpretable value) :
    SubstitutionInterpretable (RePPL.Ch.Substitution.single value) := by
  intro ty boundVar
  cases boundVar with
  | head => exact interpretable
  | tail boundVar => trivial

/-- A substitution out of the empty context has no image to interpret. -/
@[trust_claim] theorem closed {target : Ctx} (substitution : RePPL.Ch.Substitution [] target) :
    SubstitutionInterpretable substitution := fun boundVar => nomatch boundVar

end SubstitutionInterpretable

/-- Binder lifting leaves the new semantic head intact and transforms the tail. -/
@[trust_claim] theorem lifted_interpret_agreement {source target : Ctx} {bound : Ty}
    (substitution : RePPL.Ch.Substitution source target)
    (images : SubstitutionInterpretable substitution)
    (input : (environment target).Carrier) (original : (environment source).Carrier)
    (agreement : ∀ {ty : Ty} (boundVar : Var source ty),
      interpret (substitution boundVar) (images boundVar) input = lookup boundVar original)
    (argument : (space bound).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (bound :: source) ty),
      interpret (substitution.lift boundVar) (images.lift boundVar) (argument, input) =
        lookup boundVar (argument, original) :=
  Kit.Images.lifted_agreement (kit := Kit.substitution) images input original agreement argument

/-- Hygienic substitution commutes with the interpretation at related inputs,
code included. Both conditions are premises. -/
@[trust_claim] theorem interpret_subst_at {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) (interpretable : Interpretable phrase) {target : Ctx}
    (substitution : RePPL.Ch.Substitution source target)
    (images : SubstitutionInterpretable substitution)
    (substituted : Interpretable (phrase.subst substitution))
    (input : (environment target).Carrier) (original : (environment source).Carrier)
    (agreement : ∀ {ty : Ty} (boundVar : Var source ty),
      interpret (substitution boundVar) (images boundVar) input = lookup boundVar original) :
    interpret (phrase.subst substitution) substituted input =
      interpret phrase interpretable original :=
  interpret_traverse_at (kit := Kit.substitution) phrase interpretable substitution images
    substituted input original agreement

/-- A recursion's least law commutes with substitution: the bodies' readings
agree at related environments, and the held laws agree everywhere. -/
@[trust_claim] theorem Recur.least_subst {source target : Ctx} {grade : Grade} {ty : Ty}
    (body : Phrase (.thunk grade ty :: source) (.code grade ty))
    (reads : Recur.Reads Kit.substitution body)
    (substitution : RePPL.Ch.Substitution source target)
    (images : SubstitutionInterpretable substitution) (reading : (Recur.bodyReading body).Dom)
    (substitutedReading : (Recur.bodyReading (body.subst substitution.lift)).Dom)
    (holds : Recur.Holds grade ty source) (substitutedHolds : Recur.Holds grade ty target)
    (input : (environment target).Carrier) (original : (environment source).Carrier)
    (agreement : ∀ {value : Ty} (boundVar : Var source value),
      interpret (substitution boundVar) (images boundVar) input = lookup boundVar original) :
    Recur.least ((Recur.bodyReading (body.subst substitution.lift)).get substitutedReading)
        substitutedHolds input =
      Recur.least ((Recur.bodyReading body).get reading) holds original :=
  Recur.least_traverse (kit := Kit.substitution) body reads substitution images reading
    substitutedReading holds substitutedHolds input original agreement

/-- A phrase's condition transfers to its substitution by interpretable images. -/
@[trust_claim] theorem Interpretable.subst {source : Ctx} {judgment : Judgment}
    {phrase : Phrase source judgment} (interpretable : Interpretable phrase) {target : Ctx}
    (substitution : RePPL.Ch.Substitution source target)
    (images : SubstitutionInterpretable substitution) :
    Interpretable (phrase.subst substitution) :=
  interpretable.traverse (kit := Kit.substitution) substitution images

/-- Composite images are interpretable where both factors' images are. -/
@[trust_claim] theorem SubstitutionInterpretable.comp {source middle target : Ctx}
    {first : RePPL.Ch.Substitution source middle} {second : RePPL.Ch.Substitution middle target}
    (firstImages : SubstitutionInterpretable first)
    (secondImages : SubstitutionInterpretable second) :
    SubstitutionInterpretable (first.comp second) :=
  fun boundVar => (firstImages boundVar).subst second secondImages

/-- Simultaneous substitution with interpretable images denotes QBS morphism
composition. -/
@[trust_claim] theorem interpret_subst {source target : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) (interpretable : Interpretable phrase)
    (substitution : RePPL.Ch.Substitution source target)
    (images : SubstitutionInterpretable substitution) :
    interpret (phrase.subst substitution) (interpretable.subst substitution images) =
      QuasiBorel.Hom.comp (interpret phrase interpretable)
        (denotedEnvironment substitution images) := by
  apply QuasiBorel.Hom.ext
  intro input
  exact interpret_subst_at phrase interpretable substitution images _ input
    (denotedEnvironment substitution images input) (fun boundVar =>
      (lookup_assemble (fun boundVar => interpret (substitution boundVar) (images boundVar))
        boundVar input).symm)

/-- Readiness of a code phrase transfers to its substitution by interpretable
images: the substituted law at a point is the phrase's law at the denoted
environment, whichever evidence interprets the substitution. -/
@[trust_claim] theorem normalize_ready_subst {source target : Ctx} {result : Ty}
    {phrase : Phrase source (.code .sfin result)} {interpretable : Interpretable phrase}
    (ready : ∀ point, Measure.Measure.IsNormalizable (interpret phrase interpretable point).val)
    (substitution : RePPL.Ch.Substitution source target)
    (images : SubstitutionInterpretable substitution)
    (substituted : Interpretable (phrase.subst substitution))
    (point : (environment target).Carrier) :
    Measure.Measure.IsNormalizable
      (interpret (phrase.subst substitution) substituted point).val := by
  rw [show substituted = interpretable.subst substitution images from rfl,
    interpret_subst phrase interpretable substitution images, QuasiBorel.Hom.comp_apply]
  exact ready _

/-- A beta redex's condition transfers to its instantiated body. -/
@[trust_claim] theorem Interpretable.instantiate {context : Ctx} {argument result : Ty}
    {body : (context, argument) ⊢ result} {value : context ⊢ argument}
    (interpretable : Interpretable (Val.app (Val.lam body) value)) :
    Interpretable (body.instantiate value) :=
  Interpretable.subst (phrase := body) (And.left interpretable) _
    (SubstitutionInterpretable.single (And.right interpretable))

/-- Beta reduction is equality of QBS morphisms, for any interpretable argument,
a thunk included. -/
@[trust_claim] theorem interpret_beta {context : Ctx} {argument result : Ty}
    (body : (context, argument) ⊢ result) (value : context ⊢ argument)
    (interpretable : Interpretable (Val.app (Val.lam body) value)) :
    interpret (Val.app (Val.lam body) value) interpretable =
      interpret (body.instantiate value) (Interpretable.instantiate interpretable) := by
  apply QuasiBorel.Hom.ext
  intro input
  symm
  change interpret (body.subst (RePPL.Ch.Substitution.single value)) _ input =
    interpret body (And.left interpretable) (interpret value (And.right interpretable) input, input)
  apply interpret_subst_at body _ (RePPL.Ch.Substitution.single value)
    (SubstitutionInterpretable.single (And.right interpretable))
  intro ty boundVar
  cases boundVar <;> rfl

end RePPL.Ch.HigherOrder
