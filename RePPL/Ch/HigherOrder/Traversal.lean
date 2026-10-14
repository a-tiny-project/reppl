import RePPL.Ch.HigherOrder.Values
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.HigherOrder

open Problib

/-!
# One traversal for renaming and substitution

Renaming and substitution walk a phrase the same way, so their semantic laws
are proved once, here, for a substitution whose images a `Kit` admits. A
renaming is the substitution by variables (`Phrase.subst_ofRenaming`), and its
kit admits only variables. Substitution's kit admits every interpretable value.
The traversal needs a single semantic fact at a binder, that an admitted value
weakened past the binder denotes what it did, and the renaming kit proves that
fact before the substitution kit needs it.
-/

/-- Build a QBS environment morphism from its typed coordinate morphisms. -/
noncomputable def assemble {target : Ctx} : {source : Ctx} →
    ({ty : Ty} → Var source ty → QuasiBorel.Hom (environment target) (space ty)) →
    QuasiBorel.Hom (environment target) (environment source)
  | [], _ => QuasiBorel.Space.terminate _
  | _ :: _, values => QuasiBorel.Space.pair (values .head)
      (assemble (fun boundVar => values (.tail boundVar)))

@[simp, trust_claim] theorem lookup_assemble {source target : Ctx}
    (values : {ty : Ty} → Var source ty → QuasiBorel.Hom (environment target) (space ty))
    {ty : Ty} (boundVar : Var source ty) (input : (environment target).Carrier) :
    lookup boundVar (assemble values input) = values boundVar input := by
  induction boundVar with
  | head => rfl
  | tail boundVar induction => exact induction _

/-- The values a traversal may put for a variable. They include every variable,
stay admitted under weakening, are interpretable, and denote the same thing
once weakened past a new binder. -/
@[trust_claim] structure Kit where
  Admits : {context : Ctx} → {ty : Ty} → Val context ty → Prop
  var : ∀ {context : Ctx} {ty : Ty} (boundVar : Var context ty), Admits (.var boundVar)
  weaken : ∀ {context : Ctx} {ty bound : Ty} {value : Val context ty},
    Admits value → Admits (value.weaken bound)
  interpretable : ∀ {context : Ctx} {ty : Ty} {value : Val context ty},
    Admits value → Interpretable value
  interpret_weaken : ∀ {context : Ctx} {ty bound : Ty} {value : Val context ty}
    (admits : Admits value) (argument : (space bound).Carrier)
    (input : (environment context).Carrier),
    interpret (value.weaken bound) (interpretable (weaken admits)) (argument, input) =
      interpret value (interpretable admits) input

/-- A substitution whose every image the kit admits. -/
def Kit.Images (kit : Kit) {source target : Ctx}
    (substitution : RePPL.Ch.Substitution source target) : Prop :=
  ∀ {ty : Ty} (boundVar : Var source ty), kit.Admits (substitution boundVar)

/-- A substitution whose every image is interpretable. -/
@[trust_claim] def SubstitutionInterpretable {source target : Ctx}
    (substitution : RePPL.Ch.Substitution source target) : Prop :=
  ∀ {ty : Ty} (boundVar : Var source ty), Interpretable (substitution boundVar)

variable {kit : Kit}

namespace Kit.Images

/-- Admitted images stay admitted beneath one more binder. -/
@[trust_claim] theorem lift {source target : Ctx} {bound : Ty}
    {substitution : RePPL.Ch.Substitution source target} (images : kit.Images substitution) :
    kit.Images (RePPL.Ch.Substitution.lift (bound := bound) substitution) := by
  intro ty boundVar
  cases boundVar with
  | head => exact kit.var _
  | tail boundVar => exact kit.weaken (images boundVar)

/-- Admitted images are interpretable. -/
@[trust_claim] theorem interpretable {source target : Ctx}
    {substitution : RePPL.Ch.Substitution source target} (images : kit.Images substitution) :
    SubstitutionInterpretable substitution :=
  fun boundVar => kit.interpretable (images boundVar)

/-- Binder lifting leaves the new semantic head intact and transforms the tail. -/
@[trust_claim] theorem lifted_agreement {source target : Ctx} {bound : Ty}
    {substitution : RePPL.Ch.Substitution source target} (images : kit.Images substitution)
    (input : (environment target).Carrier) (original : (environment source).Carrier)
    (agreement : ∀ {ty : Ty} (boundVar : Var source ty),
      interpret (substitution boundVar) (kit.interpretable (images boundVar)) input =
        lookup boundVar original)
    (argument : (space bound).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (bound :: source) ty),
      interpret (substitution.lift boundVar) (kit.interpretable (images.lift boundVar))
          (argument, input) =
        lookup boundVar (argument, original) := by
  intro ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      exact (kit.interpret_weaken (images boundVar) argument input).trans (agreement boundVar)

end Kit.Images

/-- A substitution with interpretable images denotes a QBS environment morphism. -/
@[trust_claim] noncomputable def denotedEnvironment {source target : Ctx}
    (substitution : RePPL.Ch.Substitution source target)
    (images : SubstitutionInterpretable substitution) :
    QuasiBorel.Hom (environment target) (environment source) :=
  assemble (fun boundVar => interpret (substitution boundVar) (images boundVar))

/-- A phrase's meaning commutes with every traversal of the kit at any two
environments the traversal relates. Both conditions are premises. -/
@[reducible] def TraverseAt (kit : Kit) {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) : Prop :=
  ∀ (interpretable : Interpretable phrase) {target : Ctx}
    (substitution : RePPL.Ch.Substitution source target)
    (images : kit.Images substitution)
    (substituted : Interpretable (phrase.subst substitution))
    (input : (environment target).Carrier) (original : (environment source).Carrier),
    (∀ {ty : Ty} (boundVar : Var source ty),
      interpret (substitution boundVar) (kit.interpretable (images boundVar)) input =
        lookup boundVar original) →
    interpret (phrase.subst substitution) substituted input = interpret phrase interpretable original

namespace Recur

variable {grade : Grade} {ty : Ty}

/-- Two scopes of the recursive binder, the second in a traversed context. The
traversal sends the binder to the binder, and every image omits the second
binder wherever the first scope erases the variable, as the kit's images of the
erased contexts say. -/
@[trust_claim] structure Scope.Related {firstContext secondContext source target : Ctx}
    (kit : Kit) (first : Scope firstContext grade ty source)
    (second : Scope secondContext grade ty target)
    (substitution : RePPL.Ch.Substitution source target) : Prop where
  again : substitution first.again = .var second.again
  erased : ∃ erasedSubstitution : RePPL.Ch.Substitution first.erased second.erased,
    kit.Images erasedSubstitution ∧ ∀ {value : Ty} (boundVar : Var source value),
      Finite.renameOption (substitution boundVar) second.drop =
        (first.drop boundVar).map (fun image => erasedSubstitution image)

namespace Scope.Related

variable {firstContext secondContext source target : Ctx}

/-- The lifted traversal relates the two bodies' own scopes. -/
@[trust_claim] theorem root {substitution : RePPL.Ch.Substitution source target}
    (images : kit.Images substitution) :
    Scope.Related kit (Scope.root source grade ty) (Scope.root target grade ty)
      substitution.lift where
  again := rfl
  erased := ⟨substitution, images, fun boundVar => by
    cases boundVar with
    | head => rfl
    | tail boundVar =>
        exact (Finite.renameOption_rename (substitution boundVar) (Renaming.weaken _) _
          (fun boundVar => some boundVar) (fun _ => rfl)).trans
          (Finite.renameOption_identity _)⟩

/-- Related scopes stay related under one more binder. -/
@[trust_claim] theorem cons {first : Scope firstContext grade ty source}
    {second : Scope secondContext grade ty target}
    {substitution : RePPL.Ch.Substitution source target}
    (substituted : Scope.Related kit first second substitution) (bound : Ty) :
    Scope.Related kit (first.cons bound) (second.cons bound) substitution.lift where
  again := by
    show (substitution first.again).weaken bound = Phrase.var (Var.tail second.again)
    rw [substituted.again]
    rfl
  erased := by
    obtain ⟨erasedSubstitution, images, agree⟩ := substituted.erased
    exact ⟨erasedSubstitution.lift, images.lift, Finite.lift_substitution_agree first.drop
      second.drop substitution erasedSubstitution agree⟩

/-- A phrase names the binder exactly when its traversal does. -/
@[trust_claim] theorem omits {first : Scope firstContext grade ty source}
    {second : Scope secondContext grade ty target}
    {substitution : RePPL.Ch.Substitution source target}
    (substituted : Scope.Related kit first second substitution) {judgment : Judgment}
    (phrase : Phrase source judgment) :
    second.omits (phrase.subst substitution) = first.omits phrase := by
  obtain ⟨erasedSubstitution, _, agree⟩ := substituted.erased
  unfold Scope.omits
  rw [Finite.renameOption_subst phrase first.drop second.drop substitution erasedSubstitution
    agree]
  cases Finite.renameOption phrase first.drop <;> rfl

end Scope.Related

/-- Two readings agree wherever the substitution relates their environments and
their approximants agree at the captured points. -/
def Traverses (kit : Kit) {firstContext secondContext source target : Ctx} {result : Ty}
    (first : Scope firstContext grade ty source) (second : Scope secondContext grade ty target)
    (substitution : RePPL.Ch.Substitution source target)
    (images : kit.Images substitution)
    (reading : Denotation (Map firstContext grade ty source result))
    (substitutedReading : Denotation (Map secondContext grade ty target result)) : Prop :=
  ∀ (exists_ : reading.Dom) (substitutedExists : substitutedReading.Dom)
    (input : (environment target).Carrier) (original : (environment source).Carrier),
    (∀ {value : Ty} (boundVar : Var source value),
      interpret (substitution boundVar) (kit.interpretable (images boundVar)) input =
        lookup boundVar original) →
    ∀ (substitutedFamily : QuasiBorel.SFinite.FamilyHom (Outer secondContext grade ty) (space ty))
      (family : QuasiBorel.SFinite.FamilyHom (Outer firstContext grade ty) (space ty)),
      substitutedFamily (second.capture input) = family (first.capture original) →
      (substitutedReading.get substitutedExists).operator substitutedFamily input =
        (reading.get exists_).operator family original

/-- A code phrase's reading and its substitution's reading agree at related
scopes. -/
def Reads (kit : Kit) {source : Ctx} {childGrade : Grade} {result : Ty}
    (phrase : Phrase source (.code childGrade result)) : Prop :=
  ∀ {grade : Grade} {ty : Ty} {firstContext secondContext target : Ctx}
    (first : Scope firstContext grade ty source) (second : Scope secondContext grade ty target)
    (substitution : RePPL.Ch.Substitution source target)
    (images : kit.Images substitution),
    Scope.Related kit first second substitution →
    Traverses kit first second substitution images (read first phrase)
      (read second (phrase.subst substitution))

/-- The same for the open reading alone. -/
def Opens (kit : Kit) {source : Ctx} {childGrade : Grade} {result : Ty}
    (phrase : Phrase source (.code childGrade result)) : Prop :=
  ∀ {grade : Grade} {ty : Ty} {firstContext secondContext target : Ctx}
    (first : Scope firstContext grade ty source) (second : Scope secondContext grade ty target)
    (substitution : RePPL.Ch.Substitution source target)
    (images : kit.Images substitution),
    Scope.Related kit first second substitution →
    Traverses kit first second substitution images (recurRead phrase first)
      (recurRead (phrase.subst substitution) second)

/-- A phrase without an open reading agrees vacuously. -/
@[trust_claim] theorem Opens.unread {source : Ctx} {childGrade : Grade} {result : Ty}
    {phrase : Phrase source (.code childGrade result)}
    (closed : ∀ {grade : Grade} {ty : Ty} {context : Ctx} (scope : Scope context grade ty source),
      ¬ (recurRead phrase scope).Dom) :
    Opens kit phrase := by
  intro grade ty firstContext secondContext target first second substitution images substituted
    exists_
  exact (closed first exists_).elim

/-- A child's reading agrees with its substitution's when its meaning and its
open reading do. -/
@[trust_claim] theorem reads_of {source : Ctx} {childGrade : Grade} {result : Ty}
    {phrase : Phrase source (.code childGrade result)} (substAt : TraverseAt kit phrase)
    (opens : Opens kit phrase) : TraverseAt kit phrase ∧ Reads kit phrase := by
  refine And.intro substAt ?_
  intro grade ty firstContext secondContext target first second substitution images substituted
    exists_ substitutedExists input original agreement substitutedFamily family families
  cases omitted : first.omits phrase with
  | true =>
      obtain ⟨own, ownEqual⟩ := child_omitted first phrase _ _ omitted exists_
      obtain ⟨substitutedOwn, substitutedEqual⟩ := child_omitted second
        (phrase.subst substitution) _ _ ((substituted.omits phrase).trans omitted)
        substitutedExists
      exact (congrArg (fun map : Map secondContext grade ty target result =>
          map.operator substitutedFamily input) substitutedEqual).trans
        ((congrArg (Laws.embed childGrade (space result))
          (substAt own substitution images substitutedOwn input original agreement)).trans
          (congrArg (fun map : Map firstContext grade ty source result =>
            map.operator family original) ownEqual).symm)
  | false =>
      obtain ⟨opened, openEqual⟩ := child_opened first phrase _ _ omitted exists_
      obtain ⟨substitutedOpened, substitutedEqual⟩ := child_opened second
        (phrase.subst substitution) _ _ ((substituted.omits phrase).trans omitted)
        substitutedExists
      exact (congrArg (fun map : Map secondContext grade ty target result =>
          map.operator substitutedFamily input) substitutedEqual).trans
        ((opens first second substitution images substituted opened substitutedOpened input
          original agreement substitutedFamily family families).trans
          (congrArg (fun map : Map firstContext grade ty source result =>
            map.operator family original) openEqual).symm)

/-- A recursion's least law commutes with substitution: the bodies' readings
agree at related environments, and the held laws agree everywhere. -/
@[trust_claim] theorem least_traverse {source target : Ctx}
    (body : Phrase (.thunk grade ty :: source) (.code grade ty)) (reads : Reads kit body)
    (substitution : RePPL.Ch.Substitution source target)
    (images : kit.Images substitution) (reading : (bodyReading body).Dom)
    (substitutedReading : (bodyReading (body.subst substitution.lift)).Dom)
    (holds : Holds grade ty source) (substitutedHolds : Holds grade ty target)
    (input : (environment target).Carrier) (original : (environment source).Carrier)
    (agreement : ∀ {value : Ty} (boundVar : Var source value),
      interpret (substitution boundVar) (kit.interpretable (images boundVar)) input =
        lookup boundVar original) :
    least ((bodyReading (body.subst substitution.lift)).get substitutedReading) substitutedHolds
        input =
      least ((bodyReading body).get reading) holds original :=
  least_congr_at _ _ _ _ fun substitutedFamily family families =>
    reads (Scope.root source grade ty) (Scope.root target grade ty) substitution.lift images.lift
      (Scope.Related.root images) reading substitutedReading _ _
      (fun boundVar =>
        (congrArg (fun law => interpret (substitution.lift boundVar)
          (kit.interpretable (images.lift boundVar)) (law, input))
          (holder_congr substitutedHolds holds input original)).trans
          (images.lifted_agreement input original agreement _ boundVar))
      substitutedFamily family families

/-- A recursion's meaning commutes with substitution when its body's reading
does. -/
@[trust_claim] theorem traverse_at {source : Ctx}
    (body : Phrase (.thunk grade ty :: source) (.code grade ty)) (reads : Reads kit body) :
    TraverseAt kit (Phrase.recur body) := by
  intro interpretable target substitution images substituted input original agreement
  apply Laws.embed_injective grade (space ty)
  exact (congrArg (fun family : QuasiBorel.SFinite.FamilyHom (environment target) (space ty) =>
      family input) (interpret_recur_embed (body.subst substitution.lift) substituted)).trans
    ((least_traverse body reads substitution images (And.left interpretable) (And.left substituted)
      (And.left (And.right interpretable)) (And.left (And.right substituted)) input original
        agreement).trans
      (congrArg (fun family : QuasiBorel.SFinite.FamilyHom (environment source) (space ty) =>
        family original) (interpret_recur_embed body interpretable)).symm)


/-- The binder's position can be held in any context whose environments map
back to the original's. -/
@[trust_claim] theorem Holds.pull {grade : Grade} {ty : Ty} {source target : Ctx}
    (back : (environment target).Carrier → (environment source).Carrier)
    (holds : Holds grade ty source) : Holds grade ty target := by
  cases grade with
  | sfin => trivial
  | prob => exact Or.imp id (fun empty point => empty (back point)) holds

/-- A recursion is ready wherever its least law is some ready recursion's. -/
@[trust_claim] theorem ready_of_least {grade : Grade} {ty : Ty} {first second : Ctx}
    {firstReading : Map first grade ty (.thunk grade ty :: first) ty}
    {secondReading : Map second grade ty (.thunk grade ty :: second) ty}
    {firstHolds : Holds grade ty first} {secondHolds : Holds grade ty second}
    (same : ∀ point, ∃ other,
      least firstReading firstHolds point = least secondReading secondHolds other)
    (ready : Ready grade secondReading secondHolds) : Ready grade firstReading firstHolds := by
  cases grade with
  | sfin => trivial
  | prob =>
      intro point
      obtain ⟨other, equal⟩ := same point
      change Measure.Measure.IsProbability (least firstReading firstHolds point).val
      rw [equal]
      exact ready other

end Recur

/-- What substitution preserves of a phrase: its meaning, and at code its
positive reading. -/
def TraverseMotive (kit : Kit) :
    {source : Ctx} → {judgment : Judgment} → Phrase source judgment → Prop
  | _, .val _, phrase => TraverseAt kit phrase
  | _, .code _ _, phrase => TraverseAt kit phrase ∧ Recur.Reads kit phrase
  | _, .args _, phrase => TraverseAt kit phrase

/-- Every phrase's meaning and positive reading commute with substitution by
interpretable images. -/
@[trust_claim] theorem traverse_motive (kit : Kit) {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) : TraverseMotive kit phrase := by
  induction phrase with
  | var boundVar =>
      intro interpretable target substitution images substituted input original agreement
      exact agreement boundVar
  | unit | bool | atom | nat | real | nnrat | positive | interval | literal | argsNil
    | listNil | nullary =>
      intro interpretable target substitution images substituted input original agreement
      rfl
  | thunk body induction =>
      intro interpretable target substitution images substituted input original agreement
      exact And.left induction interpretable substitution images substituted input original agreement
  | atomEq left right leftIH rightIH =>
      intro interpretable target substitution images substituted input original agreement
      exact congr (congrArg atomEqual
        (leftIH (And.left interpretable) substitution images (And.left substituted) input original
            agreement))
        (rightIH (And.right interpretable) substitution images (And.right substituted) input
            original agreement)
  | indexEq left right leftIH rightIH =>
      intro interpretable target substitution images substituted input original agreement
      exact congr (congrArg (Shape.indexEqual _)
        (leftIH (And.left interpretable) substitution images (And.left substituted) input original
            agreement))
        (rightIH (And.right interpretable) substitution images (And.right substituted) input
            original agreement)
  | indexArith op left right leftIH rightIH =>
      intro interpretable target substitution images substituted input original agreement
      exact congr (congrArg (IndexArith.eval op)
        (leftIH (And.left interpretable) substitution images (And.left substituted) input original
            agreement))
        (rightIH (And.right interpretable) substitution images (And.right substituted) input
            original agreement)
  | pair left right leftIH rightIH =>
      intro interpretable target substitution images substituted input original agreement
      exact Prod.ext (leftIH (And.left interpretable) substitution images (And.left substituted)
          input original agreement)
        (rightIH (And.right interpretable) substitution images (And.right substituted) input
            original agreement)
  | listCons head tail headIH tailIH =>
      intro interpretable target substitution images substituted input original agreement
      exact congr (congrArg List.cons
        (headIH (And.left interpretable) substitution images (And.left substituted) input original
            agreement))
        (tailIH (And.right interpretable) substitution images (And.right substituted) input
            original agreement)
  | listView child induction =>
      intro interpretable target substitution images substituted input original agreement
      simp only [Phrase.subst, interpret_listView]
      rw [induction interpretable substitution images substituted input original agreement]
  | listFold step initial values stepIH initialIH valuesIH =>
      intro interpretable target substitution images substituted input original agreement
      simp only [Phrase.subst, interpret_listFold]
      rw [stepIH (And.left interpretable) substitution images (And.left substituted) input original
          agreement,
        initialIH (And.left (And.right interpretable)) substitution images (And.left (And.right
            substituted)) input original agreement,
        valuesIH (And.right (And.right interpretable)) substitution images (And.right (And.right
            substituted)) input original agreement]
  | argsCons first rest firstIH restIH =>
      intro interpretable target substitution images substituted input original agreement
      exact Prod.ext (firstIH (And.left interpretable) substitution images (And.left substituted)
          input original agreement)
        (restIH (And.right interpretable) substitution images (And.right substituted) input
            original agreement)
  | projectFirst child induction =>
      intro interpretable target substitution images substituted input original agreement
      exact congrArg Prod.fst (induction interpretable
        substitution images substituted input original agreement)
  | projectSecond child induction =>
      intro interpretable target substitution images substituted input original agreement
      exact congrArg Prod.snd (induction interpretable
        substitution images substituted input original agreement)
  | inl child induction =>
      intro interpretable target substitution images substituted input original agreement
      exact congrArg Sum.inl (induction interpretable
        substitution images substituted input original agreement)
  | inr child induction =>
      intro interpretable target substitution images substituted input original agreement
      exact congrArg Sum.inr (induction interpretable
        substitution images substituted input original agreement)
  | valueSumCases scrutinee left right scrutineeIH leftIH rightIH =>
      intro interpretable target substitution images substituted input original agreement
      have scrutineeEqual :=
        scrutineeIH (And.left interpretable) substitution images (And.left substituted) input
            original agreement
      change sumCases (interpret (scrutinee.subst substitution) (And.left substituted))
        (interpret (left.subst substitution.lift) (And.left (And.right substituted))) (interpret
            (right.subst substitution.lift) (And.right (And.right substituted)))
          input =
        sumCases (interpret scrutinee (And.left interpretable))
          (interpret left (And.left (And.right interpretable)))
          (interpret right (And.right (And.right interpretable))) original
      simp only [sumCases_apply]
      rw [scrutineeEqual]
      cases interpret scrutinee (And.left interpretable) original with
      | inl argument =>
          exact leftIH (And.left (And.right interpretable)) substitution.lift images.lift (And.left
              (And.right substituted)) _ _
            (images.lifted_agreement input original agreement argument)
      | inr argument =>
          exact rightIH (And.right (And.right interpretable)) substitution.lift images.lift
              (And.right (And.right substituted)) _ _
            (images.lifted_agreement input original agreement argument)
  | lam body induction =>
      intro interpretable target substitution images substituted input original agreement
      apply QuasiBorel.Hom.ext
      intro argument
      exact induction interpretable substitution.lift images.lift substituted _ _
        (images.lifted_agreement input original agreement argument)
  | app function argument functionIH argumentIH =>
      intro interpretable target substitution images substituted input original agreement
      exact congr (congrArg QuasiBorel.Hom.toFun
        (functionIH (And.left interpretable) substitution images (And.left substituted) input
            original agreement))
        (argumentIH (And.right interpretable) substitution images (And.right substituted) input
            original agreement)
  | ite condition left right conditionIH leftIH rightIH =>
      intro interpretable target substitution images substituted input original agreement
      have conditionEqual :=
        conditionIH (And.left interpretable) substitution images (And.left substituted) input
            original agreement
      change (match interpret (condition.subst substitution) (And.left substituted) input with
        | true => interpret (left.subst substitution) (And.left (And.right substituted)) input
        | false => interpret (right.subst substitution) (And.right (And.right substituted)) input) =
        (match interpret condition (And.left interpretable) original with
        | true => interpret left (And.left (And.right interpretable)) original
        | false => interpret right (And.right (And.right interpretable)) original)
      rw [conditionEqual]
      cases interpret condition (And.left interpretable) original
      · exact rightIH (And.right (And.right interpretable)) substitution images (And.right
          (And.right substituted)) input original
          agreement
      · exact leftIH (And.left (And.right interpretable)) substitution images (And.left (And.right
          substituted)) input original
          agreement
  | binary op left right leftIH rightIH =>
      intro interpretable target substitution images substituted input original agreement
      exact congr (congrArg (fun left right => (binaryValue op).toFun (left, right))
        (leftIH (And.left interpretable) substitution images (And.left substituted) input
          original agreement))
        (rightIH (And.right interpretable) substitution images (And.right substituted) input
          original agreement)
  | unary op child childIH =>
      intro interpretable target substitution images substituted input original agreement
      exact congrArg (unaryValue op).toFun
        (childIH interpretable substitution images substituted input original agreement)
  | reduce op numeric child childIH =>
      intro interpretable target substitution images substituted input original agreement
      exact congrArg (reduce _ op numeric).toFun
        (childIH interpretable substitution images substituted input original agreement)
  | @tabulate context shape element body induction =>
      intro interpretable target substitution images substituted input original agreement
      apply QuasiBorel.Hom.ext
      intro argument
      exact induction interpretable substitution.lift images.lift substituted _ _
        (images.lifted_agreement (bound := .index shape) input original
          agreement argument)
  | tensorIndex tensor index tensorIH indexIH =>
      intro interpretable target substitution images substituted input original agreement
      exact congr (congrArg QuasiBorel.Hom.toFun
        (tensorIH (And.left interpretable) substitution images (And.left substituted) input
            original agreement))
        (indexIH (And.right interpretable) substitution images (And.right substituted) input
            original agreement)
  | recur body induction =>
      exact Recur.reads_of (Recur.traverse_at body (@And.right _ _ induction))
        (Recur.Opens.unread fun _ exists_ => by exact exists_)
  | vmap values body valuesIH bodyIH =>
      refine Recur.reads_of ?_
        (Recur.Opens.unread fun _ exists_ => by exact exists_)
      intro interpretable target substitution images substituted input original agreement
      exact vmapValue_congr_at _ _ _ _
        (valuesIH (And.left interpretable) substitution images (And.left substituted) input
          original agreement)
        fun point => And.left bodyIH (And.right interpretable) substitution.lift images.lift
          (And.right substituted) _ _
          (images.lifted_agreement input original agreement point)
  | superpose countable body induction =>
      refine Recur.reads_of ?_
        (Recur.Opens.unread fun _ exists_ => by exact exists_)
      intro interpretable target substitution images substituted input original agreement
      exact superposeValue_congr_at countable _ _ fun point =>
        And.left induction interpretable substitution.lift images.lift substituted _ _
          (images.lifted_agreement input original agreement point)
  | mem key body induction =>
      refine Recur.reads_of ?_
        (Recur.Opens.unread fun _ exists_ => by exact exists_)
      intro interpretable target substitution images substituted input original agreement
      exact selectedMemValue_congr_at key (And.right interpretable) _ _ fun point =>
        And.left induction (And.left interpretable) substitution.lift images.lift
          (And.left substituted) _ _
          (images.lifted_agreement input original agreement point)
  | normalize body induction =>
      refine Recur.reads_of ?_
        (Recur.Opens.unread fun _ exists_ => by exact exists_)
      intro interpretable target substitution images substituted input original agreement
      exact normalize_congr_at _ (And.right substituted (And.left substituted))
        _ (And.right interpretable (And.left interpretable))
        (And.left induction (And.left interpretable) substitution images (And.left substituted)
          input original agreement)
  | force child induction =>
      refine Recur.reads_of ?_ ?_
      · intro interpretable target substitution images substituted input original agreement
        exact induction interpretable substitution images substituted input original agreement
      · intro grade ty firstContext secondContext target first second substitution images
          substitutedScope exists_ substitutedExists input original agreement substitutedFamily
          family families
        obtain ⟨boundVar, rfl, same⟩ := Recur.force_dom first exists_
        cases same
        revert substitutedExists
        show ∀ substitutedExists : (Recur.force second (substitution first.again)).Dom,
          ((Recur.force second (substitution first.again)).get substitutedExists).operator
              substitutedFamily input = _
        rw [substitutedScope.again]
        exact fun _ => families
  | ret value induction =>
      refine Recur.reads_of ?_
        (Recur.Opens.unread fun _ exists_ => by exact exists_)
      intro interpretable target substitution images substituted input original agreement
      exact congrArg (Laws.unit .prob _).toFun
        (induction interpretable substitution images substituted input original agreement)
  | realFn function argument induction =>
      refine Recur.reads_of ?_
        (Recur.Opens.unread fun _ exists_ => by exact exists_)
      intro interpretable target substitution images substituted input original agreement
      exact congrArg (QuasiBorel.Hom.comp (Laws.unit .prob _) (realFunctionValue function)).toFun
        (induction interpretable substitution images substituted input original agreement)
  | prim primitive arguments induction =>
      refine Recur.reads_of ?_
        (Recur.Opens.unread fun _ exists_ => by exact exists_)
      intro interpretable target substitution images substituted input original agreement
      exact congrArg (primitiveValue primitive).toFun
        (induction interpretable substitution images substituted input original agreement)
  | lift body induction =>
      refine Recur.reads_of ?_
        (Recur.Opens.unread fun _ exists_ => by exact exists_)
      intro interpretable target substitution images substituted input original agreement
      exact congrArg (QuasiBorel.SFinite.ofProbabilityHom _).toFun
        (And.left induction interpretable substitution images substituted input original
          agreement)
  | score weight induction =>
      refine Recur.reads_of ?_
        (Recur.Opens.unread fun _ exists_ => by exact exists_)
      intro interpretable target substitution images substituted input original agreement
      exact congrArg scoreValue.toFun
        (induction interpretable substitution images substituted input original agreement)
  | bind source body sourceIH bodyIH =>
      refine Recur.reads_of ?_ ?_
      · intro interpretable target substitution images substituted input original agreement
        change Laws.sequence _ _ (interpret (source.subst substitution) (And.left substituted))
            (interpret (body.subst substitution.lift) (And.right substituted)) input =
          Laws.sequence _ _ (interpret source (And.left interpretable))
            (interpret body (And.right interpretable)) original
        rw [Laws.sequence_apply, Laws.sequence_apply,
          And.left sourceIH (And.left interpretable) substitution images (And.left substituted)
            input original agreement]
        congr 1
        apply QuasiBorel.Hom.ext
        intro argument
        exact congrArg (Laws.widenRight _ _ _).toFun
          (And.left bodyIH (And.right interpretable) substitution.lift images.lift
            (And.right substituted) _ _
            (images.lifted_agreement input original agreement argument))
      · intro grade ty firstContext secondContext target first second substitution images
          substitutedScope exists_ substitutedExists input original agreement substitutedFamily
          family families
        show (Recur.bind
              ((Recur.read second (source.subst substitution)).get (And.left substitutedExists))
              ((Recur.read (second.cons _) (body.subst substitution.lift)).get
                (And.right substitutedExists))).operator substitutedFamily input =
          (Recur.bind ((Recur.read first source).get (And.left exists_))
            ((Recur.read (first.cons _) body).get (And.right exists_))).operator family original
        rw [Recur.bind_operator, Recur.bind_operator]
        exact congr (congrArg QuasiBorel.SFinite.bind
          (And.right sourceIH first second substitution images substitutedScope (And.left exists_)
            (And.left substitutedExists) input original agreement substitutedFamily family
            families))
          (QuasiBorel.Hom.ext fun argument =>
            And.right bodyIH (first.cons _) (second.cons _) substitution.lift images.lift
              (substitutedScope.cons _) (And.right exists_) (And.right substitutedExists)
              (argument, input) (argument, original)
              (images.lifted_agreement input original agreement argument)
              substitutedFamily family families)
  | sumCases scrutinee left right scrutineeIH leftIH rightIH =>
      refine Recur.reads_of ?_ ?_
      · intro interpretable target substitution images substituted input original agreement
        have scrutineeEqual :=
          scrutineeIH (And.left interpretable) substitution images (And.left substituted) input
              original agreement
        change sumCases (interpret (scrutinee.subst substitution) (And.left substituted))
          (interpret (left.subst substitution.lift) (And.left (And.right substituted))) (interpret
              (right.subst substitution.lift) (And.right (And.right substituted)))
            input =
          sumCases (interpret scrutinee (And.left interpretable))
            (interpret left (And.left (And.right interpretable)))
            (interpret right (And.right (And.right interpretable))) original
        simp only [sumCases_apply]
        rw [scrutineeEqual]
        cases interpret scrutinee (And.left interpretable) original with
        | inl argument =>
            exact And.left leftIH (And.left (And.right interpretable)) substitution.lift
              images.lift (And.left (And.right substituted)) _ _
              (images.lifted_agreement input original agreement argument)
        | inr argument =>
            exact And.left rightIH (And.right (And.right interpretable)) substitution.lift
              images.lift (And.right (And.right substituted)) _ _
              (images.lifted_agreement input original agreement argument)
      · intro grade ty firstContext secondContext target first second substitution images
          substitutedScope exists_ substitutedExists input original agreement substitutedFamily
          family families
        show (Recur.cases
              (interpret (scrutinee.subst substitution) (And.left (And.right substitutedExists)))
              ((Recur.read (second.cons _) (left.subst substitution.lift)).get
                (And.left (And.right (And.right substitutedExists))))
              ((Recur.read (second.cons _) (right.subst substitution.lift)).get
                (And.right (And.right (And.right substitutedExists))))).operator
                  substitutedFamily input =
          (Recur.cases (interpret scrutinee (And.left (And.right exists_)))
            ((Recur.read (first.cons _) left).get (And.left (And.right (And.right exists_))))
            ((Recur.read (first.cons _) right).get
              (And.right (And.right (And.right exists_))))).operator family original
        rw [Recur.cases_operator, Recur.cases_operator,
          scrutineeIH (And.left (And.right exists_)) substitution images
            (And.left (And.right substitutedExists)) input original agreement]
        cases interpret scrutinee (And.left (And.right exists_)) original with
        | inl argument =>
            exact And.right leftIH (first.cons _) (second.cons _) substitution.lift images.lift
              (substitutedScope.cons _) (And.left (And.right (And.right exists_)))
              (And.left (And.right (And.right substitutedExists))) (argument, input)
              (argument, original)
              (images.lifted_agreement input original agreement argument)
              substitutedFamily family families
        | inr argument =>
            exact And.right rightIH (first.cons _) (second.cons _) substitution.lift images.lift
              (substitutedScope.cons _) (And.right (And.right (And.right exists_)))
              (And.right (And.right (And.right substitutedExists))) (argument, input)
              (argument, original)
              (images.lifted_agreement input original agreement argument)
              substitutedFamily family families

/-- Hygienic substitution commutes with the interpretation at related inputs,
code included. Both conditions are premises. -/
@[trust_claim] theorem interpret_traverse_at {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) (interpretable : Interpretable phrase) {target : Ctx}
    (substitution : RePPL.Ch.Substitution source target)
    (images : kit.Images substitution)
    (substituted : Interpretable (phrase.subst substitution))
    (input : (environment target).Carrier) (original : (environment source).Carrier)
    (agreement : ∀ {ty : Ty} (boundVar : Var source ty),
      interpret (substitution boundVar) (kit.interpretable (images boundVar)) input =
        lookup boundVar original) :
    interpret (phrase.subst substitution) substituted input =
      interpret phrase interpretable original :=
  match judgment, phrase, traverse_motive kit phrase with
  | .val _, _, motive =>
      motive interpretable substitution images substituted input original agreement
  | .code _ _, _, motive =>
      And.left motive interpretable substitution images substituted input original agreement
  | .args _, _, motive =>
      motive interpretable substitution images substituted input original agreement

/-- A phrase's condition transfers to its substitution by interpretable images. -/
@[reducible] def TraverseDefined (kit : Kit) {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) : Prop :=
  ∀ (_ : Interpretable phrase) {target : Ctx} (substitution : RePPL.Ch.Substitution source target),
    kit.Images substitution → Interpretable (phrase.subst substitution)

namespace Recur

/-- An open reading at one scope exists at every related scope of the
substitution. -/
def OpensDefined (kit : Kit) {source : Ctx} {childGrade : Grade} {result : Ty}
    (phrase : Phrase source (.code childGrade result)) : Prop :=
  ∀ {grade : Grade} {ty : Ty} {firstContext secondContext target : Ctx}
    (first : Scope firstContext grade ty source) (second : Scope secondContext grade ty target)
    (substitution : RePPL.Ch.Substitution source target),
    kit.Images substitution → Scope.Related kit first second substitution →
    (recurRead phrase first).Dom → (recurRead (phrase.subst substitution) second).Dom

/-- A phrase without an open reading transfers vacuously. -/
@[trust_claim] theorem OpensDefined.unread {source : Ctx} {childGrade : Grade}
    {result : Ty} {phrase : Phrase source (.code childGrade result)}
    (closed : ∀ {grade : Grade} {ty : Ty} {context : Ctx} (scope : Scope context grade ty source),
      ¬ (recurRead phrase scope).Dom) :
    OpensDefined kit phrase := by
  intro grade ty firstContext secondContext target first second substitution images substituted
    exists_
  exact (closed first exists_).elim

/-- A child's reading exists at every related scope when its condition and its
open reading transfer. -/
@[trust_claim] theorem read_defined {source : Ctx} {childGrade : Grade} {result : Ty}
    {phrase : Phrase source (.code childGrade result)} (defined : TraverseDefined kit phrase)
    (opens : OpensDefined kit phrase) {grade : Grade} {ty : Ty}
    {firstContext secondContext target : Ctx}
    (first : Scope firstContext grade ty source) (second : Scope secondContext grade ty target)
    (substitution : RePPL.Ch.Substitution source target)
    (images : kit.Images substitution)
    (substituted : Scope.Related kit first second substitution)
    (exists_ : (read first phrase).Dom) : (read second (phrase.subst substitution)).Dom := by
  revert exists_
  unfold read child
  rw [substituted.omits phrase]
  split
  · exact fun exists_ => defined exists_ substitution images
  · exact opens first second substitution images substituted

end Recur

/-- What substitution preserves of a phrase's existence: its condition, and at
code its open reading. -/
def DefinedMotive (kit : Kit) :
    {source : Ctx} → {judgment : Judgment} → Phrase source judgment → Prop
  | _, .val _, phrase => TraverseDefined kit phrase
  | _, .code _ _, phrase => TraverseDefined kit phrase ∧ Recur.OpensDefined kit phrase
  | _, .args _, phrase => TraverseDefined kit phrase

/-- Every phrase's condition and open reading transfer to its substitution by
interpretable images. -/
@[trust_claim] theorem defined_motive (kit : Kit) {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) : DefinedMotive kit phrase := by
  induction phrase with
  | var boundVar => exact fun _ {target} _ images => kit.interpretable (images boundVar)
  | recur body induction =>
      refine And.intro ?_ (Recur.OpensDefined.unread fun _ exists_ => by exact exists_)
      intro interpretable target substitution images
      have reading : (Recur.bodyReading (body.subst substitution.lift)).Dom :=
        Recur.read_defined (And.left induction) (@And.right _ _ induction) _ _
          substitution.lift images.lift (Recur.Scope.Related.root images)
          (And.left interpretable)
      refine And.intro reading
        (And.intro (Recur.Holds.pull
          (fun point => denotedEnvironment substitution images.interpretable point)
          (And.left (And.right interpretable))) fun _ other => ?_)
      exact Recur.ready_of_least
        (fun point => ⟨_, Recur.least_traverse body (@And.right _ _ (traverse_motive kit body))
          substitution images (And.left interpretable) reading
          (And.left (And.right interpretable)) other point
          (denotedEnvironment substitution images.interpretable point) (fun boundVar =>
            (lookup_assemble
              (fun boundVar => interpret (substitution boundVar) (images.interpretable boundVar))
              boundVar point).symm)⟩)
        (And.right (And.right interpretable) (And.left interpretable)
          (And.left (And.right interpretable)))
  | vmap values body valuesIH bodyIH =>
      exact And.intro (fun interpretable {target} substitution images =>
        And.intro (valuesIH (And.left interpretable) substitution images)
          (And.left bodyIH (And.right interpretable) substitution.lift images.lift))
        (Recur.OpensDefined.unread fun _ exists_ => by exact exists_)
  | superpose countable body induction =>
      exact And.intro (fun interpretable {target} substitution images =>
        And.left induction interpretable substitution.lift images.lift)
        (Recur.OpensDefined.unread fun _ exists_ => by exact exists_)
  | mem key body induction =>
      exact And.intro (fun interpretable {target} substitution images =>
        And.intro (And.left induction (And.left interpretable) substitution.lift images.lift)
          (And.right interpretable))
        (Recur.OpensDefined.unread fun _ exists_ => by exact exists_)
  | normalize body induction =>
      refine And.intro (fun interpretable {target} substitution images => ?_)
        (Recur.OpensDefined.unread fun _ exists_ => by exact exists_)
      refine And.intro (And.left induction (And.left interpretable) substitution images)
        fun substituted input => ?_
      change Measure.Measure.IsNormalizable
        (interpret (body.subst substitution) substituted input).val
      rw [interpret_traverse_at body (And.left interpretable) substitution images substituted input
        (denotedEnvironment substitution images.interpretable input) (fun boundVar =>
          (lookup_assemble
              (fun boundVar => interpret (substitution boundVar) (images.interpretable boundVar))
            boundVar input).symm)]
      exact And.right interpretable (And.left interpretable) _
  | force child induction =>
      refine And.intro (fun interpretable {target} substitution images =>
        induction interpretable substitution images) ?_
      intro grade ty firstContext secondContext target first second substitution images
        substitutedScope exists_
      obtain ⟨boundVar, rfl, same⟩ := Recur.force_dom first exists_
      cases same
      show (Recur.force second (substitution first.again)).Dom
      rw [substitutedScope.again]
      exact rfl
  | ret value induction =>
      exact And.intro (fun interpretable {target} substitution images =>
        induction interpretable substitution images)
        (Recur.OpensDefined.unread fun _ exists_ => by exact exists_)
  | realFn function argument induction =>
      exact And.intro (fun interpretable {target} substitution images =>
        induction interpretable substitution images)
        (Recur.OpensDefined.unread fun _ exists_ => by exact exists_)
  | prim primitive arguments induction =>
      exact And.intro (fun interpretable {target} substitution images =>
        induction interpretable substitution images)
        (Recur.OpensDefined.unread fun _ exists_ => by exact exists_)
  | lift body induction =>
      exact And.intro (fun interpretable {target} substitution images =>
        And.left induction interpretable substitution images)
        (Recur.OpensDefined.unread fun _ exists_ => by exact exists_)
  | score weight induction =>
      exact And.intro (fun interpretable {target} substitution images =>
        induction interpretable substitution images)
        (Recur.OpensDefined.unread fun _ exists_ => by exact exists_)
  | bind source body sourceIH bodyIH =>
      refine And.intro (fun interpretable {target} substitution images =>
        And.intro (And.left sourceIH (And.left interpretable) substitution images)
          (And.left bodyIH (And.right interpretable) substitution.lift images.lift)) ?_
      intro grade ty firstContext secondContext target first second substitution images
        substitutedScope exists_
      exact And.intro
        (Recur.read_defined (And.left sourceIH) (@And.right _ _ sourceIH) first second
          substitution images substitutedScope (And.left exists_))
        (Recur.read_defined (And.left bodyIH) (@And.right _ _ bodyIH) (first.cons _)
          (second.cons _) substitution.lift images.lift (substitutedScope.cons _)
          (And.right exists_))
  | sumCases scrutinee left right scrutineeIH leftIH rightIH =>
      refine And.intro (fun interpretable {target} substitution images =>
        And.intro (scrutineeIH (And.left interpretable) substitution images)
          (And.intro
            (And.left leftIH (And.left (And.right interpretable)) substitution.lift images.lift)
            (And.left rightIH (And.right (And.right interpretable)) substitution.lift
              images.lift))) ?_
      intro grade ty firstContext secondContext target first second substitution images
        substitutedScope exists_
      exact And.intro ((substitutedScope.omits scrutinee).trans (And.left exists_))
        (And.intro (scrutineeIH (And.left (And.right exists_)) substitution images)
          (And.intro
            (Recur.read_defined (And.left leftIH) (@And.right _ _ leftIH) (first.cons _)
              (second.cons _) substitution.lift images.lift (substitutedScope.cons _)
              (And.left (And.right (And.right exists_))))
            (Recur.read_defined (And.left rightIH) (@And.right _ _ rightIH)
              (first.cons _) (second.cons _) substitution.lift images.lift
              (substitutedScope.cons _) (And.right (And.right (And.right exists_))))))
  | thunk body induction =>
      exact fun interpretable {target} substitution images =>
        And.left induction interpretable substitution images
  | nullary op => exact fun _ {target} _ _ => trivial
  | unary op child induction =>
      exact fun interpretable {target} substitution images =>
        induction interpretable substitution images
  | binary op left right leftIH rightIH =>
      exact fun interpretable {target} substitution images =>
        And.intro (leftIH (And.left interpretable) substitution images)
          (rightIH (And.right interpretable) substitution images)
  | _ =>
      simp_all [DefinedMotive, TraverseDefined, Interpretable, Phrase.subst, denote,
        Kit.Images.lift]

/-- A phrase's condition transfers to its substitution by interpretable images. -/
@[trust_claim] theorem Interpretable.traverse {source : Ctx} {judgment : Judgment}
    {phrase : Phrase source judgment} (interpretable : Interpretable phrase) {target : Ctx}
    (substitution : RePPL.Ch.Substitution source target)
    (images : kit.Images substitution) :
    Interpretable (phrase.subst substitution) :=
  match judgment, phrase, defined_motive kit phrase with
  | .val _, _, motive => motive interpretable substitution images
  | .code _ _, _, motive => And.left motive interpretable substitution images
  | .args _, _, motive => motive interpretable substitution images

end RePPL.Ch.HigherOrder
