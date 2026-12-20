module

public import RePPL.Ch.Meaning.Safe.Images
public import RePPL.Ch.Meaning.Safe.Rules
public import RePPL.Ch.Meaning.Safe.Substitution
public import RePPL.Ch.Meaning.Safe.Values

/-!
# What the images of a built substitution mean

`Meaning.subst_at` reads a substituted phrase at the environment its images
describe. Besides each image's safety it asks what the image means: the
variable's value in that environment. A renaming's image means the renamed
variable's value (`ofRenaming_lookup`), a pushed image's value goes in front of
what the rest reads (`push_lookup`), and two variables read from one pair read
its components (`pairRead`).

A program assembled by substitution is read back by these, one combinator at
a time, with no case split on its context.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.Images

open Probability
open Probability.QuasiBorel (Hom)
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding RePPL.Ch.Meaning
open RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Safe.Meaning

variable {source target context : Ctx} {judgment : Judgment}

noncomputable def argumentMap (sub : Substitution source target)
    (images : ∀ {ty : Ty} (v : Var source ty), Safe (sub v) Measure.Set.univ) :
    Hom (environment target) (environment source) :=
  Space.Traversal.assemble fun v => meaning (sub v) (images v)

theorem argumentMap_lookup (sub : Substitution source target)
    (images : ∀ {ty : Ty} (v : Var source ty), Safe (sub v) Measure.Set.univ)
    (input : (environment target).Carrier) {ty : Ty} (v : Var source ty) :
    meaning (sub v) (images v) input = lookup v (argumentMap sub images input) :=
  (Space.Traversal.lookup_assemble (fun v => meaning (sub v) (images v)) v input).symm

theorem subst_apply (phrase : Phrase source judgment) (safe : Safe phrase Measure.Set.univ)
    (sub : Substitution source target)
    (images : ∀ {ty : Ty} (v : Var source ty), Safe (sub v) Measure.Set.univ)
    (input : (environment target).Carrier) :
    meaning (phrase.subst sub) (Safe.subst _ _ images safe) input =
      meaning phrase safe (argumentMap sub images input) :=
  subst_at phrase safe sub images _ input _ (argumentMap_lookup sub images input)

theorem subst_lift_apply {bound : Ty} (phrase : Phrase (bound :: source) judgment)
    (safe : Safe phrase Measure.Set.univ) (sub : Substitution source target)
    (images : ∀ {ty : Ty} (v : Var source ty), Safe (sub v) Measure.Set.univ)
    (head : (space bound).Carrier) (input : (environment target).Carrier) :
    meaning (phrase.subst (Substitution.lift sub)) (Safe.subst _ _ (lift images) safe) (head, input) =
      meaning phrase safe (head, argumentMap sub images input) := by
  apply subst_at phrase safe _ (lift images)
  intro ty v
  cases v with
  | head => exact Safe.Values.var_apply .head (Safe.var _) (head, input)
  | tail v =>
    change meaning ((sub v).weaken bound)
      (Safe.rename (sub v) (Renaming.weaken bound) (images v)) (head, input) = _
    rw [weaken (sub v) (images v) _ head input]
    exact argumentMap_lookup sub images input v

/-- A renaming sends each variable to a variable. -/
theorem ofRenaming (rename : Renaming source target) :
    ∀ {ty : Ty} (boundVar : Var source ty),
      Safe (Substitution.ofRenaming rename boundVar) Measure.Set.univ :=
  fun boundVar => Safe.var (rename boundVar)

/-- A renaming's image means the renamed variable's value. -/
theorem ofRenaming_lookup (rename : Renaming source target) (input : (environment target).Carrier)
    {ty : Ty} (boundVar : Var source ty) :
    meaning (Substitution.ofRenaming rename boundVar) (ofRenaming rename boundVar) input =
      lookup (rename boundVar) input :=
  Safe.Values.var_apply (rename boundVar) _ input

/-- A pushed substitution reads the environment with the pushed image's value
in front, when the rest reads the rest. -/
theorem push_lookup {bound : Ty} {value : Val target bound}
    {substitution : Substitution source target} (valueSafe : Safe value Measure.Set.univ)
    (images : ∀ {ty : Ty} (boundVar : Var source ty),
      Safe (substitution boundVar) Measure.Set.univ)
    (input : (environment target).Carrier) (original : (environment source).Carrier)
    (argument : (space bound).Carrier)
    (agreement : ∀ {ty : Ty} (boundVar : Var source ty),
      meaning (substitution boundVar) (images boundVar) input = lookup boundVar original)
    (here : meaning value valueSafe input = argument) :
    ∀ {ty : Ty} (boundVar : Var (bound :: source) ty),
      meaning (Substitution.push substitution value boundVar)
          (Safe.Substitution.images_push valueSafe images boundVar) input =
        lookup boundVar ((argument, original) : (environment (bound :: source)).Carrier)
  | _, .head => here
  | _, .tail boundVar => agreement boundVar

/-- Two variables read from one pair: the second component innermost. -/
def pairRead {first second : Ty} :
    Substitution (second :: first :: context) (.product first second :: context)
  | _, .head => .projectSecond (.var .head)
  | _, .tail .head => .projectFirst (.var .head)
  | _, .tail (.tail boundVar) => .var (.tail boundVar)

theorem pairRead_safe {first second : Ty} :
    ∀ {entry : Ty} (boundVar : Var (second :: first :: context) entry),
      Safe (pairRead (context := context) boundVar) Measure.Set.univ
  | _, .head => Safe.projectSecond (Safe.var .head)
  | _, .tail .head => Safe.projectFirst (Safe.var .head)
  | _, .tail (.tail boundVar) => Safe.var (.tail boundVar)

theorem pairRead_lookup {first second : Ty} (input : (environment context).Carrier)
    (pair : (space (.product first second)).Carrier) :
    ∀ {entry : Ty} (boundVar : Var (second :: first :: context) entry),
      meaning (pairRead boundVar) (pairRead_safe boundVar)
          ((pair, input) : (environment (.product first second :: context)).Carrier) =
        lookup boundVar ((pair.2, pair.1, input) :
          (environment (second :: first :: context)).Carrier)
  | _, .head =>
      (Safe.Rules.projectSecond_apply
        (.var (.head : Var (.product first second :: context) (.product first second))) _
        (Safe.var _) (pair, input)).trans
          (congrArg Prod.snd (Safe.Values.var_apply
            (.head : Var (.product first second :: context) (.product first second))
            (Safe.var _) (pair, input)))
  | _, .tail .head =>
      (Safe.Rules.projectFirst_apply
        (.var (.head : Var (.product first second :: context) (.product first second))) _
        (Safe.var _) (pair, input)).trans
          (congrArg Prod.fst (Safe.Values.var_apply
            (.head : Var (.product first second :: context) (.product first second))
            (Safe.var _) (pair, input)))
  | _, .tail (.tail boundVar) => Safe.Values.var_apply (.tail boundVar) _ _

end RePPL.Ch.Meaning.Safe.Images
