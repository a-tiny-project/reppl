module
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Syntax.Binding.Call

public import RePPL.Ch.Meaning.Safe.Tactic
public import RePPL.Ch.Syntax.Type.WalkSimp

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.Reading

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Probability

theorem weaken_subst_single {context : Ctx} {judgment : Judgment} {bound : Ty}
    (phrase : Phrase context judgment) (value : Val context bound) :
    (phrase.weaken bound).subst (Substitution.single value) = phrase := by
  rw [Phrase.weaken, Phrase.subst_rename]
  apply Eq.trans (b := phrase.subst Substitution.id)
  · exact congrArg (fun (images : Substitution context context) => phrase.subst images) (funext fun _ => funext fun _ => rfl)
  · exact phrase.subst_id

section Tactics

syntax "var_cases " term " using " tacticSeq : tactic

macro_rules
  | `(tactic| var_cases $v using $t) => `(tactic| first
      | (cases $v:term with
          | head => $t
          | tail rest => var_cases rest using $t)
      | exact nomatch $v)

macro "images_safe" : tactic => `(tactic| focus
  intro _ boundVar
  var_cases boundVar using safe)

macro "read_meaning" : tactic => `(tactic| (
  try simp only [Phrase.call, Assignment.substitution, Assignment.get, Substitution.comp,
    Substitution.lift, phrase_walk, Substitution.single,
    RePPL.Ch.Meaning.Safe.Reading.weaken_subst_single, Ch.Meaning.Safe.Values.var_apply]
  try simp (disch := safe) only [Phrase.call, Assignment.substitution, Assignment.get,
    Substitution.comp, Substitution.lift, phrase_walk, Substitution.single,
    RePPL.Ch.Meaning.Safe.Reading.weaken_subst_single,
    Ch.Meaning.Safe.Values.var_apply, meaning_simps]
  try rfl))

macro "meaning_goals" : tactic => `(tactic| (
  all_goals first
    | images_safe
    | safe
    | read_meaning))

@[meaning_simps] theorem rat_one :
    Carrier.Base.base.rat 1 = Probability.Real.Construction.Dedekind.one :=
  Probability.Real.Construction.Dedekind.ofRat_one

end Tactics

end RePPL.Ch.Meaning.Safe.Reading
