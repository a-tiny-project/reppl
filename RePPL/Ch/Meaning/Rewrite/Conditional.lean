module

import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Fold.Lands
public import RePPL.Ch.Meaning.Rewrite.Discard
public import RePPL.Ch.Meaning.Safe.Conditional
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Rewrite

open Probability Syntax.Core Syntax.Type

variable {context : Ctx} {grade : Grade} {result : Ty} {test : Val context .bool}
  {source yes no : Code context grade result}

@[trust_claim] theorem LawRefines.guarded (fallback : LawRefines source no)
    (safe : Safe source Measure.Set.univ) (check : Safe test Measure.Set.univ)
    (fast : Safe yes Measure.Set.univ)
    (valid : ∀ input, Safe.Meaning.meaning test check input = true →
      Safe.Meaning.meaning yes fast input = Safe.Meaning.meaning source safe input) :
    LawRefines source (Code.ite test yes no) := by
  obtain ⟨slow, other⟩ := fallback.meaning safe
  apply LawRefines.of_meaning_eq safe (Safe.Conditional.code check fast slow)
  refine QuasiBorel.Hom.ext fun input => ?_
  rw [Safe.Conditional.code_apply check fast slow, other]
  cases h : Safe.Meaning.meaning test check input with
  | false => rfl
  | true => exact valid input h

@[trust_claim] theorem LawRefines.branch (left : LawRefines source yes) (right : LawRefines source no)
    (safe : Safe source Measure.Set.univ) (check : Safe test Measure.Set.univ) :
    LawRefines source (Code.ite test yes no) := by
  obtain ⟨fast, same⟩ := left.meaning safe
  exact right.guarded safe check fast fun input _ => congrArg (fun f => QuasiBorel.Hom.toFun f input) same

open Probability.QuasiBorel Syntax.Binding Safe.Meaning Space.Types
open Fold.Lands (Lands)

variable {decision : Code context .prob .bool}

def choose (decision : Code context .prob .bool) (yes no : Code context grade result) :
    Code context grade result :=
  ch% do
    let condition ← decision
    Code.ite condition yes no

@[trust_claim] theorem LawRefines.guardedM (fallback : LawRefines source no)
    (safe : Safe source Measure.Set.univ) (check : Safe decision Measure.Set.univ)
    (fast : Safe yes Measure.Set.univ)
    (valid : Lands (target := context) (ty := .bool)
      (fun input b => b = true → Safe.Meaning.meaning yes fast input = Safe.Meaning.meaning source safe input)
      decision check) :
    LawRefines source (choose decision yes no) := by
  obtain ⟨slow, other⟩ := fallback.meaning safe
  have takeFast := Safe.rename yes (Renaming.weaken .bool) fast
  have takeSlow := Safe.rename no (Renaming.weaken .bool) slow
  have keepSource := Safe.rename source (Renaming.weaken .bool) safe
  have branches := Safe.Conditional.code (Safe.var .head) takeFast takeSlow
  refine LawRefines.of_meaning_eq safe (Safe.bind check branches) ?_
  obtain ⟨_, discard⟩ := (probability_bind_weaken_lawRefines decision source check safe).meaning
    (Safe.bind check keepSource)
  rw [discard]
  apply Space.Laws.ext_embed grade
  intro input
  refine (bind_embed_everywhere _ _ (Safe.bind check branches) check branches input).trans ?_
  refine Eq.trans ?_ (bind_embed_everywhere _ _ (Safe.bind check keepSource) check keepSource input).symm
  refine valid input _ _ fun bit ok => ?_
  change Space.Monad.Laws.embed grade (space result) (Safe.Meaning.meaning _ branches (bit, input)) =
    Space.Monad.Laws.embed grade (space result) (Safe.Meaning.meaning _ keepSource (bit, input))
  erw [Safe.Conditional.code_apply (Safe.var _) takeFast takeSlow, Safe.Values.var_apply,
    weaken _ fast takeFast, weaken _ slow takeSlow, weaken _ safe keepSource, other]
  cases bit
  · rfl
  · exact congrArg _ (ok rfl)

@[trust_claim] theorem LawRefines.branchM (left : LawRefines source yes) (right : LawRefines source no)
    (safe : Safe source Measure.Set.univ) (check : Safe decision Measure.Set.univ) :
    LawRefines source (choose decision yes no) := by
  obtain ⟨fast, same⟩ := left.meaning safe
  exact right.guardedM safe check fast fun input =>
    SFinite.concentrated_of_forall _ fun _ _ => congrArg (fun f => Hom.toFun f input) same

end RePPL.Ch.Meaning.Rewrite
