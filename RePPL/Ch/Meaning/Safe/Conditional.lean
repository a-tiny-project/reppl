module

public import RePPL.Ch.Meaning.Safe.Rules
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Surface.Derived.Bool
meta import Trust.Claim

public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.Conditional

open Probability Syntax.Core Syntax.Type Syntax.Binding Space.Types Safe.Meaning

variable {context : Ctx} {grade : Grade} {result : Ty} {test : Val context .bool}

section Branches

variable {yes no : Code (.unit :: context) grade result}

theorem branches (check : Safe test Measure.Set.univ)
    (first : Safe yes Measure.Set.univ) (second : Safe no Measure.Set.univ) :
    Safe (Phrase.sumCases (.ite test (.inl .unit) (.inr .unit)) yes no) Measure.Set.univ :=
  Safe.sumCases (Safe.ite check (Safe.inl Safe.unit) (Safe.inr Safe.unit))
    (Safe.safe_restrict _ (fun _ _ => trivial) first) (Safe.safe_restrict _ (fun _ _ => trivial) second)

theorem branches_apply (check : Safe test Measure.Set.univ)
    (first : Safe yes Measure.Set.univ) (second : Safe no Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning _ (branches check first second) input =
      cond (meaning test check input) (meaning yes first ((), input)) (meaning no second ((), input)) := by
  have tag := Safe.ite check (Safe.inl (right := .unit) Safe.unit) (Safe.inr (left := .unit) Safe.unit)
  rw [sumCases_everywhere _ _ _ _ tag first second, Space.Operations.sumCases_apply,
    Values.ite_apply _ _ _ tag check (Safe.inl Safe.unit) (Safe.inr Safe.unit)]
  cases meaning test check input
  · simp only [Bool.cond_false]
    rw [Rules.inr_apply _ _ Safe.unit input, Rules.unit_apply]
  · simp only [Bool.cond_true]
    rw [Rules.inl_apply _ _ Safe.unit input, Rules.unit_apply]

end Branches

variable {yes no : Code context grade result}

@[trust_claim] theorem code (check : Safe test Measure.Set.univ)
    (first : Safe yes Measure.Set.univ) (second : Safe no Measure.Set.univ) :
    Safe (Code.ite test yes no) Measure.Set.univ :=
  branches check (Safe.rename yes (Renaming.weaken .unit) first) (Safe.rename no (Renaming.weaken .unit) second)

@[trust_claim] theorem code_apply (check : Safe test Measure.Set.univ)
    (first : Safe yes Measure.Set.univ) (second : Safe no Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (Code.ite test yes no) (code check first second) input =
      cond (meaning test check input) (meaning yes first input) (meaning no second input) := by
  refine (branches_apply check (Safe.rename yes (Renaming.weaken .unit) first)
    (Safe.rename no (Renaming.weaken .unit) second) input).trans ?_
  cases meaning test check input
  · exact weaken (bound := .unit) no second (Safe.rename no _ second) () input
  · exact weaken (bound := .unit) yes first (Safe.rename yes _ first) () input

end RePPL.Ch.Meaning.Safe.Conditional
