module

import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Meaning.Safe.Rules
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.List

open Probability RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Meaning.Space.Types
open RePPL.Ch.Meaning.Safe.Meaning (meaning)

variable {context : Ctx} {element result : Ty}

/-- A list fold can be read by length when its initial value starts a sequence
and every element advances the sequence by one step. -/
@[trust_claim] theorem repeat_apply {body : Val (result :: element :: context) result}
    {start : Val context result} {xs : Val context (.list element)}
    (bodySafe : Safe body Measure.Set.univ) (startSafe : Safe start Measure.Set.univ)
    (xsSafe : Safe xs Measure.Set.univ) (input : (environment context).Carrier)
    (sequence : Nat → (space result).Carrier) (initial : meaning start startSafe input = sequence 0)
    (step : ∀ e n, meaning body bodySafe (sequence n, e, input) = sequence (n + 1)) :
    meaning (.listFold (.lam (.lam body)) start xs)
      (Safe.listFold (Safe.lam (Safe.lam bodySafe)) startSafe xsSafe) input =
        sequence (FirstOrder.List.decode (meaning xs xsSafe input)).length := by
  rw [Values.listFold_apply _ _ _ _ (Safe.lam (Safe.lam bodySafe)) startSafe xsSafe, initial]
  generalize FirstOrder.List.decode (meaning xs xsSafe input) = items
  induction items with
  | nil => rfl
  | cons e items ih =>
    rw [_root_.List.foldr_cons, ih, Values.lam_apply _ _ (Safe.lam bodySafe),
      Values.lam_apply _ _ bodySafe, step]
    rfl

@[reducible] def lengthCode (xs : Val context (.list element)) : Val context .nat := ch% xs.length

@[trust_claim] theorem length_safe {xs : Val context (.list element)} (xsSafe : Safe xs Measure.Set.univ) :
    Safe (lengthCode xs) Measure.Set.univ :=
  Safe.listFold (Safe.lam (Safe.lam (Safe.binary _ (Safe.var _) (Safe.nat 1)))) (Safe.nat 0) xsSafe

@[trust_claim] theorem length_apply (xs : Val context (.list element))
    (xsSafe : Safe xs Measure.Set.univ) (input : (environment context).Carrier) :
    meaning (lengthCode xs) (length_safe xsSafe) input =
      (FirstOrder.List.decode (meaning xs xsSafe input)).length := by
  refine repeat_apply (body := .binary .natAdd (.var .head) (.nat 1))
    (Safe.binary _ (Safe.var _) (Safe.nat 1)) (Safe.nat 0) xsSafe input (fun n => n)
    (Rules.nat_apply _ _ _) ?_
  intro e n
  rw [Values.binary_apply _ _ _ _ (Safe.var _) (Safe.nat 1), Values.var_apply, Rules.nat_apply]
  rfl

end RePPL.Ch.Meaning.Safe.List
