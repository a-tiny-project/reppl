module

public import RePPL.Ch.Meaning.Fold.All
import RePPL.Ch.Surface
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Data.IndexTensor

open Probability Syntax.Core Syntax.Type Syntax.Binding Meaning
open Meaning.Safe.Meaning Meaning.Safe.Values Meaning.Safe.Rules

variable {context : Ctx} {lanes keys : Shape} (xs : Val context (.tensor lanes (.index keys)))
  (i : Shape.Index lanes)

def get : Val context (.index keys) := ch% xs[(i : Fin lanes)]

def agrees : Val (.index lanes :: context) .bool := ch% lane ⊢ xs[lane] == get xs i

def constant : Code context .prob .bool := Fold.All.check (agrees xs i)

variable {xs} (safe : Safe xs Measure.Set.univ)

include safe

theorem get_safe : Safe (get xs i) Measure.Set.univ := Safe.tensorIndex safe (Safe.literal _ _)

theorem agrees_safe : Safe (agrees xs i) Measure.Set.univ :=
  Safe.indexEq (Safe.tensorIndex (Safe.rename _ _ safe) (Safe.var _))
    (Safe.rename _ _ (get_safe i safe))

theorem constant_safe : Safe (constant xs i) Measure.Set.univ := Fold.All.check_safe (agrees_safe i safe)

theorem get_apply (input : (Meaning.Space.Types.environment context).Carrier) :
    meaning (get xs i) (get_safe i safe) input = meaning xs safe input i := by
  erw [tensorIndex_apply xs _ _ safe (Safe.literal (.index lanes) i), literal_apply]
  rfl

theorem agrees_iff (input : (Meaning.Space.Types.environment context).Carrier) (j : Shape.Index lanes) :
    meaning (agrees xs i) (agrees_safe i safe) (j, input) = true ↔
      meaning xs safe input j = meaning xs safe input i := by
  have tensor := Safe.rename xs (Renaming.weaken (.index lanes)) safe
  have pivot := Safe.rename _ (Renaming.weaken (.index lanes)) (get_safe i safe)
  erw [indexEq_apply _ _ _ (Safe.tensorIndex tensor (Safe.var _)) pivot,
    tensorIndex_apply _ _ _ tensor (Safe.var _), weaken _ safe tensor, weaken _ (get_safe i safe) pivot,
    get_apply i safe, var_apply]
  exact Shape.indexEqual_iff

@[trust_claim] theorem constant_iff :
    Fold.Lands.Lands (target := context) (ty := .bool)
      (fun input b => b = true ↔ ∀ j, meaning xs safe input j = meaning xs safe input i)
      (constant xs i) (constant_safe i safe) := by
  refine Fold.Lands.lands_mono (Fold.All.check_iff (agrees_safe i safe)) fun input _ held => ?_
  exact held.trans (forall_congr' (agrees_iff i safe input))

end RePPL.Ch.Data.IndexTensor
