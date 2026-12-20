module

import RePPL.Ch.Surface
public import RePPL.Ch.Data.IndexTensor
public import RePPL.Ch.Meaning.Fold.TabulateM
public import RePPL.Ch.Meaning.Memo.Coordinate
public import RePPL.Ch.Meaning.Rewrite.Conditional
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo.Gather

open Probability Probability.QuasiBorel Syntax.Core Syntax.Type Syntax.Binding
open Space.Types Safe.Meaning Safe.Rules Safe.Values Data.IndexTensor

variable {context : Ctx} {lanes keys : Shape} {value : Ty}
  (xs : Val context (.tensor lanes (.index keys))) (i : Shape.Index lanes)
  (body : Code (.index keys :: context) .prob value)

def entry (value : Ty) : Val (.index lanes :: .arrow (.index keys) value :: context) value :=
  ch% cache, lane ⊢ cache xs[lane]

def entries (value : Ty) : Val (.arrow (.index keys) value :: context) (.tensor lanes value) :=
  ch% ⟨lane ↦ entry xs value⟩

def source : Code context .prob (.tensor lanes value) :=
  ch% do
    let cache ← mem (.index keys) fun key => body
    return entries xs value

def broadcast : Val (value :: context) (.tensor lanes value) := ch% shared ⊢ ⟨lane ↦ shared⟩

def once : Code context .prob (.tensor lanes value) :=
  let draw : Code context .prob value :=
    ch% do
      let key := get xs i
      body
  ch% do
    let shared ← draw
    return broadcast

variable {xs body} (safe : Safe xs Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)

theorem broadcast_safe : Safe (broadcast (value := value) (context := context) (lanes := lanes)) Measure.Set.univ :=
  Safe.tabulate (Safe.var _)

include safe

theorem entry_safe (value : Ty) : Safe (entry xs value) Measure.Set.univ :=
  Safe.app (Safe.var _) (Safe.tensorIndex (Safe.rename _ _ safe) (Safe.var _))

theorem entries_safe (value : Ty) : Safe (entries xs value) Measure.Set.univ :=
  Safe.tabulate (entry_safe safe value)

theorem sequential : Rewrite.LawRefines (source xs body)
    (.bind (.mem (.index keys) body) (Surface.Derived.TabulateM.seeded (grade := .prob) (entry xs value) i)) :=
  Rewrite.bind_congr_lawRefines (.mem (.index keys) body)
    (Fold.TabulateM.ret_tabulate_lawRefines (entry xs value) (entry_safe safe value) i)

theorem entries_apply (input : (environment context).Carrier) (table : (space (.arrow (.index keys) value)).Carrier)
    (j : Shape.Index lanes) :
    meaning (entries xs value) (entries_safe safe value) (table, input) j =
      table (meaning xs safe input j) := by
  have moved := Safe.rename xs
    (Renaming.skip (.index lanes) (Renaming.weaken (.arrow (.index keys) value))) safe
  have arg := Safe.tensorIndex moved (Safe.var .head)
  unfold entries entry
  erw [tabulate_apply _ _ (Safe.app (Safe.var _) arg), app_apply _ _ _ (Safe.var _) arg,
    tensorIndex_apply _ _ _ moved (Safe.var _), var_apply, var_apply,
    rename_at xs safe _ moved _ input fun _ => rfl]
  rfl

include bodySafe

theorem source_safe (order : Syntax.FirstOrder value) : Safe (source xs body) Measure.Set.univ :=
  Safe.bind (Safe.mem_firstOrder (.index keys) bodySafe order) (Safe.ret (entries_safe safe value))

theorem once_safe : Safe (once xs i body) Measure.Set.univ :=
  Safe.bind (Safe.bind (Safe.ret (get_safe i safe)) bodySafe) (Safe.ret broadcast_safe)

@[trust_claim] theorem specialize (order : Syntax.FirstOrder value)
    {other : Code context .prob (.tensor lanes value)} (fallback : Rewrite.LawRefines (source xs body) other) :
    Rewrite.LawRefines (source xs body) (Rewrite.choose (constant xs i) (once xs i body) other) := by
  refine fallback.guardedM (source_safe safe bodySafe order) (constant_safe i safe) (once_safe i safe bodySafe) ?_
  refine Fold.Lands.lands_mono (constant_iff i safe) ?_
  intro input bit test agree
  have same := test.mp agree
  apply bind_single_key (.index keys) order bodySafe (Safe.ret (entries_safe safe value))
    (Safe.bind (Safe.ret (get_safe i safe)) bodySafe) (Safe.ret broadcast_safe) input (meaning xs safe input i)
  · rw [Safe.Equations.bind_ret_apply _ _ _ (get_safe i safe) bodySafe, get_apply]
  · intro table
    rw [ret_everywhere_of _ _ broadcast_safe, ret_everywhere_of _ _ (entries_safe safe value)]
    refine congrArg (Space.Monad.Laws.unit .prob _) (Hom.ext fun j => ?_)
    erw [entries_apply safe, same j, tabulate_apply _ _ (Safe.var _), var_apply]
    rfl

end RePPL.Ch.Meaning.Memo.Gather
