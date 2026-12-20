module

public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Meaning.Safe.FirstOrder
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.Values

open Probability Probability.QuasiBorel

variable {context : Syntax.Core.Ctx} {key result rankTy : Syntax.Type.Ty}

/-- A recursive memo binder everywhere uses its body's global meaning. -/
@[trust_claim] theorem memRec_apply (keyed : Syntax.Core.Key key)
    (output : Syntax.FirstOrder result) (order : Syntax.Core.RankType rankTy)
    (rank : Syntax.Core.Val [key] rankTy)
    (body : Syntax.Core.Code (key :: .arrow key (.sum .unit result) :: context) .prob result)
    (safe : Safe (.memRec keyed order rank body) Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (.memRec keyed order rank body) safe input =
      Space.RecursiveMemo.value keyed output (order.order Carrier.Base.base)
        (fun key => rank.evalV Carrier.Base.base (key, ()))
        (Meaning.meaning body bodySafe) input := by
  erw [Meaning.meaning_apply, memRecOn_apply]
  apply Space.RecursiveMemo.value_congr_at
  intro point lower
  rw [Meaning.meaning_apply]
  exact meaningOn_coherent body _ bodySafe _ _

/-- A body that ignores its handle has exactly the ordinary memo law, at any rank. -/
@[trust_claim] theorem memRec_eq_mem_of_ignores (keyed : Syntax.Core.Key key)
    (output : Syntax.FirstOrder result) (order : Syntax.Core.RankType rankTy)
    (rank : Syntax.Core.Val [key] rankTy)
    (body : Syntax.Core.Code (key :: .arrow key (.sum .unit result) :: context) .prob result)
    (plain : Syntax.Core.Code (key :: context) .prob result)
    (safe : Safe (.memRec keyed order rank body) Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (plainSafe : Safe plain Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier)
    (ignores : ∀ key lower,
      Meaning.meaning body bodySafe (key, lower, input) = Meaning.meaning plain plainSafe (key, input)) :
    Meaning.meaning (.memRec keyed order rank body) safe input =
      Meaning.meaning (.mem keyed plain) (Safe.mem_firstOrder keyed plainSafe output) input := by
  rw [memRec_apply keyed output order rank body safe bodySafe,
    mem_firstOrder keyed plain plainSafe output]
  exact Space.RecursiveMemo.value_eq_memValue keyed output _ _ _ _ input ignores

/-- Inserting an unused handle into an ordinary memo body preserves its law. -/
@[trust_claim] theorem memRec_weaken_eq_mem (keyed : Syntax.Core.Key key)
    (output : Syntax.FirstOrder result) (order : Syntax.Core.RankType rankTy)
    (rank : Syntax.Core.Val [key] rankTy) (rankPure : Syntax.Core.Pure rank)
    (plain : Syntax.Core.Code (key :: context) .prob result)
    (plainSafe : Safe plain Measure.Set.univ) (input : (Space.Types.environment context).Carrier) :
    let rename : Syntax.Binding.Renaming (key :: context)
        (key :: .arrow key (.sum .unit result) :: context) := Syntax.Binding.Renaming.lift
      (Syntax.Binding.Renaming.weaken (.arrow key (.sum .unit result)))
    let body := plain.rename rename
    let bodySafe := Safe.rename plain rename plainSafe
    Meaning.meaning (.memRec keyed order rank body)
      (memRecOn keyed order rankPure output
        (safe_restrict body (fun _ _ => trivial) bodySafe)) input =
      Meaning.meaning (.mem keyed plain) (Safe.mem_firstOrder keyed plainSafe output) input := by
  dsimp only
  apply memRec_eq_mem_of_ignores keyed output order rank _ plain _
    (Safe.rename plain _ plainSafe) plainSafe input
  intro point lower
  apply Meaning.rename_at plain plainSafe
  intro ty boundVar
  cases boundVar <;> rfl

end RePPL.Ch.Meaning.Safe.Values
