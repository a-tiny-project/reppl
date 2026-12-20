module

public import RePPL.Inference.Marginal.Frame.RecHeld

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.Rec

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Memo.Recursive (Masked clamp)

variable {key result param rankTy : Ty} (B : RecFamily key result param rankTy)

def HoldsBelow (statistic : (space (RecStat key result param)).Carrier)
    (at_ : (space key).Carrier) : Prop :=
  ∀ other, (B.order.order Carrier.Base.base).lt
      (B.rank.evalV Carrier.Base.base (other, ()))
      (B.rank.evalV Carrier.Base.base (Space.Comparison.toAtomic B.keyed.firstOrder at_, ())) →
    ∃ value, Space.Comparison.toAtomic (.memo B.keyed (.sum .unit B.output))
      (clamp B.keyed statistic.1) other = Sum.inr value

noncomputable def prefixAnswer (statistic : (space (RecStat key result param)).Carrier)
    (at_ : (space key).Carrier) : (Space.Monad.laws .prob (space result)).Carrier :=
  Safe.Meaning.meaning B.body B.bodySafe
    (at_, Space.Comparison.ofAtomic (.memo B.keyed (.sum .unit B.output))
      (Measure.Kernel.Residual.lowerClamp (B.order.order Carrier.Base.base)
        (fun point => B.rank.evalV Carrier.Base.base (point, ()))
        (B.rank.evalV Carrier.Base.base (Space.Comparison.toAtomic B.keyed.firstOrder at_, ()))
        (Space.Comparison.toAtomic (.memo B.keyed (.sum .unit B.output))
          (clamp B.keyed statistic.1))), statistic.2, ())

theorem body_eq_prefixAnswer (statistic : (space (RecStat key result param)).Carrier)
    (at_ : (space key).Carrier) (held : HoldsBelow B statistic at_)
    (table : key.denote Carrier.Base.base → result.denote Carrier.Base.base)
    (agrees : Measure.Kernel.Residual.Agrees
      (Space.Comparison.toAtomic (.memo B.keyed (.sum .unit B.output))
        (clamp B.keyed statistic.1)) table) :
    Safe.Meaning.meaning B.body B.bodySafe
      (at_, Space.Comparison.ofAtomic (.memo B.keyed (.sum .unit B.output))
        (Measure.Kernel.lowerTable (B.order.order Carrier.Base.base)
          (fun point => B.rank.evalV Carrier.Base.base (point, ()))
          (B.rank.evalV Carrier.Base.base (Space.Comparison.toAtomic B.keyed.firstOrder at_, ()))
          table), statistic.2, ()) = prefixAnswer B statistic at_ := by
  rw [Measure.Kernel.Residual.lowerTable_agrees _ _ agrees held]
  rfl

theorem answers_of_holdsBelow {Δ L : Ctx} {param' : Ty}
    (place : Val Δ param') (statistic : Val (param' :: L) (RecStat key result param))
    (at_ : Val (param' :: L) key) (statisticSafe : Safe statistic Measure.Set.univ)
    (atSafe : Safe at_ Measure.Set.univ)
    (held : ∀ (placeSafe : Safe place Measure.Set.univ)
      (residual : (environment Δ).Carrier) (latent : (environment L).Carrier),
      HoldsBelow B
        (Safe.Meaning.meaning statistic statisticSafe
          (Safe.Meaning.meaning place placeSafe residual, latent))
        (Safe.Meaning.meaning at_ atSafe
          (Safe.Meaning.meaning place placeSafe residual, latent))) :
    Answers B place statistic at_ (fun point => prefixAnswer B
      (Safe.Meaning.meaning statistic statisticSafe point)
      (Safe.Meaning.meaning at_ atSafe point)) := by
  intro placeSafe statisticSafe' atSafe' residual latent table agrees
  exact body_eq_prefixAnswer B _ _ (held placeSafe residual latent) table agrees

end RePPL.Inference.Marginal.Frame.Rec
