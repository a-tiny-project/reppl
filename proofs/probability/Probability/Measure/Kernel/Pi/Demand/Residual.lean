module

public import Probability.Measure.Kernel.Pi.Demand
public import Probability.Measure.Kernel.Pi.Residual

set_option autoImplicit false

namespace Probability.Measure.Kernel.Demand
public section

open Probability.Real Probability.Measure.Real

universe a b c d

variable {Input : Type a} {Key : Type b} {Value : Type c} {Rank : Type d}
  {source : Space Input} {keySpace : Space Key} {target : Space Value}

@[expose] def Cache.clamp [DecidableEq Key] (cache : Cache Key Value) : Masked Key Value :=
  fun key => match cache.lookup key with
    | none => Sum.inl ()
    | some value => Sum.inr value

namespace Runnable

variable {order : WellOrder Rank} {rank : Key → Rank}
  {body : Kernel (RecSource keySpace source target) target}
  {selection : Randomizer body} {input : Input}

theorem residual_clamp [DecidableEq Key] (runnable : Runnable order rank selection input)
    (keyed : Residual.Keyed keySpace) (cache : Cache Key Value) :
    runnable.residual keyed.encode cache = Residual.residual order rank keyed selection (input, cache.clamp) := by
  rw [residual, Residual.residual, piRec_apply]
  congr 1
  funext seeds
  apply complete_unique
  intro key
  rw [recTable_unfold]
  dsimp only [Residual.clampedSelection, Residual.clampedFunction, Cache.clamp]
  cases found : cache.lookup key with
  | some value => rfl
  | none => exact (runnable.realizes key _ _).symm

theorem demand_forces [DecidableEq Key] (runnable : Runnable order rank selection input)
    (keyed : Residual.Keyed keySpace) (key : Key) (cache : Cache Key Value)
    (test : (Key → Value) → ENNReal)
    (measurable : ENNRealMeasurable (Space.pi fun _ : Key => target) test) :
    (program (fun first second => order.lt (rank first) (rank second))
      (InvImage.wf rank order.wf) runnable.reader key cache).expect (fun _ => uniform01)
        (fun result => lintegral (Residual.residual order rank keyed selection (input, result.2.clamp)) test) =
      lintegral (Residual.residual order rank keyed selection (input, cache.clamp)) test := by
  simp only [← runnable.residual_clamp keyed]
  rw [← Reader.bind_ret (program _ _ _ _ _)]
  exact runnable.lazy_complete_from keyed.encode keyed.injective (.ask key .ret) cache
    (fun _ => test) (fun _ => measurable) measurable

end Runnable

end
end Probability.Measure.Kernel.Demand
