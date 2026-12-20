module

public import Probability.Measure.TestBound
public import Probability.Measure.TotalVariation
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure.TestBound

open Probability.Real (ENNReal)

universe u v

variable {α : Type u} {β : Type v} {X : Space α} {Y : Space β}

@[trust_claim] theorem of_totalVariation (μ ν : Giry.Law X) {f : α → ENNReal}
    (mf : ENNRealMeasurable X f) {cap : ENNReal} (bounded : ∀ x, ENNReal.le (f x) cap) :
    TestBound μ.val ν.val f (ENNReal.mul cap (μ.totalVariation ν)) := by
  constructor
  · exact ENNReal.sub_le_iff_le_add.mp (μ.lintegral_sub_le_scaled_totalVariation ν mf cap bounded)
  · rw [Giry.Law.totalVariation_symm]
    exact ENNReal.sub_le_iff_le_add.mp (ν.lintegral_sub_le_scaled_totalVariation μ mf cap bounded)

@[trust_claim] theorem coupling (joint : Measure X) {left right : α → β}
    (ml : MeasurableMap X Y left) (mr : MeasurableMap X Y right)
    {f : β → ENNReal} (mf : ENNRealMeasurable Y f) {cost : α → ENNReal}
    (mc : ENNRealMeasurable X cost)
    (controls : joint.AE fun x => ENNReal.Within (f (left x)) (f (right x)) (cost x)) :
    TestBound (joint.map left ml) (joint.map right mr) f (lintegral joint cost) := by
  unfold TestBound
  rw [lintegral_map _ _ _ mf, lintegral_map _ _ _ mf]
  exact integrate joint (mf.comp ml) (mf.comp mr) mc controls

@[trust_claim] theorem score_approx {μ ν : Measure X} {f g h error : α → ENNReal}
    {ε : ENNReal} (mf : ENNRealMeasurable X f) (mg : ENNRealMeasurable X g)
    (mh : ENNRealMeasurable X h) (me : ENNRealMeasurable X error)
    (prior : TestBound μ ν (fun x => ENNReal.mul (g x) (f x)) ε)
    (likelihood : ν.AE fun x => ENNReal.Within (g x) (h x) (error x)) :
    TestBound (μ.withDensity g) (ν.withDensity h) f
      (ENNReal.add ε (lintegral ν fun x => ENNReal.mul (error x) (f x))) := by
  unfold TestBound
  rw [lintegral_withDensity _ mg mf, lintegral_withDensity _ mh mf]
  apply prior.trans
  apply integrate ν (mg.mul mf) (mh.mul mf) (me.mul mf)
  refine likelihood.mono fun x point => ?_
  simpa only [ENNReal.mul_comm (f x)] using point.scale (f x)

end Probability.Measure.TestBound
