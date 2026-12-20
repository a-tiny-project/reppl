module

public import Probability.Real.Extended.Within
public import Probability.Measure.Kernel.Measurable
public import Probability.Measure.Integral.Lebesgue.Extensionality
public import Probability.Measure.Integral.Lebesgue.AlmostEverywhere
public import Probability.Measure.Integral.Lebesgue.Transport
public import Probability.Measure.Integral.Density.Change
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure

open Probability.Real (ENNReal)

universe u v

variable {α : Type u} {β : Type v} {X : Space α} {Y : Space β}

abbrev TestBound (μ ν : Measure X) (f : α → ENNReal) (error : ENNReal) : Prop :=
  ENNReal.Within (lintegral μ f) (lintegral ν f) error

noncomputable def Kernel.expectation (K : Kernel X Y) (f : β → ENNReal) (x : α) :=
  lintegral (K x) f

namespace TestBound

variable {μ ν : Measure X} {f g : α → ENNReal} {ε δ : ENNReal}

@[trust_claim] theorem exact_iff :
    (∀ t, ENNRealMeasurable X t → TestBound μ ν t ENNReal.zero) ↔ μ = ν := by
  rw [Measure.eq_iff_lintegral]
  exact forall_congr' fun _ => forall_congr' fun _ => ENNReal.Within.zero_iff

@[trust_claim] theorem integrate {e : α → ENNReal} (μ : Measure X)
    (mf : ENNRealMeasurable X f) (mg : ENNRealMeasurable X g) (me : ENNRealMeasurable X e)
    (bound : μ.AE fun x => ENNReal.Within (f x) (g x) (e x)) :
    ENNReal.Within (lintegral μ f) (lintegral μ g) (lintegral μ e) := by
  constructor
  · rw [← lintegral_add μ me mg]
    exact lintegral_mono_ae (bound.mono fun _ h => h.left)
  · rw [← lintegral_add μ me mf]
    exact lintegral_mono_ae (bound.mono fun _ h => h.right)

@[trust_claim] theorem bind {K L : Kernel X Y} {t : β → ENNReal} {e : α → ENNReal}
    (mt : ENNRealMeasurable Y t) (me : ENNRealMeasurable X e)
    (initial : TestBound μ ν (K.expectation t) ε)
    (step : ν.AE fun x => TestBound (K x) (L x) t (e x)) :
    TestBound (μ.bind K) (ν.bind L) t (ENNReal.add ε (lintegral ν e)) := by
  unfold TestBound
  rw [Measure.lintegral_bind _ _ mt, Measure.lintegral_bind _ _ mt]
  exact initial.trans (integrate ν (K.lintegral_measurable mt) (L.lintegral_measurable mt) me step)

@[trust_claim] theorem bind_same {K : Kernel X Y} {t : β → ENNReal}
    (mt : ENNRealMeasurable Y t) :
    TestBound (μ.bind K) (ν.bind K) t ε ↔ TestBound μ ν (K.expectation t) ε := by
  unfold TestBound
  rw [Measure.lintegral_bind _ _ mt, Measure.lintegral_bind _ _ mt]
  rfl

@[trust_claim] theorem map {k : α → β} (mk : MeasurableMap X Y k) {t : β → ENNReal}
    (mt : ENNRealMeasurable Y t) :
    TestBound (μ.map k mk) (ν.map k mk) t ε ↔ TestBound μ ν (fun x => t (k x)) ε := by
  unfold TestBound
  rw [lintegral_map _ _ _ mt, lintegral_map _ _ _ mt]

@[trust_claim] theorem score (mg : ENNRealMeasurable X g) (mf : ENNRealMeasurable X f) :
    TestBound (μ.withDensity g) (ν.withDensity g) f ε ↔
      TestBound μ ν (fun x => ENNReal.mul (g x) (f x)) ε := by
  unfold TestBound
  rw [lintegral_withDensity _ mg mf, lintegral_withDensity _ mg mf]

@[trust_claim] theorem evidence :
    ENNReal.Within (μ.withDensity g Set.univ) (ν.withDensity g Set.univ) ε ↔
      TestBound μ ν g ε := by
  rw [Measure.withDensity_apply _ _ X.univ, Measure.withDensity_apply _ _ X.univ,
    Measure.restrict_univ, Measure.restrict_univ]

@[trust_claim] theorem add (mf : ENNRealMeasurable X f) (mg : ENNRealMeasurable X g)
    (left : TestBound μ ν f ε) (right : TestBound μ ν g δ) :
    TestBound μ ν (fun x => ENNReal.add (f x) (g x)) (ENNReal.add ε δ) := by
  unfold TestBound
  rw [lintegral_add _ mf mg, lintegral_add _ mf mg]
  exact left.plus right

@[trust_claim] theorem smul (k : ENNReal) (mf : ENNRealMeasurable X f)
    (h : TestBound μ ν f ε) :
    TestBound μ ν (fun x => ENNReal.mul k (f x)) (ENNReal.mul k ε) := by
  unfold TestBound
  rw [lintegral_smul _ _ mf, lintegral_smul _ _ mf]
  exact h.scale k

end TestBound

end Probability.Measure
