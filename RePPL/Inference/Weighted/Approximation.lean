module

public import RePPL.Inference.Core.Via
public import RePPL.Inference.Weighted.Request
public import Probability.Measure.TestBound
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Weighted

open Probability Probability.QuasiBorel Probability.Real
open Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning.Space.Types
open Core.Law

variable {M : Type} {context : Ctx} {X : QSpace} {result : Ty}
  {encode : Hom X (environment context)}

@[trust_claim] theorem via_readback {Y : QSpace} (encode : Hom X (environment context))
    (R : M → LawFamily X Y → Prop) (r : Core.Request (LawFamily (environment context) Y))
    (μ : M) (w : Core.Request.Wit r) (read : LawFamily (environment context) Y)
    (rule : ∀ ν, Core.Request.Sat r ν w ↔ ∀ x, read (encode x) = ν (encode x)) :
    Core.Request.Sat (Core.Request.via (fun a ν => R a (Hom.comp ν encode)) r) μ w ↔
      R μ (Hom.comp read encode) := by
  constructor
  · rintro ⟨ν, bound, sat⟩
    have same : Hom.comp read encode = Hom.comp ν encode := Hom.ext ((rule ν).mp sat)
    exact same.symm ▸ bound
  · exact fun bound => ⟨read, bound, (rule read).mpr fun _ => rfl⟩

@[trust_claim] theorem via_weightedSamplerAt (encode : Hom X (environment context))
    (result : Ty) (R : M → LawFamily X (space result) → Prop) (μ : M)
    (sampler : LawFamily (environment context) (SFinite.Lane (space result))) :
    Core.Request.Sat
      (Core.Request.via (fun a ν => R a (Hom.comp ν encode)) (Exact.Law.weightedSamplerAt encode result))
      μ sampler ↔
    R μ (Hom.comp (Hom.comp (SFinite.extend (SFinite.weightedLane (space result))) sampler) encode) :=
  via_readback encode R (Exact.Law.weightedSamplerAt encode result) μ sampler _
    (fun _ => Iff.rfl)

@[trust_claim] theorem via_integral {R : M → LawFamily (environment context) (space result) → Prop}
    {μ : M} {sampler : LawFamily (environment context) (SFinite.Lane (space result))}
    (sat : Core.Request.Sat
      (Core.Request.via R (Exact.Law.weightedSamplerAt encode result)) μ sampler)
    (x : X.Carrier) {f : (space result).Carrier → ENNReal}
    (measurable : Measure.ENNRealMeasurable (space result).toMeasurable f)
    {value error : ENNReal}
    (bound : ∀ ν, R μ ν → ENNReal.Within value (Measure.lintegral (ν (encode x)).val f) error) :
    ENNReal.Within value
      (Measure.lintegral (sampler (encode x)).val fun lane =>
        ENNReal.mul (ENNReal.finite lane.2) (f lane.1)) error := by
  obtain ⟨ν, related, weighted⟩ := sat
  rw [← Ch.Meaning.Square.lintegral_bind_weightedLane _ measurable, weighted x]
  exact bound ν related

def testsAt (encode : Hom X (environment context)) (result : Ty)
    (select : X.Carrier → ((space result).Carrier → ENNReal) → ENNReal → Prop)
    (μ ν : LawFamily (environment context) (space result)) : Prop :=
  ∀ x f ε, Measure.ENNRealMeasurable (space result).toMeasurable f → select x f ε →
    Measure.TestBound (μ (encode x)).val (ν (encode x)).val f ε

@[trust_claim] theorem testsAt_comp {first second combined :
      X.Carrier → ((space result).Carrier → ENNReal) → ENNReal → Prop}
    (split : ∀ x f ε, Measure.ENNRealMeasurable (space result).toMeasurable f →
      combined x f ε → ∃ a b, first x f a ∧ second x f b ∧ ENNReal.le (ENNReal.add a b) ε)
    {μ ν : LawFamily (environment context) (space result)}
    (related : Core.Guarantee.comp (testsAt encode result first) (testsAt encode result second) μ ν) :
    testsAt encode result combined μ ν := by
  obtain ⟨middle, left, right⟩ := related
  intro x f ε mf selected
  obtain ⟨a, b, one, two, fits⟩ := split x f ε mf selected
  exact ((left x f a mf one).trans (right x f b mf two)).mono fits

@[trust_claim] theorem via_testsAt (encode : Hom X (environment context)) (result : Ty)
    (select : X.Carrier → ((space result).Carrier → ENNReal) → ENNReal → Prop)
    (μ : LawFamily (environment context) (space result))
    (sampler : LawFamily (environment context) (SFinite.Lane (space result))) :
    Core.Request.Sat (Core.Request.via (testsAt encode result select)
      (Exact.Law.weightedSamplerAt encode result)) μ sampler ↔
    ∀ x f ε, Measure.ENNRealMeasurable (space result).toMeasurable f → select x f ε →
      ENNReal.Within (Measure.lintegral (μ (encode x)).val f)
        (Measure.lintegral (sampler (encode x)).val fun lane =>
          ENNReal.mul (ENNReal.finite lane.2) (f lane.1)) ε := by
  constructor
  · exact fun sat x f ε mf chosen => via_integral sat x mf
      (fun _ bounds => bounds x f ε mf chosen)
  · intro all
    refine ⟨Hom.comp (SFinite.extend (SFinite.weightedLane (space result))) sampler,
      ?_, fun _ => rfl⟩
    intro x f ε mf chosen
    have bound := all x f ε mf chosen
    rw [← Ch.Meaning.Square.lintegral_bind_weightedLane _ mf] at bound
    exact bound

@[trust_claim] theorem via_all_zero (encode : Hom X (environment context)) (result : Ty) :
    Core.Request.via (testsAt encode result (fun _ _ ε => ε = ENNReal.zero))
      (Exact.Law.weightedSamplerAt encode result) = Exact.Law.weightedSamplerAt encode result := by
  apply Core.Request.eq_of_sat_iff
  intro μ sampler
  refine (via_testsAt encode result _ μ sampler).trans ?_
  constructor
  · intro all x
    exact ((Ch.Meaning.Square.bind_weightedLane_iff _ _).mpr
      fun f mf => ENNReal.Within.zero_iff.mp (all x f _ mf rfl)).symm
  · rintro proper x f _ mf rfl
    exact ENNReal.Within.zero_iff.mpr
      ((Ch.Meaning.Square.bind_weightedLane_iff _ _).mp (proper x).symm f mf)

end RePPL.Inference.Weighted
