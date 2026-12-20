module

public import RePPL.Inference.Observables.Bounds
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Observables

open Probability.Discrete RePPL.Inference.Core

variable {Ω ι : Type}

namespace Experiment

variable (e : Experiment Ω ι) (f : Ω → Rat) (g : Ω → NNRat)

@[trust_claim] def recoverBand (b : Band ι) : Recovery (e.matchesBand b) f g :=
  Recovery.solve (e.restrict b) f g

abbrev approximate (error : Rat) : Request (Band ι) :=
  let target := Request.request (⟨Rat, Eq⟩ : Request.Interface Rat) fun p y =>
    y - error ≤ conditional f g p ∧ conditional f g p ≤ y + error
  (target.onData e.data (e.live g)).forallAlong (fun data b => b.Contains data)

@[trust_claim] theorem sat_approximate (b : Band ι) (guess error : Rat) :
    Request.Sat (e.approximate f g error) b guess ↔
      Bounds.Estimates (e.matchesBand b) f g guess error := by
  constructor
  · exact fun h p hp => h (e.data p) hp.1.2 p ⟨⟨hp.1.1, hp.2⟩, rfl⟩
  · intro h d inside p hp
    have contained : b.Contains (e.data p) := by
      rw [show e.data p = d from hp.2]
      exact inside
    exact h p ⟨⟨hp.1.1, contained⟩, hp.1.2⟩

end Experiment

namespace Bounds

variable {e : Experiment Ω ι} {band : Band ι} {f : Ω → Rat} {g : Ω → NNRat}
  (b : Bounds (e.matchesBand band) f g)

@[trust_claim] def estimate :
    Answer (Answer.identitySubject (Band ι)) (e.approximate f g b.radius) band :=
  ⟨b.center, band, b.center, rfl, (e.sat_approximate f g band _ _).mpr b.optimal.1, rfl⟩

@[trust_claim] theorem achievable_iff (error : Rat) :
    Nonempty (Answer (Answer.identitySubject (Band ι)) (e.approximate f g error) band) ↔
      b.radius ≤ error := by
  constructor
  · rintro ⟨a⟩
    obtain ⟨_, y, rfl, ok, _⟩ := a.holds
    exact b.optimal.2 y error ((e.sat_approximate f g band y error).mp ok)
  · intro h
    refine ⟨⟨b.center, band, b.center, rfl, ?_, rfl⟩⟩
    rw [Experiment.sat_approximate, b.estimates_iff, center]
    unfold radius at h
    grind

@[trust_claim] theorem narrows {M N : FinitePMF Ω → Prop} (narrow : Bounds M f g)
    (wide : Bounds N f g) (incl : ∀ p, M p → N p) :
    wide.lo ≤ narrow.lo ∧ narrow.hi ≤ wide.hi ∧ narrow.radius ≤ wide.radius := by
  have lo : wide.lo ≤ narrow.lo :=
    (wide.valid _ ⟨incl _ narrow.lower_ok.1, narrow.lower_ok.2⟩).1
  have hi : narrow.hi ≤ wide.hi :=
    (wide.valid _ ⟨incl _ narrow.upper_ok.1, narrow.upper_ok.2⟩).2
  refine ⟨lo, hi, ?_⟩
  unfold radius
  grind

end Bounds

end RePPL.Inference.Observables
