module

public import RePPL.Inference.Observables.Symmetry
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Observables

open Probability.Discrete Probability.Linear.Rational RePPL.Inference.Core

variable {Ω ι : Type}

namespace Experiment

variable (e : Experiment Ω ι) (f : Ω → Rat) (g : Ω → NNRat)

abbrev tolerant (error : Rat) : Request (FinitePMF Ω) :=
  Request.request (Request.Interface.unread (W := Option Rat)) fun law answer =>
    ∃ z, answer = some z ∧ z - error ≤ conditional f g law ∧ conditional f g law ≤ z + error

abbrev uniform (error : Rat) := (tolerant f g error).identify e.data (ratioDelivery ι)

structure Minimax where
  radius : Rat
  answer : Answer (Answer.identitySubject (FinitePMF Ω → Prop)) (e.uniform f g radius) (e.live g)
  lower : FinitePMF Ω
  upper : FinitePMF Ω
  lower_ok : e.live g lower
  upper_ok : e.live g upper
  same : e.data lower = e.data upper
  gap : conditional f g upper - conditional f g lower = 2 * radius

private theorem eval_zero (a : Affine ι) : a.eval (fun _ => 0) = 0 := by
  have eq := a.eval_sub (fun _ => 0) (fun _ => 0)
  simpa only [Rat.sub_self] using eq

private theorem signed_fit {level : Rat}
    (c : e.symmetric.Certificate (fun _ => 0)
      (Bounds.residual (e.signed f) (e.lifted g) level)) (x : Ω) (hx : x ∈ e.states) :
    let fit := predict c.formula (fun i => e.observe i x)
    fit + level * mass g x ≤ weighted f g x ∧ weighted f g x ≤ fit - level * mass g x := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  have pair (b : Bool) : (i,b) ∈ e.symmetric.states :=
    List.mem_flatMap.mpr ⟨i, List.mem_finRange _, by cases b <;> simp⟩
  have plus := c.atState _ (pair true)
  have minus := c.atState _ (pair false)
  let d := withOne fun j => e.observe j (e.states.get i)
  have zero := eval_zero c.formula
  change c.formula.eval d - c.formula.eval (fun _ => 0) ≤
    mass g (e.states.get i) * f (e.states.get i) - level * mass g (e.states.get i) at plus
  change c.formula.eval (fun j => 0 - d j) - c.formula.eval (fun _ => 0) ≤
    mass g (e.states.get i) * (0 - f (e.states.get i)) - level * mass g (e.states.get i) at minus
  rw [Formula.eval_sub c.formula (fun _ => 0) d, zero] at minus
  change c.formula.eval d + level * _ ≤ _ ∧ _ ≤ c.formula.eval d - level * _
  unfold weighted
  grind

private theorem signed_estimate {level : Rat}
    (c : e.symmetric.Certificate (fun _ => 0)
      (Bounds.residual (e.signed f) (e.lifted g) level))
    {p : FinitePMF Ω} (hp : e.live g p) :
    let y := predict c.formula (e.data p) / p.expectation (mass g)
    y + level ≤ conditional f g p ∧ conditional f g p ≤ y - level := by
  let fit := fun x => predict c.formula (fun i => e.observe i x)
  have eq : predict c.formula (e.data p) = p.expectation fit :=
    e.affine_correct fit c.formula (fun _ => rfl) p hp.1
  have lo := e.simplex.complete
    (fun x => weighted f g x - (fit x + level * mass g x)) (by
      intro q hq
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
      rw [FinitePMF.expectation_dirac]
      exact (Rat.le_iff_sub_nonneg _ _).mp (e.signed_fit f g c x hx).1) p hp.1
  have hi := e.simplex.complete
    (fun x => fit x - level * mass g x - weighted f g x) (by
      intro q hq
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
      rw [FinitePMF.expectation_dirac]
      exact (Rat.le_iff_sub_nonneg _ _).mp (e.signed_fit f g c x hx).2) p hp.1
  rw [FinitePMF.expectation_sub, FinitePMF.expectation_add, FinitePMF.expectation_scale] at lo
  rw [FinitePMF.expectation_sub, FinitePMF.expectation_sub, FinitePMF.expectation_scale] at hi
  have cancel := Rat.div_mul_cancel (a := predict c.formula (e.data p)) (Rat.ne_of_gt hp.2)
  constructor
  · apply (Bounds.le_iff _ hp.2).mpr
    unfold Bounds.residual
    rw [FinitePMF.expectation_sub, FinitePMF.expectation_scale]
    rw [Rat.add_mul, cancel, eq]
    exact lo
  · apply (Bounds.ge_iff _ hp.2).mpr
    unfold Bounds.residual
    rw [FinitePMF.expectation_sub, FinitePMF.expectation_scale]
    have mul (x y z : Rat) : (x-y)*z = x*z-y*z := by grind
    rw [mul, cancel, eq]
    grind

@[trust_claim] def minimax (den : e.Solved (mass g))
    (live : ∃ x ∈ e.states, 0 < mass g x) : e.Minimax f g :=
  match e.symmetric.recover (e.signed f) (e.lifted g) (fun _ => 0) with
  | .infeasible bad => False.elim (by
      obtain ⟨p,h⟩ := e.symmetric_live g live
      exact bad ⟨p,h.1⟩)
  | .noEvidence _ _ bad => False.elim (bad (e.symmetric_live g live))
  | .interval b =>
    let cert := b.lowerCertificate
    let formula := Ratio.divide cert.formula den.exhibit
    have h : e.balanced b.lower := b.lower_ok.1.2
    { radius := -b.lo
      answer := ⟨formula, e.live g, formula.eval, rfl, by
        intro p hp
        have control := e.signed_estimate f g cert hp
        refine ⟨predict cert.formula (e.data p) / p.expectation (mass g), ?_, ?_, ?_⟩
        · simp [formula, Ratio.eval, e.predict_eq den hp.1, guard, hp.2]
        · simpa only [Rat.sub_eq_add_neg, Rat.neg_neg] using control.1
        · simpa only [Rat.sub_eq_add_neg] using control.2, rfl⟩
      lower := h.subpopulation true
      upper := h.subpopulation false
      lower_ok := h.live den b.lower_ok.2 true
      upper_ok := h.live den b.lower_ok.2 false
      same := h.same
      gap := by
        have gap := h.conditional_difference den f
        unfold Bounds.lo
        grind }

namespace Minimax

variable {e : Experiment Ω ι} {f : Ω → Rat} {g : Ω → NNRat} (b : e.Minimax f g)

@[trust_claim] theorem correct {p : FinitePMF Ω} (hp : e.live g p) :
    ∃ z, Ratio.eval b.answer.exhibit (e.data p) = some z ∧
      z - b.radius ≤ conditional f g p ∧ conditional f g p ≤ z + b.radius := by
  obtain ⟨_, _, rfl, valid, rfl⟩ := b.answer.holds
  exact valid p hp

@[trust_claim] theorem covers {data : ι → Rat} (atData : Bounds (e.compatible data) f g) :
    ∃ z, Ratio.eval b.answer.exhibit data = some z ∧
      z - b.radius ≤ atData.lo ∧ atData.hi ≤ z + b.radius := by
  obtain ⟨z, hz, lo, _⟩ := b.correct (p := atData.lower)
    ⟨atData.lower_ok.1.1, atData.lower_ok.2⟩
  obtain ⟨w, hw, _, hi⟩ := b.correct (p := atData.upper)
    ⟨atData.upper_ok.1.1, atData.upper_ok.2⟩
  rw [atData.lower_ok.1.2] at hz
  rw [atData.upper_ok.1.2] at hw
  obtain rfl := Option.some.inj (hz.symm.trans hw)
  exact ⟨_,hz,lo,hi⟩

theorem radius_le {data : ι → Rat} (atData : Bounds (e.compatible data) f g) :
    atData.radius ≤ b.radius := by
  obtain ⟨z, _, lo, hi⟩ := b.covers atData
  exact atData.optimal.2 z _ ((atData.estimates_iff _ _).mpr ⟨lo,hi⟩)

@[trust_claim] theorem worst :
    ∃ atData, e.recover f g (e.data b.lower) = .interval atData ∧
      atData.radius = b.radius ∧ atData.lo = conditional f g b.lower ∧
      atData.hi = conditional f g b.upper := by
  have lo : WithEvidence (e.compatible (e.data b.lower)) g b.lower :=
    ⟨⟨b.lower_ok.1,rfl⟩,b.lower_ok.2⟩
  have hi : WithEvidence (e.compatible (e.data b.lower)) g b.upper :=
    ⟨⟨b.upper_ok.1,b.same.symm⟩,b.upper_ok.2⟩
  cases e.recover f g (e.data b.lower) with
  | infeasible bad => exact False.elim (bad ⟨_,lo.1⟩)
  | noEvidence _ _ bad => exact False.elim (bad ⟨_,lo⟩)
  | interval a =>
    refine ⟨a, rfl, ?_⟩
    have bound := b.radius_le a
    have gap := b.gap
    have lower : a.lo ≤ conditional f g b.lower := (a.valid _ lo).1
    have upper : conditional f g b.upper ≤ a.hi := (a.valid _ hi).2
    unfold Bounds.radius at bound ⊢
    grind

@[trust_claim] def atBudget (error : Rat) :
    Request.Identification (tolerant f g error) e.data (e.live g) (ratioDelivery ι) :=
  if ok : b.radius ≤ error then
    .identified ⟨b.answer.exhibit, e.live g, Ratio.eval b.answer.exhibit, rfl, by
      intro p hp
      obtain ⟨z, hz, lo, hi⟩ := b.correct hp
      exact ⟨z,hz,by grind,by grind⟩, rfl⟩
  else
    .refuted ⟨b.lower, b.upper, b.lower_ok, b.upper_ok, b.same, by
      rintro _ ⟨z,rfl,hz,_⟩ ⟨w,eq,_,hw⟩
      have := Option.some.inj eq
      have := b.gap
      grind⟩

@[trust_claim] theorem achievable_iff (error : Rat) :
    (tolerant f g error).Identifiable e.data (e.live g) ↔ b.radius ≤ error := by
  change (∃ u, Request.Sat (e.uniform f g error) (e.live g) u) ↔ _
  rw [← (b.atBudget error).possible_iff]
  unfold atBudget
  split
  · exact iff_of_true rfl ‹_›
  · exact iff_of_false Bool.false_ne_true ‹_›

theorem nonnegative : 0 ≤ b.radius := by
  obtain ⟨_, _, lo, hi⟩ := b.correct b.lower_ok
  grind

@[trust_claim] theorem exact_iff : b.radius = 0 ↔ (e.condition f g).possible = true := by
  rw [(e.condition f g).possible_iff]
  constructor
  · intro eq
    obtain ⟨_, u, rfl, valid, _⟩ := b.answer.holds
    refine ⟨u, fun p hp => ?_⟩
    obtain ⟨z,hz,lo,hi⟩ := valid p hp
    have hit : z = conditional f g p := by grind
    exact hz.trans (congrArg some hit)
  · rintro ⟨u,hu⟩
    have hit : (tolerant f g 0).Identifiable e.data (e.live g) :=
      ⟨u, fun p hp => ⟨conditional f g p, hu p hp, by grind, by grind⟩⟩
    exact Rat.le_antisymm ((b.achievable_iff 0).mp hit) b.nonnegative

@[trust_claim] theorem of_finer {κ : Type} {more : Experiment Ω κ}
    (other : more.Minimax f g) (read : (κ → Rat) → ι → Rat)
    (incl : ∀ p, more.live g p → e.live g p)
    (recover : ∀ p, more.live g p → read (more.data p) = e.data p) :
    other.radius ≤ b.radius := by
  apply (other.achievable_iff _).mp
  obtain ⟨_, u, rfl, valid, _⟩ := b.answer.holds
  have h : (tolerant f g b.radius).Identifiable e.data (more.live g) :=
    ⟨u, fun p hp => valid p (incl p hp)⟩
  exact h.of_finer more.data read recover

end Minimax

end Experiment

end RePPL.Inference.Observables
