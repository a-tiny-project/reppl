module

public import RePPL.Inference.Observables.Identification
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Observables

open Probability.Discrete RePPL.Inference.Core

variable {Ω ι : Type}

inductive Ratio (ι : Type) where
  | divide (numerator denominator : Affine ι)
  | constant (value : Rat)
  | noEvidence
  deriving Repr, DecidableEq

def Ratio.eval (a : Ratio ι) (read : ι → Rat) : Option Rat :=
  match a with
  | .divide num den => do
    let z := predict den read
    guard (0 < z)
    return predict num read / z
  | .constant x => some x
  | .noEvidence => none

@[implicit_reducible] def ratioDelivery (ι : Type) :
    Request.Interface ((ι → Rat) → Option Rat) :=
  ⟨Ratio ι, fun a f => a.eval = f⟩

namespace Experiment

def mass (g : Ω → NNRat) (x : Ω) : Rat := g x

def ratio (f : Ω → Rat) (g : Ω → NNRat) (p : FinitePMF Ω) : Rat :=
  p.expectation f / p.expectation (mass g)

def weighted (f : Ω → Rat) (g : Ω → NNRat) (x : Ω) : Rat := mass g x * f x

def conditional (f : Ω → Rat) (g : Ω → NNRat) (p : FinitePMF Ω) : Rat :=
  ratio (weighted f g) g p

def WithEvidence (M : FinitePMF Ω → Prop) (g : Ω → NNRat) (p : FinitePMF Ω) : Prop :=
  M p ∧ 0 < p.expectation (mass g)

abbrev ratioTarget (f : Ω → Rat) (g : Ω → NNRat) :=
  (Algebra.exactLawRequest (W := Option Rat) Request.Interface.unread).pullback
    (fun p => some (ratio f g p))

variable (e : Experiment Ω ι)

abbrev live (g : Ω → NNRat) := WithEvidence e.admissible g

abbrev RatioDecision (f : Ω → Rat) (g : Ω → NNRat) :=
  Request.Identification (ratioTarget f g) e.data (e.live g) (ratioDelivery ι)

variable (f : Ω → Rat) (g : Ω → NNRat)

def deliver (a : Ratio ι)
    (h : ∀ p, e.live g p → a.eval (e.data p) = some (ratio f g p)) : e.RatioDecision f g :=
  .identified ⟨a, e.live g, a.eval, rfl, h, rfl⟩

def disprove (p q : FinitePMF Ω) (hp : e.live g p) (hq : e.live g q)
    (same : e.data p = e.data q) (hne : ratio f g p ≠ ratio f g q) : e.RatioDecision f g :=
  .refuted ⟨p, q, hp, hq, same, fun _ a b => hne (Option.some.inj (Eq.trans (Eq.symm a) b))⟩

private theorem perturb {a b c d r x y : Rat}
    (h1 : a = r * b) (h2 : c = r * d) (h3 : b ≠ d) (hy : x ≠ r * y)
    (p : (1/2) * (b+y) ≠ 0) (q : (1/2) * (d+y) ≠ 0) :
    (1/2*(a+x))/(1/2*(b+y)) ≠ (1/2*(c+x))/(1/2*(d+y)) := by
  intro heq
  have h := Rat.div_mul_cancel (a := (1/2)*(a+x)) p
  rw [heq] at h
  have h' := Rat.div_mul_cancel (a := (1/2)*(c+x)) q
  have zero : (b-d)*(x-r*y) = 0 := by grind
  grind

private theorem average (p : FinitePMF Ω) (x : Ω) (t : Ω → Rat) :
    (p.midpoint (.dirac x)).expectation t = (1/2) * (p.expectation t + t x) := by
  rw [FinitePMF.expectation_midpoint, FinitePMF.expectation_dirac]

theorem live_midpoint {p : FinitePMF Ω} {x : Ω} (hp : e.admissible p)
    (hx : x ∈ e.states) (pos : 0 < p.expectation (mass g) ∨ 0 < mass g x) :
    e.live g (p.midpoint (.dirac x)) := by
  refine ⟨e.admits_midpoint hp hx, ?_⟩
  rw [average]
  have ha : 0 ≤ p.expectation (mass g) := p.expectation_nonneg g
  have hb : 0 ≤ mass g x := (g x).nonnegative
  grind

@[trust_claim] def liveConflict (c : (target f).Conflict e.data e.admissible)
    {x : Ω} (hx : x ∈ e.states) (pos : 0 < mass g x) :
    (target f).Conflict e.data (e.live g) where
  left := c.left.midpoint (.dirac x)
  right := c.right.midpoint (.dirac x)
  left_ok := e.live_midpoint g c.left_ok hx (.inr pos)
  right_ok := e.live_midpoint g c.right_ok hx (.inr pos)
  same := e.data_midpoint c.same x
  incompatible := by
    intro _ hl hr
    have eq : (c.left.midpoint (.dirac x)).expectation f =
        (c.right.midpoint (.dirac x)).expectation f := Eq.trans (Eq.symm hl) hr
    rw [average, average] at eq
    exact e.distinguishes c (by grind)

@[trust_claim] theorem identifiable_live_iff {x : Ω} (hx : x ∈ e.states) (pos : 0 < mass g x) :
    (target f).Identifiable e.data (e.live g) ↔ (target f).Identifiable e.data e.admissible := by
  constructor
  · intro h
    cases e.solve f with
    | identified a => exact ⟨predict a.exhibit, fun _ hp => e.predict_eq a hp⟩
    | refuted c => exact False.elim ((e.liveConflict f g c hx pos).refute _ h)
  · rintro ⟨a, ok⟩
    exact ⟨a, fun p hp => ok p hp.1⟩

def resolveRatio (p q : FinitePMF Ω) (hp : e.live g p) (hq : e.live g q)
    (same : e.data p = e.data q)
    (gap : p.expectation f ≠ q.expectation f ∨ p.expectation (mass g) ≠ q.expectation (mass g)) :
    e.RatioDecision f g :=
  if equal : ratio f g p = ratio f g q then
    let r := ratio f g p
    match h : e.states.find? (fun x => decide (f x ≠ r * mass g x)) with
    | none => e.deliver f g (.constant r) (by
        intro law ok
        have prop : law.expectation f = r * law.expectation (mass g) := by
          rw [← law.expectation_scale]
          exact e.agrees ok.1 fun x hx =>
            Decidable.not_not.mp (fun hn => (List.find?_eq_none.mp h x hx) (decide_eq_true hn))
        rw [Ratio.eval, ratio, prop, Rat.mul_div_cancel (Rat.ne_of_gt ok.2)])
    | some x =>
      have hx := List.mem_of_find?_eq_some h
      have one := e.live_midpoint g hp.1 hx (.inl hp.2)
      have two := e.live_midpoint g hq.1 hx (.inl hq.2)
      e.disprove f g _ _ one two (e.data_midpoint same x) (by
        have a : p.expectation f = r * p.expectation (mass g) :=
          (Rat.div_mul_cancel (Rat.ne_of_gt hp.2)).symm
        have b : q.expectation f = r * q.expectation (mass g) := by
          unfold r
          rw [equal]
          exact (Rat.div_mul_cancel (Rat.ne_of_gt hq.2)).symm
        have ne : p.expectation (mass g) ≠ q.expectation (mass g) := by grind
        have diff : f x ≠ r * mass g x := of_decide_eq_true (List.find?_some
          (p := fun y => decide (f y ≠ r * mass g y)) h)
        have u := Rat.ne_of_gt one.2
        have v := Rat.ne_of_gt two.2
        simp only [ratio, average] at u v ⊢
        exact perturb a b ne diff u v)
  else e.disprove f g p q hp hq same equal

def resolveGap (p q : FinitePMF Ω) (hp : e.admissible p) (hq : e.admissible q)
    (same : e.data p = e.data q)
    (gap : p.expectation f ≠ q.expectation f ∨ p.expectation (mass g) ≠ q.expectation (mass g))
    {x : Ω} (hx : x ∈ e.states) (positive : 0 < mass g x) : e.RatioDecision f g :=
  e.resolveRatio f g _ _ (e.live_midpoint g hp hx (.inr positive))
    (e.live_midpoint g hq hx (.inr positive)) (e.data_midpoint same x) (by
      simp only [average]
      grind)

@[trust_claim] def solveRatioWith
    (span : Probability.Linear.Rational.Interpolation.Span e.column) :
    e.RatioDecision f g :=
  match h : e.states.find? (fun x => decide (0 < mass g x)) with
  | none => e.deliver f g .noEvidence (by
      intro law ok
      have zero : law.expectation (mass g) = law.expectation (fun _ => 0) := by
        apply e.agrees ok.1
        intro x hx
        have n : ¬ 0 < mass g x := fun a => (List.find?_eq_none.mp h x hx) (decide_eq_true a)
        exact Rat.le_antisymm (Rat.not_lt.mp n) (g x).nonnegative
      rw [law.expectation_zero] at zero
      exact False.elim ((Rat.ne_of_gt ok.2) zero))
  | some x =>
    have hx := List.mem_of_find?_eq_some h
    have pos : 0 < mass g x := of_decide_eq_true
      (List.find?_some (p := fun y => decide (0 < mass g y)) h)
    match e.solveWith span (mass g) with
    | .refuted c => e.resolveGap f g c.left c.right c.left_ok c.right_ok c.same
        (.inr (e.distinguishes c)) hx pos
    | .identified den =>
      match e.solveWith span f with
      | .refuted c => e.resolveGap f g c.left c.right c.left_ok c.right_ok c.same
          (.inl (e.distinguishes c)) hx pos
      | .identified num => e.deliver f g (.divide num.exhibit den.exhibit) (by
          intro law ok
          simp [Ratio.eval, ratio, e.predict_eq num ok.1, e.predict_eq den ok.1, guard, ok.2])

def solveRatio : e.RatioDecision f g := e.solveRatioWith f g e.prepare

def condition : e.RatioDecision (weighted f g) g :=
  e.solveRatio (weighted f g) g

theorem live_total {p : FinitePMF Ω} (ok : e.live g p) : (p.score g).total ≠ 0 := by
  rw [FinitePMF.score_total]
  intro h
  apply Rat.ne_of_gt ok.2
  exact (p.measure.expectation_coe_integral g).trans (congrArg NNRat.val h)

@[trust_claim] theorem posterior {p : FinitePMF Ω} (ok : e.live g p)
    (a : Answer (Answer.identitySubject (FinitePMF Ω → Prop))
      ((ratioTarget (weighted f g) g).identify e.data (ratioDelivery ι)) (e.live g)) :
    Ratio.eval a.exhibit (e.data p) =
      some ((FinitePMF.normalize (p.score g) (e.live_total g ok)).expectation f) := by
  obtain ⟨_, _, rfl, valid, rfl⟩ := a.holds
  rw [FinitePMF.expectation_posterior]
  exact valid p ok

end Experiment

end RePPL.Inference.Observables
