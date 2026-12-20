module

public import RePPL.Inference.Observables.Certificate
public import Probability.Discrete.Finite.RandomFunction
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Observables.Blackwell

open RePPL.Inference.Core Probability.Discrete FinitePMF.RandomFunction
open Probability.Linear.Rational

abbrev Channel (n m : Nat) := Fin n → FinitePMF (Fin m)

variable {t n m : Nat} (source : Channel t n) (target : Channel t m)

def Simulates (k : Channel n m) : Prop :=
  ∀ θ, (source θ).bind k ≈ₚ target θ

theorem Simulates.refl (p : Channel t n) : Simulates p p FinitePMF.dirac :=
  fun θ => (p θ).bind_dirac_right

theorem Simulates.trans {r : Nat} {a : Channel t n} {b : Channel t m} {c : Channel t r}
    {k : Channel n m} {l : Channel m r} (first : Simulates a b k) (second : Simulates b c l) :
    Simulates a c (fun x => (k x).bind l) :=
  fun θ => ((a θ).bind_assoc k l).symm.trans
    ((FinitePMF.Equivalent.bind (first θ) (fun y => FinitePMF.Equivalent.refl (l y))).trans (second θ))

@[implicit_reducible] def delivery (n m : Nat) :
    Request.Interface (FinitePMF (Fin n) → FinitePMF (Fin m)) :=
  ⟨Channel n m, fun k f => (fun p => p.bind k) = f⟩

abbrev request : Request (Fin t → Prop) :=
  (Request.request (Request.Interface.unread (W := FinitePMF (Fin m)))
    (fun θ p => p ≈ₚ target θ)).identify source (delivery n m)

abbrev Simulation :=
  Answer (Answer.identitySubject (Fin t → Prop)) (request source target) (fun _ => True)

def realize {source : Channel t n} {target : Channel t m} (k : Channel n m)
    (h : Simulates source target k) : Simulation source target :=
  ⟨k, fun _ => True, fun p => p.bind k, rfl, fun θ _ => h θ, rfl⟩

theorem simulates {source : Channel t n} {target : Channel t m}
    (a : Simulation source target) : Simulates source target a.exhibit := by
  obtain ⟨_, _, rfl, ok, rfl⟩ := a.holds
  exact fun θ => ok θ trivial

@[trust_claim] theorem delivery_iff :
    Nonempty (Simulation source target) ↔ ∃ k, Simulates source target k :=
  ⟨fun ⟨a⟩ => ⟨a.exhibit, simulates a⟩, fun ⟨k,h⟩ => ⟨realize k h⟩⟩

def menu (m : Nat) : Experiment (Fin n → Fin m) (Fin t × Fin m) where
  states := enumerate (List.finRange m) n
  labels := (List.finRange t).flatMap fun θ => (List.finRange m).map fun y => (θ,y)
  complete := by
    rintro ⟨θ,y⟩
    exact List.mem_flatMap.mpr ⟨θ, List.mem_finRange _, List.mem_map.mpr ⟨y, List.mem_finRange _, rfl⟩⟩
  observe i f := ((source i.1).map f).prob i.2

theorem menu_admits (p : FinitePMF (Fin n → Fin m)) : (menu source m).admissible p := by
  letI : DecidableEq (Fin n → Fin m) :=
    fun f g => decidable_of_iff (∀ i, f i = g i) funext_iff.symm
  exact (menu source m).admissible_of_all (complete List.mem_finRange) p

def rates (i : Fin t × Fin m) : Rat := (target i.1).prob i.2

theorem data_eq (p : FinitePMF (Fin n → Fin m)) (θ : Fin t) (y : Fin m) :
    (menu source m).data p (θ,y) = ((source θ).bind (apply p)).prob y := by
  have matchProb := FiniteMeasure.Equivalent.mass_eq (commute (source θ) p) y
  change p.measure.expectation (fun f => (((source θ).map f).prob y : Rat)) =
    (((source θ).bind (apply p)).measure.mass y : Rat)
  rw [matchProb]
  exact (p.measure.expectation_coe_integral (fun f => ((source θ).map f).prob y)).trans
    (congrArg NNRat.val (FiniteMeasure.mass_bind _ _ _).symm)

@[trust_claim] theorem compatible_iff (p : FinitePMF (Fin n → Fin m)) :
    (menu source m).compatible (rates target) p ↔ Simulates source target (apply p) := by
  constructor
  · intro ok θ
    apply FiniteMeasure.Equivalent.of_mass
    intro y
    apply NNRat.ext
    exact (data_eq source p θ y).symm.trans (congrFun ok.2 (θ,y))
  · intro h
    constructor
    · exact menu_admits source p
    · funext i
      rcases i with ⟨θ,y⟩
      rw [data_eq]
      exact congrArg NNRat.val (FiniteMeasure.Equivalent.mass_eq (h θ) y)

@[trust_claim] theorem feasible_iff :
    (∃ p, (menu source m).compatible (rates target) p) ↔ ∃ k, Simulates source target k := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨apply p, (compatible_iff source target p).mp hp⟩
  · rintro ⟨k, h⟩
    refine ⟨independent k, (compatible_iff source target _).mpr ?_⟩
    intro θ
    exact (FinitePMF.Equivalent.bind (FinitePMF.Equivalent.refl (source θ))
      (apply_independent k)).trans (h θ)

inductive Comparison where
  | simulated (answer : Simulation source target)
  | impossible (proof : ¬ ∃ k, Simulates source target k)

@[trust_claim] def compare : Comparison source target :=
  let p := (menu source m).fiber (rates target)
  match h : p.points with
  | [] => .impossible fun existsK => p.empty_iff.mp h ((feasible_iff source target).mpr existsK)
  | law :: _ =>
    have ok := p.sound law (by rw [h]; exact List.mem_cons_self)
    .simulated (realize (apply law) ((compatible_iff source target _).mp ok))

def Comparison.possible {source : Channel t n} {target : Channel t m} :
    Comparison source target → Bool
  | .simulated _ => true
  | .impossible _ => false

@[trust_claim] theorem possible_iff :
    (compare source target).possible = true ↔ ∃ k, Simulates source target k := by
  cases compare source target with
  | simulated a =>
    exact iff_of_true rfl ⟨a.exhibit, simulates a⟩
  | impossible proof => exact iff_of_false Bool.false_ne_true proof

def Comparison.answer {source : Channel t n} {target : Channel t m}
    (r : Comparison source target) (ok : r.possible = true) : Simulation source target :=
  match r with
  | .simulated a => a
  | .impossible _ => nomatch ok

abbrev Utility (t a : Nat) := Formula (Fin t × Fin a)

def value {a : Nat} (u : Utility t a) (k : Channel n a) : Rat :=
  u.eval (rates fun θ => (source θ).bind k)

theorem value_eq {a : Nat} {source : Channel t n} {other : Channel t m}
    (u : Utility t a) (k : Channel n a) (l : Channel m a)
    (same : ∀ θ, (source θ).bind k ≈ₚ (other θ).bind l) :
    value source u k = value other u l := by
  apply congrArg u.eval
  funext i
  exact congrArg NNRat.val (FiniteMeasure.Equivalent.mass_eq (same i.1) i.2)

theorem reports (u : Utility t n) :
    value source u FinitePMF.dirac = u.eval (rates source) := by
  apply congrArg u.eval
  funext i
  exact congrArg NNRat.val (FiniteMeasure.Equivalent.mass_eq
    (source i.1).bind_dirac_right i.2)

structure Gap where
  utility : Utility t m
  wins : ∀ k, value source utility k + 1 ≤ value target utility FinitePMF.dirac

@[trust_claim] def distinguish (bad : ¬ ∃ k, Simulates source target k) : Gap source target :=
  let cert := (menu source m).separate (rates target)
    (fun fit => bad ((feasible_iff source target).mp fit))
  ⟨cert.val, by
    intro k
    let p := independent k
    have eq : (menu source m).data p = rates (fun θ => (source θ).bind k) := by
      funext i
      rcases i with ⟨θ,y⟩
      rw [data_eq]
      exact congrArg NNRat.val (FiniteMeasure.Equivalent.mass_eq
        (FinitePMF.Equivalent.bind (FinitePMF.Equivalent.refl (source θ))
          (apply_independent k)) y)
    have h := cert.property p (menu_admits source p)
    rw [eq] at h
    rw [reports]
    exact h⟩

def Comparison.gap {source : Channel t n} {target : Channel t m}
    (r : Comparison source target) (no : r.possible = false) : Gap source target :=
  match r with
  | .simulated _ => nomatch no
  | .impossible bad => distinguish source target bad

@[trust_claim] theorem decision_iff :
    Nonempty (Simulation source target) ↔
    ∀ a (u : Utility t a) (l : Channel m a), ∃ k, value target u l ≤ value source u k := by
  rw [delivery_iff]
  constructor
  · rintro ⟨s, hs⟩ a u l
    refine ⟨fun x => (s x).bind l, ?_⟩
    have eq : value target u l = value source u (fun x => (s x).bind l) := by
      apply value_eq
      intro θ
      exact (FinitePMF.Equivalent.bind (hs θ).symm
        (fun y => FinitePMF.Equivalent.refl (l y))).trans ((source θ).bind_assoc s l)
    rw [eq]
    exact Rat.le_refl
  · intro dominates
    cases compare source target with
    | simulated a => exact ⟨a.exhibit, simulates a⟩
    | impossible bad =>
      let gap := distinguish source target bad
      obtain ⟨k, hk⟩ := dominates m gap.utility FinitePMF.dirac
      have := gap.wins k
      grind

end RePPL.Inference.Observables.Blackwell
