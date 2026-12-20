module

public import RePPL.Inference.Observables.Blackwell

@[expose] public section

set_option autoImplicit false

namespace Examples.Observables.Coin

open Probability.Discrete RePPL.Inference.Observables RePPL.Inference.Core
open RePPL.Inference.Observables.Blackwell

abbrev Coin := FinitePMF (Fin 2)

def count (a b : Fin 2) : Fin 3 := ⟨a.val + b.val, by omega⟩
def wins (x : Fin 3) : Fin 2 := if x = 2 then 1 else 0
def heads (x : Fin 2) : Rat := if x = 1 then 1 else 0

def trials (p : Coin) : FinitePMF (Fin 3) := p.bind fun a => p.map (count a)
def both (p : Coin) : Coin := (trials p).map wins

theorem square (p : Coin) : (both p).expectation heads = p.expectation heads * p.expectation heads := by
  have prod : ∀ a b, heads (wins (count a b)) = heads a * heads b := by decide +kernel
  simp only [both, trials, FinitePMF.expectation_map, FinitePMF.expectation_bind, prod,
    FinitePMF.expectation_scale]
  rw [← p.expectation_scale]
  exact p.expectation_congr fun x => Rat.mul_comm _ _

def one : Channel 3 2 := fun i =>
  if i = 0 then .dirac 0 else if i = 1 then .dirac 1 else (FinitePMF.dirac 0).midpoint (.dirac 1)

def two : Channel 3 3 := fun i => trials (one i)
def target : Channel 3 2 := fun i => both (one i)

def once := Blackwell.compare one target
def twice := Blackwell.compare two target

theorem identifiable : Request.Sat (Blackwell.request one target) (fun _ => True) both :=
  fun _ _ => FinitePMF.Equivalent.refl _

theorem no_simulation : ¬ Nonempty (Simulation one target) := by
  rw [delivery_iff]
  rintro ⟨k, h⟩
  have eq (i : Fin 3) : (one i).expectation (fun x => (k x).expectation heads) =
      (one i).expectation heads * (one i).expectation heads := by
    rw [← FinitePMF.expectation_bind, (h i).expectation_eq]
    exact square (one i)
  have a := eq 0
  have b := eq 1
  have mid := eq 2
  rw [show one 0 = .dirac 0 from rfl] at a
  rw [show one 1 = .dirac 1 from rfl] at b
  rw [show one 2 = (FinitePMF.dirac 0).midpoint (.dirac 1) from rfl] at mid
  simp only [FinitePMF.expectation_midpoint, FinitePMF.expectation_dirac] at a b mid
  have lo : heads 0 = 0 := rfl
  have hi : heads 1 = 1 := rfl
  grind

def separatingPayoff : Gap one target :=
  once.gap (by
    cases eq : once.possible with
    | false => rfl
    | true => exact False.elim (no_simulation ⟨once.answer eq⟩))

theorem one_impossible (k : Channel 2 2) :
    ¬ ∀ p : Coin, p.bind k ≈ₚ both p :=
  fun h => no_simulation ⟨realize k (fun i => h (one i))⟩

theorem calibrated {k : Channel 3 2} (h : Simulates two target k)
    (x : Fin 3) (f : Fin 2 → Rat) : (k x).expectation f = f (wins x) := by
  have eq (i : Fin 3) : (one i).expectation (fun a =>
      (one i).expectation fun b => (k (count a b)).expectation f) =
      (one i).expectation (fun a => (one i).expectation fun b => f (wins (count a b))) := by
    simpa only [two, target, both, trials, FinitePMF.expectation_bind,
      FinitePMF.expectation_map] using (h i).expectation_eq f
  have a := eq 0
  have b := eq 1
  have mid := eq 2
  rw [show one 0 = .dirac 0 from rfl] at a
  rw [show one 1 = .dirac 1 from rfl] at b
  rw [show one 2 = (FinitePMF.dirac 0).midpoint (.dirac 1) from rfl] at mid
  simp only [FinitePMF.expectation_midpoint, FinitePMF.expectation_dirac,
    show count 0 0 = 0 from rfl, show count 0 1 = 1 from rfl,
    show count 1 0 = 1 from rfl, show count 1 1 = 2 from rfl] at a b mid
  rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl <;> grind

theorem generalizes {k : Channel 3 2} (h : Simulates two target k) (p : Coin) :
    (trials p).bind k ≈ₚ both p := by
  intro g
  apply NNRat.ext
  rw [← FiniteMeasure.expectation_coe_integral, ← FiniteMeasure.expectation_coe_integral]
  let f := fun x => (g x : Rat)
  change ((trials p).bind k).expectation f = (both p).expectation f
  rw [FinitePMF.expectation_bind, both, FinitePMF.expectation_map]
  exact (trials p).expectation_congr fun x => calibrated h x f

def simulator : Simulation two target :=
  twice.answer ((possible_iff two target).mpr ⟨fun x => .dirac (wins x),
    fun i => (two i).bind_dirac_map wins⟩)

theorem simulator_correct (p : Coin) :
    (trials p).bind simulator.exhibit ≈ₚ both p :=
  generalizes (simulates simulator) p

end Examples.Observables.Coin
