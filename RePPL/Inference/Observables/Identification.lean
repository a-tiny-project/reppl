module

public import RePPL.Inference.Core.Identification
public import Probability.Linear.Rational.Closure
public import Probability.Linear.Rational.Observable
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Observables

open Probability.Discrete Probability.Linear.Rational RePPL.Inference.Core

variable {Ω ι : Type}

structure Experiment (Ω ι : Type) where
  states : List Ω
  labels : List ι
  complete : ∀ i, i ∈ labels
  observe : ι → Ω → Rat

def Experiment.ofList (states : List Ω) (tests : List (Ω → Rat)) :
    Experiment Ω (Fin tests.length) :=
  ⟨states, List.finRange _, List.mem_finRange, tests.get⟩

abbrev Affine (ι : Type) := Formula (Option ι)

def withOne (read : ι → Rat) : Option ι → Rat
  | none => 1
  | some i => read i

def predict (a : Affine ι) (read : ι → Rat) : Rat :=
  a.eval (withOne read)

@[implicit_reducible] def affineDelivery (ι : Type) : Request.Interface ((ι → Rat) → Rat) :=
  ⟨Affine ι, fun a f => predict a = f⟩

abbrev exact {M : Type} (q : M → Rat) : Request M :=
  (Algebra.exactLawRequest (W := Rat) Request.Interface.unread).pullback q

namespace Experiment

variable (e : Experiment Ω ι)

def admissible (law : FinitePMF Ω) : Prop :=
  ∃ p : FinitePMF (Fin e.states.length), p.map e.states.get ≈ₚ law

theorem admits (p : FinitePMF (Fin e.states.length)) :
    e.admissible (p.map e.states.get) :=
  ⟨p, FinitePMF.Equivalent.refl _⟩

theorem admissible_of_all [DecidableEq Ω] (all : ∀ x, x ∈ e.states) (p : FinitePMF Ω) :
    e.admissible p := by
  let index := fun x => (⟨e.states.idxOf x, List.idxOf_lt_length_of_mem (all x)⟩ :
    Fin e.states.length)
  refine ⟨p.map index, ?_⟩
  intro g
  change (FiniteMeasure.map _ (FiniteMeasure.map _ _)).integral _ = _
  rw [FiniteMeasure.integral_map, FiniteMeasure.integral_map]
  apply FiniteMeasure.integral_congr
  intro x
  simp [index, List.get_eq_getElem]

def data (law : FinitePMF Ω) (i : ι) : Rat := law.expectation (e.observe i)

def column (i : Option ι) : Vector e.states.length :=
  fun x => withOne (fun j => e.observe j (e.states.get x)) i

abbrev target (f : Ω → Rat) := exact (fun law : FinitePMF Ω => law.expectation f)

abbrev request (f : Ω → Rat) :=
  (target f).identify e.data (affineDelivery ι)

abbrev Solved (f : Ω → Rat) :=
  Answer (Answer.identitySubject (FinitePMF Ω → Prop)) (e.request f) e.admissible

abbrev Decision (f : Ω → Rat) :=
  Request.Identification (target f) e.data e.admissible (affineDelivery ι)

theorem agrees {law : FinitePMF Ω} (h : e.admissible law) {f g : Ω → Rat}
    (same : ∀ x ∈ e.states, f x = g x) : law.expectation f = law.expectation g := by
  obtain ⟨p, eq⟩ := h
  rw [← eq.expectation_eq f, ← eq.expectation_eq g, FinitePMF.expectation_map,
    FinitePMF.expectation_map]
  exact p.expectation_congr fun i => same _ (e.states.get_mem i)

theorem admits_dirac {x : Ω} (hx : x ∈ e.states) : e.admissible (.dirac x) := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  exact ⟨.dirac i, FinitePMF.Equivalent.refl _⟩

theorem admits_mix {p q : FinitePMF Ω} (hp : e.admissible p) (hq : e.admissible q)
    (t : Rat) (lo : 0 ≤ t) (hi : t ≤ 1) : e.admissible (p.mix q t lo hi) := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  refine ⟨a.mix b t lo hi, ?_⟩
  intro g
  apply NNRat.ext
  rw [← FiniteMeasure.expectation_coe_integral, ← FiniteMeasure.expectation_coe_integral]
  let f := fun x => (g x : Rat)
  change (FinitePMF.map _ _).expectation f = (FinitePMF.mix _ _ _ _ _).expectation f
  rw [FinitePMF.expectation_map, FinitePMF.expectation_mix, FinitePMF.expectation_mix,
    ← ha.expectation_eq, ← hb.expectation_eq, FinitePMF.expectation_map, FinitePMF.expectation_map]

theorem admits_midpoint {law : FinitePMF Ω} (h : e.admissible law)
    {x : Ω} (hx : x ∈ e.states) : e.admissible (law.midpoint (.dirac x)) :=
  by
    unfold FinitePMF.midpoint
    apply e.admits_mix h (e.admits_dirac hx)

theorem data_midpoint {left right : FinitePMF Ω} (h : e.data left = e.data right) (x : Ω) :
    e.data (left.midpoint (.dirac x)) = e.data (right.midpoint (.dirac x)) := by
  funext i
  have hi : left.expectation (e.observe i) = right.expectation (e.observe i) := congrFun h i
  rw [data, data, FinitePMF.expectation_midpoint, FinitePMF.expectation_midpoint, hi]

theorem predict_eq {f : Ω → Rat} (a : e.Solved f) {law : FinitePMF Ω} (h : e.admissible law) :
    predict a.exhibit (e.data law) = law.expectation f := by
  obtain ⟨_, _, rfl, ok, rfl⟩ := a.holds
  exact ok law h

theorem distinguishes {f : Ω → Rat} (c : (target f).Conflict e.data e.admissible) :
    c.left.expectation f ≠ c.right.expectation f :=
  fun h => c.incompatible _ rfl h

@[trust_claim] theorem affine_correct (f : Ω → Rat) (a : Affine ι)
    (fit : ∀ x, a.eval (fun i => e.column i x) = f (e.states.get x))
    (law : FinitePMF Ω) (h : e.admissible law) :
    predict a (e.data law) = law.expectation f := by
  obtain ⟨p, same⟩ := h
  have read : withOne (e.data law) = fun i => p.expectation (e.column i) := by
    funext i
    cases i with
    | none => exact p.expectation_one.symm
    | some i =>
      exact (same.expectation_eq (e.observe i)).symm.trans (FinitePMF.expectation_map _ _ _)
  unfold predict
  rw [read, ← same.expectation_eq f, FinitePMF.expectation_map]
  exact (a.expectation p.measure e.column).trans (p.expectation_congr fit)

def prepare : Interpolation.Span e.column :=
  let labels := none :: e.labels.map some
  have complete : ∀ i, i ∈ labels := by
    rintro (_ | i)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, e.complete i, rfl⟩)
  let states := tabulate e.states.get
  let obs : Option ι → Vector e.states.length :=
    fun i x => withOne (fun j => e.observe j (states.get x)) i
  have eq : obs = e.column := by
    unfold obs states
    rw [tabulate_eq]
    rfl
  eq ▸ Interpolation.span obs labels complete

@[trust_claim] def solveWith (s : Interpolation.Span e.column) (f : Ω → Rat) : e.Decision f :=
  match s.solve (tabulate (fun x => f (e.states.get x))).get with
  | .formula a fit =>
    .identified ⟨a, e.admissible, predict a, rfl, e.affine_correct f a (by
      rw [tabulate_eq] at fit
      exact fit), rfl⟩
  | .separation v vanishes separates =>
    have balanced : v.dot (fun _ => 1) = 0 := vanishes none
    have ne : v.dot (fun x => f (e.states.get x)) ≠ 0 := by
      rw [tabulate_eq] at separates
      exact separates
    let pair := v.separate balanced ne
    .refuted {
      left := pair.left.map e.states.get
      right := pair.right.map e.states.get
      left_ok := e.admits _
      right_ok := e.admits _
      same := by
        funext i
        rw [data, data, FinitePMF.expectation_map, FinitePMF.expectation_map, pair.agree]
        exact vanishes (some i)
      incompatible := by
        intro w hl hr
        have same : (pair.left.map e.states.get).expectation f =
            (pair.right.map e.states.get).expectation f := Eq.trans (Eq.symm hl) hr
        rw [FinitePMF.expectation_map, FinitePMF.expectation_map, pair.agree] at same
        exact ne same }

@[trust_claim] def solve (f : Ω → Rat) : e.Decision f := e.solveWith e.prepare f

end Experiment

end RePPL.Inference.Observables
