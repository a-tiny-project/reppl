module

public import RePPL.Inference.Core.Identification
public import Probability.Linear.Rational.Closure
public import Probability.Linear.Rational.Observable
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Observables

open Probability.Discrete Probability.Linear.Rational RePPL.Inference.Core

variable {n k m r : Nat}

structure Dynamics (n k m : Nat) where
  step : Fin k → Fin n → FiniteMeasure (Fin n)
  observe : Matrix m n

structure Recurrence (r k m : Nat) where
  step : Fin k → Matrix r r
  observe : Matrix m r

namespace Recurrence

variable (a : Recurrence r k m)

def advance (x : Vector r) (action : Fin k) : Vector r :=
  (a.step action).apply x

def run (x : Vector r) (word : List (Fin k)) : Table r Rat :=
  word.foldl (fun state action => tabulate (a.advance state.get action)) (tabulate x)

theorem run_cons (x : Vector r) (action : Fin k) (word : List (Fin k)) :
    a.run x (action :: word) = a.run (a.advance x action) word := by
  simp only [run, List.foldl_cons, tabulate_eq]

def evaluate (x : Vector r) (word : List (Fin k)) : Table m Rat :=
  let state := a.run x word
  tabulate (a.observe.apply state.get)

def predict (x : Vector r) (word : List (Fin k)) : Vector m :=
  (a.evaluate x word).get

@[implicit_reducible] def delivery (r k m : Nat) :
    Request.Interface (Vector r → List (Fin k) → Vector m) :=
  ⟨Recurrence r k m, fun a f => a.predict = f⟩

end Recurrence

namespace Dynamics

variable (d : Dynamics n k m)

abbrev Law (n : Nat) := FiniteMeasure (Fin n)

def rollout (μ : Law n) (word : List (Fin k)) : Law n :=
  word.foldl (fun ν a => ν.bind (d.step a)) μ

def future (μ : Law n) (word : List (Fin k)) : Vector m :=
  fun j => (d.rollout μ word).expectation (d.observe j)

def pull (a : Fin k) (f : Vector n) : Vector n :=
  fun x => (d.step a x).expectation f

def backward (word : List (Fin k)) (f : Vector n) : Table n Rat :=
  word.foldr (fun a t => tabulate (d.pull a t.get)) (tabulate f)

@[simp] theorem backward_eq (word : List (Fin k)) (f : Vector n) :
    (d.backward word f).get = word.foldr d.pull f := by
  induction word with
  | nil => exact tabulate_eq _
  | cons a w ih =>
    change (tabulate (d.pull a (d.backward w f).get)).get = _
    rw [tabulate_eq, ih]
    rfl

def test (word : List (Fin k)) (j : Fin m) : Vector n :=
  word.foldr d.pull (d.observe j)

theorem expect_pull (a : Fin k) (f : Vector n) (μ : Law n) :
    μ.expectation (d.pull a f) = (μ.bind (d.step a)).expectation f := by
  exact (FiniteMeasure.expectation_bind μ (d.step a) f).symm

theorem expect_fold (word : List (Fin k)) (f : Vector n) (μ : Law n) :
    μ.expectation (word.foldr d.pull f) = (d.rollout μ word).expectation f := by
  induction word generalizing μ with
  | nil => rfl
  | cons a w ih =>
    change μ.expectation (d.pull a (w.foldr d.pull f)) =
      (d.rollout (μ.bind (d.step a)) w).expectation f
    rw [expect_pull, ih]

@[trust_claim] theorem expect_test (word : List (Fin k)) (j : Fin m) (μ : Law n) :
    μ.expectation (d.test word j) = d.future μ word j :=
  d.expect_fold _ _ _

structure Probe where
  word : List (Fin k)
  output : Fin m
  value : Vector n
  valid : value = d.test word output

def seed (i : Fin m) : d.Probe :=
  ⟨[], i, (tabulate (d.observe i)).get, tabulate_eq _⟩

def prepend (a : Fin k) (p : d.Probe) : d.Probe :=
  ⟨a :: p.word, p.output, (tabulate (d.pull a p.value)).get, by rw [tabulate_eq, p.valid]; rfl⟩

def moves := (List.finRange k).map d.prepend
def seeds := (List.finRange m).map d.seed

def basis : Interpolation d.Probe n :=
  Interpolation.closure Probe.value d.moves d.seeds

@[trust_claim] theorem rank_le : d.basis.rows.length ≤ n :=
  (Interpolation.closure_spec Probe.value d.moves d.seeds).2

theorem outputs (j : Fin m) : d.basis.Covers Probe.value (d.observe j) := by
  have fit : d.basis.Covers Probe.value (d.seed j).value :=
    (Interpolation.closure_spec Probe.value d.moves d.seeds).1 _ <|
      .inl (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
  simpa only [seed, tabulate_eq] using fit

theorem stable (a : Fin k) (i : Fin d.basis.rows.length) :
    d.basis.Covers Probe.value (d.pull a (d.basis.rows.get i).1.value) := by
  have fit := (Interpolation.closure_spec Probe.value d.moves d.seeds).1
    (d.prepend a (d.basis.rows.get i).1) <|
    .inr ⟨(d.basis.rows.get i).1, List.mem_map.mpr ⟨_, d.basis.rows.get_mem i, rfl⟩,
      d.prepend a, List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩, rfl⟩
  simp only [prepend, tabulate_eq] at fit
  exact fit

def read (p : Fin r → d.Probe) (μ : Law n) : Vector r :=
  fun i => μ.expectation (p i).value

structure Plan where
  size : Nat
  probes : Fin size → d.Probe
  machine : Recurrence size k m
  update : ∀ μ a, machine.advance (d.read probes μ) a = d.read probes (μ.bind (d.step a))
  output : ∀ μ j, machine.observe.apply (d.read probes μ) j = μ.expectation (d.observe j)

@[trust_claim] def compile : d.Plan :=
  let b := d.basis
  let probes := (tabulate fun i => (b.rows.get i).1).get
  let machine : Recurrence b.rows.length k m :=
    ⟨(tabulate fun a => (tabulate fun i =>
       (tabulate (b.coordinates (d.pull a (probes i).value))).get).get).get,
     (tabulate fun j => (tabulate (b.coordinates (d.observe j))).get).get⟩
  ⟨b.rows.length, probes, machine,
    by
      intro μ a
      funext i
      simp only [machine, Recurrence.advance, read, tabulate_eq, probes]
      rw [← expect_pull]
      exact b.coordinates_apply Probe.value (d.stable a i) μ,
    by
      intro μ j
      simp only [machine, tabulate_eq, probes]
      exact b.coordinates_apply Probe.value (d.outputs j) μ⟩

theorem size_le : d.compile.size ≤ n := d.rank_le

abbrev query := (Algebra.exactLawRequest (W := List (Fin k) → Vector m)
  Request.Interface.unread).pullback d.future

namespace Plan

variable {d} (p : d.Plan)

def initial (μ : Law n) := d.read p.probes μ

def extract (answers : List (Fin k) → Vector m) : Vector p.size :=
  fun i => answers (p.probes i).word (p.probes i).output

theorem extract_future (μ : Law n) : p.extract (d.future μ) = p.initial μ := by
  funext i
  simp only [extract, initial, read, (p.probes i).valid, expect_test]

@[trust_claim] theorem run_eq (μ : Law n) (word : List (Fin k)) :
    (p.machine.run (p.initial μ) word).get = p.initial (d.rollout μ word) := by
  induction word generalizing μ with
  | nil => exact tabulate_eq _
  | cons a w ih =>
    rw [Recurrence.run_cons]
    change (p.machine.run (p.machine.advance (d.read p.probes μ) a) w).get =
      p.initial (d.rollout (μ.bind (d.step a)) w)
    rw [p.update]
    exact ih _

@[trust_claim] theorem correct (μ : Law n) : p.machine.predict (p.initial μ) = d.future μ := by
  funext word j
  unfold Recurrence.predict Recurrence.evaluate
  rw [tabulate_eq, run_eq]
  exact p.output _ _

@[trust_claim] theorem same_iff (μ ν : Law n) :
    p.initial μ = p.initial ν ↔ d.future μ = d.future ν := by
  constructor
  · intro h
    rw [← p.correct μ, ← p.correct ν, h]
  · intro h
    rw [← p.extract_future μ, ← p.extract_future ν, h]

@[trust_claim] theorem determines {D : Type} (data : Law n → D) (admissible : Law n → Prop) :
    d.query.Identifiable data admissible ↔
      ∃ init : D → Vector p.size, ∀ μ, admissible μ → init (data μ) = p.initial μ := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨p.extract ∘ f, fun μ hμ => ?_⟩
    exact (congrArg p.extract (hf μ hμ)).trans (p.extract_future μ)
  · rintro ⟨init, hi⟩
    refine ⟨p.machine.predict ∘ init, fun μ hμ => ?_⟩
    exact (congrArg p.machine.predict (hi μ hμ)).trans (p.correct μ)

@[trust_claim] def answer :
    Answer (Answer.identitySubject (Law n → Prop))
      (d.query.identify p.initial (Recurrence.delivery p.size k m)) (fun _ => True) :=
  ⟨p.machine, _, p.machine.predict, rfl, fun μ _ => p.correct μ, rfl⟩

end Plan

structure Omission (i : Fin d.compile.size) where
  left : Law n
  right : Law n
  agree : ∀ j, i ≠ j → d.compile.initial left j = d.compile.initial right j
  differ :
    let t := d.compile.probes i
    d.future left t.word t.output ≠ d.future right t.word t.output

@[trust_claim] def omission (i : Fin d.compile.size) : d.Omission i :=
  let v := (d.basis.rows.get i).2
  let μ := v.positiveMeasure
  let ν := Vector.positiveMeasure fun j => -v j
  have delta (j : Fin d.compile.size) :
      d.compile.initial μ j - d.compile.initial ν j = if i = j then 1 else 0 := by
    have h : d.compile.probes = fun l : Fin d.basis.rows.length => (d.basis.rows.get l).1 :=
      tabulate_eq _
    unfold Plan.initial read
    unfold μ ν
    rw [h, Vector.positive_difference]
    exact (Interpolation.closure_dual Probe.value d.moves d.seeds).delta i j
  ⟨μ, ν, by
    intro j ne
    have h := delta j
    rw [ite_eq_right ne] at h
    grind, by
    have h := delta i
    rw [ite_eq_left rfl, ← d.compile.extract_future, ← d.compile.extract_future] at h
    unfold Plan.extract at h
    dsimp only
    grind⟩

end Dynamics

end RePPL.Inference.Observables
