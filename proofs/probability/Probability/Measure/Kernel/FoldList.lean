module

public import Probability.Measure.Kernel.Iteration.Basic
public import Probability.Measure.Kernel.Composition.Bind.Transport
public import Probability.Measure.AlmostEverywhere.Transport

set_option autoImplicit false

/-!
# The ordered kernel of a list

A list of elements and a step kernel at each element give one kernel: the step
at the first element, then the step at the next, to the end of the list
(`foldList`). The empty list is the identity kernel, and appending lists
composes their kernels.

`foldList_map_of_lumpsOn` reads the ordered kernel through a map. When each
step, followed by the map, is one fixed step on the image from the mapped
state, the ordered kernel followed by the map is that image step iterated once
per element. The image step need only match on a set of good image states that
it keeps almost surely, so the starting law need only be good almost surely.
This is the list form of `Lumps` (Iteration/Lumping.lean), restricted to a good
set.

`foldList_bind_of_summarizes` reads the ordered kernel through a statistic.
When each step sends the law at a statistic to a weight times the law at the
moved statistic (`Summarizes`), the ordered kernel sends it to the product of
the weights times the law at the final statistic. `bind_of_summarizes` states
the same for any kernel that runs the step once per element. When the law at
every valid statistic is a probability, the product of the weights is the total
mass of the start bound against the ordered kernel
(`mass_foldList_of_summarizes`), that is, the integral of the ordered kernel's
mass against the law at the start (`lintegral_mass_foldList_of_summarizes`).
-/

namespace Probability.Measure.Kernel

open Probability.Real

public section

universe u v w x

variable {α : Type u} {β : Type v} {γ : Type w} {space : Space α} {output : Space γ}

/-- The step at each element of the list in turn, first element first. -/
@[expose] noncomputable def foldList (step : β → Kernel space space) :
    List β → Kernel space space
  | [] => Kernel.deterministic (fun value => value) (MeasurableMap.identity space)
  | y :: ys => (step y).comp (foldList step ys)

theorem foldList_nil (step : β → Kernel space space) :
    foldList step [] =
      Kernel.deterministic (fun value => value) (MeasurableMap.identity space) :=
  rfl

theorem foldList_cons (step : β → Kernel space space) (y : β) (ys : List β) :
    foldList step (y :: ys) = (step y).comp (foldList step ys) :=
  rfl

/-- The kernel of an appended list runs the first list's kernel, then the
second's. -/
theorem foldList_append (step : β → Kernel space space) (xs ys : List β) :
    foldList step (xs ++ ys) = (foldList step xs).comp (foldList step ys) := by
  induction xs with
  | nil =>
      apply Kernel.ext
      intro input
      rw [List.nil_append, foldList_nil, comp_apply, deterministic_apply, Measure.dirac_bind]
  | cons x xs induction =>
      rw [List.cons_append, foldList_cons, foldList_cons, induction, comp_assoc]

/-- The kernel of a list with one more element runs the list's kernel, then the
step at the new element. -/
theorem foldList_snoc (step : β → Kernel space space) (xs : List β) (y : β) :
    foldList step (xs ++ [y]) = (foldList step xs).comp (step y) := by
  rw [foldList_append]
  congr 1
  apply Kernel.ext
  intro input
  rw [foldList_cons, foldList_nil, comp_apply, Measure.bind_deterministic, Measure.map_id]

theorem bind_foldList_nil (step : β → Kernel space space) (start : Measure space) :
    start.bind (foldList step []) = start := by
  rw [foldList_nil, Measure.bind_deterministic, Measure.map_id]

theorem bind_foldList_snoc (step : β → Kernel space space) (start : Measure space)
    (xs : List β) (y : β) :
    start.bind (foldList step (xs ++ [y])) = (start.bind (foldList step xs)).bind (step y) := by
  rw [foldList_snoc, Measure.bind_assoc]

/-- A relation between a model's law and a delivered law, kept by each step,
holds after the steps of every list. The relation may read the elements visited
so far, and the two laws may live on different spaces. -/
theorem foldList_relate {relate : List β → Measure space → Measure output → Prop}
    {model : β → Kernel space space} {delivered : β → Kernel output output}
    {modelStart : Measure space} {deliveredStart : Measure output}
    (initial : relate [] modelStart deliveredStart)
    (extend : ∀ visited y law draws, relate visited law draws →
      relate (visited ++ [y]) (law.bind (model y)) (draws.bind (delivered y)))
    (ys : List β) :
    relate ys (modelStart.bind (foldList model ys)) (deliveredStart.bind (foldList delivered ys)) := by
  have along : ∀ ys visited law draws, relate visited law draws →
      relate (visited ++ ys) (law.bind (foldList model ys)) (draws.bind (foldList delivered ys)) := by
    intro ys
    induction ys with
    | nil =>
        intro visited law draws holds
        rw [List.append_nil, bind_foldList_nil, bind_foldList_nil]
        exact holds
    | cons y ys induction =>
        intro visited law draws holds
        rw [List.append_cons, foldList_cons, foldList_cons, ← Measure.bind_assoc,
          ← Measure.bind_assoc]
        exact induction (visited ++ [y]) _ _ (extend visited y law draws holds)
  exact along ys [] modelStart deliveredStart initial

/-- What integrating `function` after the steps of a list gives at a state:
`function` itself after no steps, and after `y :: rest` the integral of the
value after `rest` against the step at `y`. -/
@[expose] noncomputable def foldListValue (step : β → Kernel space space) (function : α → ENNReal) :
    List β → α → ENNReal
  | [] => function
  | y :: ys => fun state => lintegral (step y state) (foldListValue step function ys)

theorem foldListValue_measurable (step : β → Kernel space space) {function : α → ENNReal}
    (measurable : ENNRealMeasurable space function) (ys : List β) :
    ENNRealMeasurable space (foldListValue step function ys) := by
  induction ys with
  | nil => exact measurable
  | cons y ys induction => exact (step y).lintegral_measurable induction

/-- Integrating after the steps of a list is integrating the backward value
against the starting law. -/
theorem lintegral_foldList (step : β → Kernel space space) {function : α → ENNReal}
    (measurable : ENNRealMeasurable space function) (ys : List β) (start : Measure space) :
    lintegral (start.bind (foldList step ys)) function =
      lintegral start (foldListValue step function ys) := by
  induction ys generalizing start with
  | nil => rw [bind_foldList_nil]; rfl
  | cons y ys induction =>
      rw [foldList_cons, ← Measure.bind_assoc, induction,
        Measure.lintegral_bind _ _ (foldListValue_measurable step measurable ys)]
      rfl

/-- The ordered kernel of a list, followed by a map, is the image step iterated
once per element, from the mapped starting law. Each step must match the image
step at every state whose image is good, and the image step must keep good
states good almost surely. -/
theorem foldList_map_of_lumpsOn {step : β → Kernel space space} {reduce : α → γ}
    (reduceMeasurable : MeasurableMap space output reduce) {outputStep : Kernel output output}
    {good : γ → Prop} (goodMeasurable : output.Measurable good)
    (lumps : ∀ y state, good (reduce state) →
      (step y state).map reduce reduceMeasurable = outputStep (reduce state))
    (keeps : ∀ image, good image → (outputStep image).AE good)
    (ys : List β) (start : Measure space) (startGood : start.AE fun state => good (reduce state)) :
    (start.bind (foldList step ys)).map reduce reduceMeasurable =
      (start.map reduce reduceMeasurable).bind (iterate outputStep ys.length) := by
  induction ys generalizing start with
  | nil =>
      rw [foldList_nil, Measure.bind_deterministic, Measure.map_id, List.length_nil, iterate_zero,
        Measure.bind_deterministic, Measure.map_id]
  | cons y ys induction =>
      have stepGood : ∀ state, good (reduce state) →
          (step y state).AE fun next => good (reduce next) := fun state holds =>
        Measure.AE.of_map reduce reduceMeasurable
          (lumps y state holds ▸ keeps (reduce state) holds)
      have nextGood : (start.bind (step y)).AE fun state => good (reduce state) :=
        Measure.ae_bind (space.complement (reduceMeasurable goodMeasurable)) startGood stepGood
      have imaged : (start.bind (step y)).map reduce reduceMeasurable =
          (start.map reduce reduceMeasurable).bind outputStep := by
        rw [Measure.map_bind, Measure.bind_map]
        apply Measure.bind_congr_ae
        exact startGood.mono fun state holds => lumps y state holds
      rw [foldList_cons, ← Measure.bind_assoc, induction (start.bind (step y)) nextGood, imaged,
        Measure.bind_assoc, List.length_cons, iterate_succ]

/-- Each step sends the law at a valid statistic to a weight times the law at
the moved statistic, and moving keeps a statistic valid. -/
structure Summarizes {σ : Type x} (relate : σ → Measure space) (valid : σ → Prop)
    (step : β → Kernel space space) (move : σ → β → σ) (weight : σ → β → ENNReal) : Prop where
  keeps : ∀ s y, valid s → valid (move s y)
  law : ∀ s y, valid s →
    (relate s).bind (step y) = Measure.smul (weight s y) (relate (move s y))

variable {σ : Type x} {relate : σ → Measure space} {valid : σ → Prop}
  {step : β → Kernel space space} {move : σ → β → σ} {weight : σ → β → ENNReal}

/-- A kernel that runs a summarized step once per element sends the law at a
valid statistic to the product of the weights times the law at the final
statistic. The run, the product and the final statistic are given by their
equations, so a caller's own definitions are used as written. -/
theorem bind_of_summarizes (summarizes : Summarizes relate valid step move weight)
    {run : List β → Kernel space space}
    (run_nil : run [] = Kernel.deterministic (fun value => value) (MeasurableMap.identity space))
    (run_cons : ∀ y ys, run (y :: ys) = (step y).comp (run ys))
    {along : σ → List β → ENNReal} (along_nil : ∀ s, along s [] = ENNReal.one)
    (along_cons : ∀ s y ys, along s (y :: ys) = ENNReal.mul (weight s y) (along (move s y) ys))
    {final : σ → List β → σ} (final_nil : ∀ s, final s [] = s)
    (final_cons : ∀ s y ys, final s (y :: ys) = final (move s y) ys) :
    ∀ ys {s}, valid s →
      (relate s).bind (run ys) = Measure.smul (along s ys) (relate (final s ys)) := by
  intro ys
  induction ys with
  | nil =>
      intro s _
      rw [run_nil, Measure.bind_deterministic, Measure.map_id, along_nil, final_nil,
        Measure.one_smul]
  | cons y ys induction =>
      intro s holds
      rw [run_cons, ← Measure.bind_assoc, summarizes.law s y holds, Measure.smul_bind,
        induction (summarizes.keeps s y holds), Measure.smul_smul, along_cons, final_cons]

/-- The ordered kernel of a list sends the law at a valid statistic to the
product of the weights times the law at the final statistic. -/
theorem foldList_bind_of_summarizes (summarizes : Summarizes relate valid step move weight)
    {along : σ → List β → ENNReal} (along_nil : ∀ s, along s [] = ENNReal.one)
    (along_cons : ∀ s y ys, along s (y :: ys) = ENNReal.mul (weight s y) (along (move s y) ys))
    {final : σ → List β → σ} (final_nil : ∀ s, final s [] = s)
    (final_cons : ∀ s y ys, final s (y :: ys) = final (move s y) ys) :
    ∀ ys {s}, valid s →
      (relate s).bind (foldList step ys) = Measure.smul (along s ys) (relate (final s ys)) :=
  bind_of_summarizes summarizes (foldList_nil step) (foldList_cons step) along_nil along_cons
    final_nil final_cons

/-- When the law at every valid statistic is a probability, the product of the
weights along a list is the total mass of the law at the start bound against
the ordered kernel. -/
theorem mass_foldList_of_summarizes (summarizes : Summarizes relate valid step move weight)
    (probability : ∀ s, valid s → Measure.IsProbability (relate s))
    {along : σ → List β → ENNReal} (along_nil : ∀ s, along s [] = ENNReal.one)
    (along_cons : ∀ s y ys, along s (y :: ys) = ENNReal.mul (weight s y) (along (move s y) ys))
    (ys : List β) {s : σ} (holds : valid s) :
    (relate s).bind (foldList step ys) Set.univ = along s ys := by
  have reaches : ∀ (ys : List β) (s : σ), valid s → valid (ys.foldl move s) := by
    intro ys
    induction ys with
    | nil => exact fun _ holds => holds
    | cons y ys induction => exact fun s holds => induction (move s y) (summarizes.keeps s y holds)
  rw [foldList_bind_of_summarizes summarizes along_nil along_cons
      (final := fun s ys => ys.foldl move s) (fun _ => rfl) (fun _ _ _ => rfl) ys holds,
    Measure.smul_apply_measurable _ _ space.univ, (probability _ (reaches ys s holds)).univ_eq_one,
    ENNReal.mul_one]

/-- The product of the weights along a list is the integral, against the law
at the start, of the ordered kernel's total mass. -/
theorem lintegral_mass_foldList_of_summarizes
    (summarizes : Summarizes relate valid step move weight)
    (probability : ∀ s, valid s → Measure.IsProbability (relate s))
    {along : σ → List β → ENNReal} (along_nil : ∀ s, along s [] = ENNReal.one)
    (along_cons : ∀ s y ys, along s (y :: ys) = ENNReal.mul (weight s y) (along (move s y) ys))
    (ys : List β) {s : σ} (holds : valid s) :
    Probability.Measure.lintegral (relate s) (fun value => foldList step ys value Set.univ) =
      along s ys := by
  rw [← Measure.bind_apply _ _ space.univ]
  exact mass_foldList_of_summarizes summarizes probability along_nil along_cons ys holds

end

end Probability.Measure.Kernel
