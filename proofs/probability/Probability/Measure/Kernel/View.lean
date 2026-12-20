module

public import Probability.Measure.Kernel.PrefixFold
public import Probability.Measure.Kernel.Square

set_option autoImplicit false

namespace Probability.Measure

public section

@[expose] def Settles {α : Type} {space : Space α} (measure : Measure space) (holds : α → Prop) : Prop :=
  ∀ {β : Type} {target : Space β} (first second : Kernel space target),
    (∀ value, holds value → first value = second value) → measure.bind first = measure.bind second

theorem settles_dirac {α : Type} {space : Space α} {point : α} {holds : α → Prop}
    (here : holds point) : Settles (Measure.dirac space point) holds := by
  intro β target first second agree
  rw [Measure.dirac_bind, Measure.dirac_bind]
  exact agree point here

theorem settles_of_ae {α : Type} {space : Space α} {measure : Measure space} {holds : α → Prop}
    (almost : measure.AE holds) : Settles measure holds := by
  intro β target first second agree
  exact Measure.bind_congr_ae _ (almost.mono fun value here => agree value here)

theorem settles_bind {α γ : Type} {space : Space α} {result : Space γ} {measure : Measure space}
    {kernel : Kernel space result} {good : α → Prop} {holds : γ → Prop}
    (settled : Settles measure good) (each : ∀ value, good value → Settles (kernel value) holds) :
    Settles (measure.bind kernel) holds := by
  intro β target first second agree
  rw [Measure.bind_assoc, Measure.bind_assoc]
  exact settled _ _ fun value here => by
    rw [Kernel.comp_apply, Kernel.comp_apply]
    exact each value here first second agree

theorem settles_smul_dirac {α : Type} {space : Space α} {factor : Probability.Real.ENNReal} {point : α}
    {holds : α → Prop} (here : factor ≠ Probability.Real.ENNReal.zero → holds point) :
    Settles (Measure.smul factor (Measure.dirac space point)) holds := by
  intro β target first second agree
  by_cases zero : factor = Probability.Real.ENNReal.zero
  · subst zero
    rw [Measure.zero_smul, Measure.zero_bind, Measure.zero_bind]
  · rw [Measure.smul_bind, Measure.smul_bind, Measure.dirac_bind, Measure.dirac_bind,
      agree point (here zero)]

structure KernelView {ρ α : Type} (represented : Space ρ) (abstract : Space α) where
  read : Kernel represented abstract
  markov : ∀ value, Measure.IsProbability (read value)

@[expose] noncomputable def KernelView.ofMap {ρ α : Type} {represented : Space ρ}
    {abstract : Space α} (read : ρ → α) (measurable : MeasurableMap represented abstract read) :
    KernelView represented abstract where
  read := Kernel.deterministic read measurable
  markov := fun value => by
    rw [Kernel.deterministic_apply]
    exact Measure.IsProbability.dirac abstract (read value)

@[expose] def KernelCommutes {ρ σ α β : Type} {readIn : Space ρ} {readOut : Space σ}
    {abstractIn : Space α} {abstractOut : Space β}
    (input : KernelView readIn abstractIn) (output : KernelView readOut abstractOut)
    (represented : Kernel readIn readOut) (abstract : Kernel abstractIn abstractOut) : Prop :=
  Over input.read output.read represented abstract

@[expose] def KernelView.Relates {ρ α : Type} {represented : Space ρ} {abstract : Space α}
    (view : KernelView represented abstract) (law : Measure represented)
    (target : Measure abstract) : Prop :=
  law.bind view.read = target

theorem KernelView.Relates.mass {ρ α : Type} {represented : Space ρ} {abstract : Space α}
    {view : KernelView represented abstract} {law : Measure represented}
    {target : Measure abstract} (relates : view.Relates law target) :
    target Set.univ = law Set.univ := by
  have constant : (fun value => view.read value Set.univ) = fun _ => Probability.Real.ENNReal.one :=
    funext fun value => (view.markov value).univ_eq_one
  unfold KernelView.Relates at relates
  subst relates
  rw [Measure.bind_apply _ _ abstract.univ, constant, lintegral_const, Probability.Real.ENNReal.one_mul]

theorem KernelCommutes.prefixFold {ρ α β : Type} {represented : Space ρ} {abstract : Space α}
    {read : List β → KernelView represented abstract}
    {step : List β → β → Kernel represented represented}
    {move : List β → β → Kernel abstract abstract}
    (square : ∀ visited y,
      KernelCommutes (read visited) (read (visited ++ [y])) (step visited y) (move visited y))
    (rows visited : List β) :
    KernelCommutes (read visited) (read (visited ++ rows))
      (Kernel.prefixFold step visited rows) (Kernel.prefixFold move visited rows) := by
  induction rows generalizing visited with
  | nil =>
      rw [List.append_nil]
      unfold KernelCommutes
      apply Kernel.ext
      intro value
      rw [Kernel.comp_apply, Kernel.comp_apply, Kernel.prefixFold_nil, Kernel.prefixFold_nil,
        Measure.bind_deterministic, Kernel.deterministic_apply, Measure.dirac_bind, Measure.map_id]
  | cons y rows induction =>
      have next := induction (visited ++ [y])
      rw [List.append_assoc, List.singleton_append] at next
      exact Over.comp (square visited y) next

theorem KernelCommutes.fold_guarded {ρ α β : Type} {represented : Space ρ} {abstract : Space α}
    {read : List β → KernelView represented abstract}
    {step : List β → β → Kernel represented represented}
    {move : List β → β → Kernel abstract abstract}
    {Good : List β → List β → ρ → Prop} (rows : List β)
    {initial : Measure represented} {abstractStart : Measure abstract}
    (start : abstractStart = initial.bind (read []).read)
    (settled : Settles initial (Good [] rows))
    (square : ∀ visited y remaining value, rows = visited ++ y :: remaining →
      Good visited (y :: remaining) value →
      (step visited y value).bind (read (visited ++ [y])).read =
        ((read visited).read value).bind (move visited y))
    (keeps : ∀ visited y remaining value, rows = visited ++ y :: remaining →
      Good visited (y :: remaining) value →
      Settles (step visited y value) (Good (visited ++ [y]) remaining)) :
    (initial.bind (Kernel.prefixFold step [] rows)).bind (read rows).read =
        abstractStart.bind (Kernel.prefixFold move [] rows) ∧
      Settles (initial.bind (Kernel.prefixFold step [] rows)) (Good rows []) := by
  have related := Kernel.prefixFold_relate
    (relate := fun visited law draws => ∀ remaining, rows = visited ++ remaining →
      draws = law.bind (read visited).read ∧ Settles law (Good visited remaining))
    (model := step) (delivered := move) rows
    (modelStart := initial) (deliveredStart := abstractStart)
    (fun remaining path => by
      have whole : rows = remaining := path
      subst whole
      exact ⟨start, settled⟩)
    (fun visited y nextRemaining law draws path holds remaining extended => by
      have longer : rows = visited ++ y :: remaining := by
        rw [extended, List.append_assoc, List.singleton_append]
      obtain ⟨same, lawSettled⟩ := holds (y :: remaining) longer
      subst same
      refine ⟨?_, settles_bind lawSettled fun value good =>
        keeps visited y remaining value longer good⟩
      rw [Measure.bind_assoc, Measure.bind_assoc]
      refine lawSettled _ _ fun value good => ?_
      rw [Kernel.comp_apply, Kernel.comp_apply]
      exact (square visited y remaining value longer good).symm)
  have final := related [] (List.append_nil rows).symm
  exact ⟨final.1.symm, final.2⟩

theorem map_foldList_guarded {ρ α β : Type} {represented : Space ρ} {abstract : Space α}
    {read : List β → ρ → α} {measurable : ∀ visited, MeasurableMap represented abstract (read visited)}
    {step : β → Kernel represented represented} {move : β → Kernel abstract abstract}
    {Good : List β → List β → ρ → Prop} (rows : List β)
    {initial : Measure represented} {abstractStart : Measure abstract}
    (start : abstractStart = initial.map (read []) (measurable []))
    (settled : Settles initial (Good [] rows))
    (square : ∀ visited y remaining value, rows = visited ++ y :: remaining →
      Good visited (y :: remaining) value →
      (step y value).map (read (visited ++ [y])) (measurable _) = move y (read visited value))
    (keeps : ∀ visited y remaining value, rows = visited ++ y :: remaining →
      Good visited (y :: remaining) value →
      Settles (step y value) (Good (visited ++ [y]) remaining)) :
    (initial.bind (Kernel.foldList step rows)).map (read rows) (measurable rows) =
        abstractStart.bind (Kernel.foldList move rows) ∧
      Settles (initial.bind (Kernel.foldList step rows)) (Good rows []) := by
  have general := KernelCommutes.fold_guarded
    (read := fun visited => KernelView.ofMap (read visited) (measurable visited))
    (step := fun _ y => step y) (move := fun _ y => move y) (Good := Good) rows
    (initial := initial) (abstractStart := abstractStart)
    (by simpa only [KernelView.ofMap, Measure.bind_deterministic] using start)
    settled
    (fun visited y remaining value path good => by
      simp only [KernelView.ofMap, Measure.bind_deterministic, Kernel.deterministic_apply,
        Measure.dirac_bind]
      exact square visited y remaining value path good)
    keeps
  simp only [KernelView.ofMap, Measure.bind_deterministic, Kernel.prefixFold_of_row] at general
  exact general

theorem map_foldList_of_squares {ρ α β : Type} {represented : Space ρ} {abstract : Space α}
    {read : List β → ρ → α} {measurable : ∀ visited, MeasurableMap represented abstract (read visited)}
    {step : β → Kernel represented represented} {move : β → Kernel abstract abstract}
    (rows : List β) {initial : Measure represented} {abstractStart : Measure abstract}
    (start : abstractStart = initial.map (read []) (measurable []))
    (square : ∀ visited y remaining value, rows = visited ++ y :: remaining →
      (step y value).map (read (visited ++ [y])) (measurable _) = move y (read visited value)) :
    (initial.bind (Kernel.foldList step rows)).map (read rows) (measurable rows) =
      abstractStart.bind (Kernel.foldList move rows) :=
  (map_foldList_guarded (Good := fun _ _ _ => True) rows start
    (fun _ _ agree => congrArg (Measure.bind initial) (Kernel.ext fun value => agree value trivial))
    (fun visited y remaining value path _ => square visited y remaining value path)
    (fun _ y _ value _ _ _ _ _ _ agree =>
      congrArg (Measure.bind (step y value)) (Kernel.ext fun next => agree next trivial))).1

end

end Probability.Measure
