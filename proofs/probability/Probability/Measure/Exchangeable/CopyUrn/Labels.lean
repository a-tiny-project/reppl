module

public import Probability.Measure.Exchangeable.CopyUrn
import Probability.Measure.Integral.Density.Atoms
import Probability.Measure.Kernel.Composition.Bind.Core

set_option autoImplicit false

namespace Probability.Measure.Exchangeable.CopyUrn

public section

open Probability.Real Probability.Real.Construction.Dedekind
open Probability.Measure.Kernel Probability.Measure.Exchangeable.PitmanYor
open Probability.Countable.Pair
open scoped Probability.Real.Grind

universe u w

attribute [local instance] Classical.propDecidable

theorem zeroDiscountRegime {α : selection.Carrier} (positive : 0 < α) : InfinitePY α 0 := by
  unfold InfinitePY
  grind

theorem pyLaw_singleton {α : selection.Carrier} (regime : InfinitePY α 0)
    (n : Nat) (history : Fin n → Nat) :
    (pyUrn α 0).law (pySampled regime) (pyUrn α 0).init n (Set.singleton history) =
      if Valid (toList history) then ENNReal.ofReal (eppf α 0 (toList history)) else ENNReal.zero := by
  have atoms : ∀ a, (pySampled regime).base (Set.singleton a) = ENNReal.one :=
    fun a => Measure.counting_singleton a
  rw [Urn.law_eq_density (pySampled regime) (pySampled regime).valid_init,
    Measure.withDensity_singleton _ _ (historySpace_nat_measurable n _),
    Urn.power_singleton _ _ atoms, ENNReal.mul_one]
  by_cases valid : Valid (toList history)
  · rw [ite_eq_left valid]
    exact py_chain regime valid
  · rw [ite_eq_right valid]
    apply Classical.byContradiction
    intro positive
    exact valid (py_valid regime positive)

theorem rootPattern_pyLaw {α : selection.Carrier} (positive : 0 < α)
    {pointers : Measure Pointers} (product : Pi.IsProduct pointers (urnPointer α))
    {n : Nat} (keys : Fin n → Nat) (injective : Function.Injective keys) :
    pointers.map (rootPattern keys) (rootPattern_measurable keys) =
      (pyUrn α 0).law (pySampled (zeroDiscountRegime positive)) (pyUrn α 0).init n := by
  apply Measure.ext_of_atoms (encodeTuple n) (encodeTuple_injective n)
    (fun _ => historySpace_nat_measurable n _)
  intro history
  rw [rootPattern_singleton positive product keys injective, pyLaw_singleton]

@[expose] noncomputable def labelReadKernel {β : Type w} {target : Space β}
    (fresh : Measure (Space.pi fun _ : Nat => target)) (n : Nat) :
    Kernel (historySpace (Space.discrete Nat) n) (Space.pi fun _ : Fin n => target) where
  toFun := fun history => fresh.map (fun point position => point (history position))
    (Space.pi_reindex (fun _ : Nat => target) history)
  measurable := fun _ => history_ennrealMeasurable _

theorem labelValues_measurable {β : Type w} {target : Space β} (n : Nat) :
    MeasurableMap
      (Space.product (historySpace (Space.discrete Nat) n) (Space.pi fun _ : Nat => target))
      (Space.pi fun _ : Fin n => target) (fun pair position => pair.2 (pair.1 position)) :=
  Space.pi_measurable fun position =>
    MeasurableMap.comp
      (MeasurableMap.uncurry_of_countable_first (source := Space.pi fun _ : Nat => target)
        (target := target) id (fun _ _ equal => equal)
        (function := fun index (values : Nat → β) => values index)
        fun index => Space.coordinate_measurable (fun _ : Nat => target) index)
      (Space.pair_measurable
        (MeasurableMap.comp (Space.coordinate_measurable (fun _ : Fin n => Space.discrete Nat) position)
          (Space.first_measurable _ _)) (Space.second_measurable _ _))

@[expose] noncomputable def freshReadKernel {β : Type w} {target : Space β} {n : Nat}
    (labels : Measure (historySpace (Space.discrete Nat) n)) (finite : Measure.SFinite labels) :
    Kernel (Space.pi fun _ : Nat => target) (Space.pi fun _ : Fin n => target) where
  toFun := fun values => labels.map (fun history position => values (history position))
    (fun _ => historySpace_nat_measurable n _)
  measurable := by
    intro set measurable
    have joint : MeasurableMap
        (Space.product (Space.pi fun _ : Nat => target) (historySpace (Space.discrete Nat) n))
        (Space.pi fun _ : Fin n => target) (fun pair position => pair.1 (pair.2 position)) :=
      MeasurableMap.comp (labelValues_measurable (target := target) n)
      (Space.swap_measurable (Space.pi fun _ : Nat => target) (historySpace (Space.discrete Nat) n))
    have sectionMeasurable := Kernel.section_apply_measurable
      (Kernel.const (Space.pi fun _ : Nat => target) labels)
      (Kernel.IsSFinite.const _ finite) (joint measurable)
    have equal : (fun (values : Nat → β) =>
        (labels.map (middle := Space.pi fun _ : Fin n => target)
          (fun history position => values (history position))
          (fun _ => historySpace_nat_measurable n _)) set) =
        (fun values => labels (fun history => set (fun position => values (history position)))) := by
      funext values
      exact Measure.map_apply _ _ _ measurable
    rw [equal]
    exact sectionMeasurable

theorem swap_labels {β : Type w} {target : Space β} {n : Nat}
    (labels : Measure (historySpace (Space.discrete Nat) n))
    (fresh : Measure (Space.pi fun _ : Nat => target))
    (labelsFinite : Measure.SFinite labels) (freshFinite : Measure.SFinite fresh) :
    labels.bind (labelReadKernel fresh n) = fresh.bind (freshReadKernel labels labelsFinite) := by
  have joint : MeasurableMap
      (Space.product (historySpace (Space.discrete Nat) n) (Space.pi fun _ : Nat => target))
      (Space.pi fun _ : Fin n => target) (fun pair position => pair.2 (pair.1 position)) :=
    labelValues_measurable n
  calc
    _ = (Measure.prod labels fresh freshFinite).map
        (fun pair position => pair.2 (pair.1 position)) joint := by
      apply Measure.ext
      intro set measurable
      rw [Measure.bind_apply _ _ measurable, Measure.map_apply _ _ _ measurable,
        Measure.prod_apply _ _ _ (joint measurable)]
      apply lintegral_congr
      intro history
      exact Measure.map_apply fresh (fun values position => values (history position))
        (Space.pi_reindex (fun _ : Nat => target) history) measurable
    _ = ((Measure.prod fresh labels labelsFinite).map (fun pair => (pair.2, pair.1))
        (Space.swap_measurable _ _)).map
        (fun pair position => pair.2 (pair.1 position)) joint := by
      rw [Measure.prod_swap freshFinite labelsFinite]
    _ = _ := by
      rw [Measure.map_comp]
      apply Measure.ext
      intro set measurable
      rw [Measure.map_apply _ _ _ measurable,
        Measure.prod_apply _ _ _ ((MeasurableMap.comp joint (Space.swap_measurable _ _)) measurable),
        Measure.bind_apply _ _ measurable]
      apply lintegral_congr
      intro values
      exact (Measure.map_apply labels (fun history position => values (history position))
        (fun _ => historySpace_nat_measurable n _) measurable).symm

theorem reads_mixture {β : Type w} {target : Space β}
    {pointers : Measure Pointers} {law : Measure target}
    {fresh : Measure (Space.pi fun _ : Nat => target)}
    (freshProduct : Pi.IsProduct fresh fun _ => law) (freshFinite : Measure.SFinite fresh)
    {n : Nat} (keys : Fin n → Nat) :
    (Measure.prod pointers fresh freshFinite).map
        (fun pair position => pair.2 (nroot pair.1 (keys position))) (reads_measurable keys) =
      (pointers.map (rootPattern keys) (rootPattern_measurable keys)).bind (labelReadKernel fresh n) := by
  apply Measure.ext
  intro set measurable
  rw [Measure.bind_apply _ _ measurable]
  exact reads_mixture_apply freshProduct freshFinite keys set measurable

theorem reads_pyMixture {β : Type w} {target : Space β} {α : selection.Carrier}
    (positive : 0 < α) {pointers : Measure Pointers}
    (product : Pi.IsProduct pointers (urnPointer α))
    {law : Measure target} {fresh : Measure (Space.pi fun _ : Nat => target)}
    (freshProduct : Pi.IsProduct fresh fun _ => law) (freshFinite : Measure.SFinite fresh)
    {n : Nat} (keys : Fin n → Nat) (injective : Function.Injective keys) :
    (Measure.prod pointers fresh freshFinite).map
        (fun pair position => pair.2 (nroot pair.1 (keys position))) (reads_measurable keys) =
      ((pyUrn α 0).law (pySampled (zeroDiscountRegime positive)) (pyUrn α 0).init n).bind
        (labelReadKernel fresh n) := by
  rw [reads_mixture freshProduct freshFinite keys, rootPattern_pyLaw positive product keys injective]

theorem table_pyMixture {γ : Type u} {β : Type w} {source : Space γ} {target : Space β}
    {α : selection.Carrier} (positive : 0 < α)
    {body : Kernel (RecSource (Space.discrete Nat) source target) target} {input : γ}
    {table : Measure (Space.pi fun _ : Nat => target)}
    (layered : IsLayered WellOrder.nat id body input table) (probability : table.IsProbability)
    {law : Measure target} (lawFinite : Measure.SFinite law) (lawProbability : law.IsProbability)
    (presentation : StandardBorel target)
    (copies : ∀ key values, body (key, lowerTable WellOrder.nat id key values, input) =
      (Measure.prod (urnPointer α key) law lawFinite).map
        (fun value => copyResolve ((key, lowerTable WellOrder.nat id key values, input), value))
        (resolve_section_measurable (copyResolve_nat_measurable (source := source))
          (key, lowerTable WellOrder.nat id key values, input)))
    {fresh : Measure (Space.pi fun _ : Nat => target)}
    (freshProduct : Pi.IsProduct fresh fun _ => law)
    {n : Nat} (keys : Fin n → Nat) (injective : Function.Injective keys) :
    table.map (fun values position => values (keys position))
        (Space.pi_reindex (fun _ : Nat => target) keys) =
      ((pyUrn α 0).law (pySampled (zeroDiscountRegime positive)) (pyUrn α 0).init n).bind
        (labelReadKernel fresh n) := by
  obtain ⟨pointers, drawn, drawnFinite, pointerProduct, drawnProduct, representation⟩ :=
    urn_representation positive layered probability lawFinite lawProbability presentation copies
  rw [representation, Measure.map_comp]
  have mixture := reads_pyMixture positive pointerProduct drawnProduct drawnFinite keys injective
  exact mixture.trans (congrArg
    (fun draws => ((pyUrn α 0).law (pySampled (zeroDiscountRegime positive)) (pyUrn α 0).init n).bind
      (labelReadKernel draws n)) (drawnProduct.ext freshProduct))

end

end Probability.Measure.Exchangeable.CopyUrn
