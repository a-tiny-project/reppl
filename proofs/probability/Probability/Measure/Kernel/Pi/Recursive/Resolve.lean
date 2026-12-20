module

public import Probability.Measure.Kernel.Pi.Recursive
public import Probability.Measure.Kernel.Pi.Recursive.Transport
import Probability.Measure.Kernel.Product.Transport

@[expose] public section

/-! A body that resolves an independent local choice: at each key it draws a choice from a
kernel of the key and the input and resolves it against the key, the table below the key and the
input. A layered law with such a body is the resolution of the product of the choices, key by key
in rank order (`IsLayered.eq_resolve`). The proof gives the resolved body its randomizer, so the
recursive table it builds from seeds is the resolution of the seeds' choices, and layered laws
are unique. -/

set_option autoImplicit false

namespace Probability.Measure.Kernel
open Probability.Real Probability.Measure.Real

universe u v w x y
variable {α : Type u} {κ : Type v} {β : Type w} {ι : Type x} {ζ : Type y}
  {source : Space α} {keySpace : Space κ} {target : Space β} {choiceSpace : Space ζ}

attribute [local instance] Classical.propDecidable

/-- The randomized resolution of a choice: the choice drawn from its seed at the key and the
input, then resolved against the key, the lower table and the input. -/
noncomputable def resolveFunction
    {choice : Kernel (Space.product keySpace source) choiceSpace} (selection : Randomizer choice)
    (resolve : (κ × Masked κ β × α) × ζ → β) :
    (κ × Masked κ β × α) × UnitInterval → β :=
  fun pair => resolve (pair.1, selection.function ((pair.1.1, pair.1.2.2), pair.2))

theorem resolveFunction_measurable
    {choice : Kernel (Space.product keySpace source) choiceSpace} (selection : Randomizer choice)
    {resolve : (κ × Masked κ β × α) × ζ → β}
    (measurable : MeasurableMap (Space.product (RecSource keySpace source target) choiceSpace)
      target resolve) :
    MeasurableMap (Space.product (RecSource keySpace source target) unitBorel) target
      (resolveFunction selection resolve) :=
  MeasurableMap.comp measurable
    (Space.pair_measurable (Space.first_measurable _ _)
      (MeasurableMap.comp selection.measurable
        (Space.pair_measurable
          (Space.pair_measurable
            (MeasurableMap.comp (Space.first_measurable _ _) (Space.first_measurable _ _))
            (MeasurableMap.comp (Space.second_measurable _ _)
              (MeasurableMap.comp (Space.second_measurable _ _) (Space.first_measurable _ _))))
          (Space.second_measurable _ _))))

/-- A body that resolves a choice drawn at its key and input. -/
noncomputable def resolvedBody
    {choice : Kernel (Space.product keySpace source) choiceSpace} (selection : Randomizer choice)
    {resolve : (κ × Masked κ β × α) × ζ → β}
    (measurable : MeasurableMap (Space.product (RecSource keySpace source target) choiceSpace)
      target resolve) :
    Kernel (RecSource keySpace source target) target :=
  ((Kernel.const (RecSource keySpace source target) uniform01).attach
    (Kernel.IsSFinite.const _ (Measure.SFinite.ofFinite uniform01_isProbability.to_finite))).map
    (resolveFunction selection resolve) (resolveFunction_measurable selection measurable)

theorem resolve_section_measurable {resolve : (κ × Masked κ β × α) × ζ → β}
    (measurable : MeasurableMap (Space.product (RecSource keySpace source target) choiceSpace)
      target resolve) (point : κ × Masked κ β × α) :
    MeasurableMap choiceSpace target (fun choice => resolve (point, choice)) :=
  MeasurableMap.comp measurable
    (Space.pair_measurable (MeasurableMap.constant _ _ point) (MeasurableMap.identity _))

/-- The resolved body draws the choice at the key and input and resolves it. -/
theorem resolvedBody_apply
    {choice : Kernel (Space.product keySpace source) choiceSpace} (selection : Randomizer choice)
    {resolve : (κ × Masked κ β × α) × ζ → β}
    (measurable : MeasurableMap (Space.product (RecSource keySpace source target) choiceSpace)
      target resolve) (point : κ × Masked κ β × α) :
    resolvedBody selection measurable point =
      (choice (point.1, point.2.2)).map (fun value => resolve (point, value))
        (resolve_section_measurable measurable point) := by
  show ((uniform01.map (fun seed => (point, seed)) _).map _ _) = _
  rw [Measure.map_comp, ← selection.law (point.1, point.2.2), Measure.map_comp]
  rfl

/-- The resolution's randomizer: the choice's seed, resolved. -/
noncomputable def Randomizer.resolved
    {choice : Kernel (Space.product keySpace source) choiceSpace} (selection : Randomizer choice)
    {resolve : (κ × Masked κ β × α) × ζ → β}
    (measurable : MeasurableMap (Space.product (RecSource keySpace source target) choiceSpace)
      target resolve) :
    Randomizer (resolvedBody selection measurable) where
  function := resolveFunction selection resolve
  measurable := resolveFunction_measurable selection measurable
  law := fun point => by
    show _ = (uniform01.map (fun seed => (point, seed)) _).map _ _
    rw [Measure.map_comp]

/-- The table each key resolves from its own choice at the table of its lower keys. -/
noncomputable def resolveTable (order : WellOrder ι) (rank : κ → ι)
    (resolve : (κ × Masked κ β × α) × ζ → β) (input : α) (choices : κ → ζ) : κ → β :=
  (InvImage.wf rank order.wf).fix fun key recurse =>
    resolve ((key, (fun other => if below : order.lt (rank other) (rank key)
        then Sum.inr (recurse other below) else Sum.inl ()), input), choices key)

theorem resolveTable_unfold (order : WellOrder ι) (rank : κ → ι)
    (resolve : (κ × Masked κ β × α) × ζ → β) (input : α) (choices : κ → ζ) (key : κ) :
    resolveTable order rank resolve input choices key =
      resolve ((key, lowerTable order rank (rank key) (resolveTable order rank resolve input choices),
        input), choices key) := by
  have same : (fun other => if below : order.lt (rank other) (rank key)
      then (Sum.inr (resolveTable order rank resolve input choices other) : Sum Unit β)
      else Sum.inl ()) =
      lowerTable order rank (rank key) (resolveTable order rank resolve input choices) := by
    funext other
    by_cases below : order.lt (rank other) (rank key)
    · rw [dite_eq_left below, lowerTable_below below]
    · rw [dite_eq_right below, lowerTable_above below]
  refine (WellFounded.fix_eq _ _ key).trans ?_
  show resolve ((key, (fun other => if below : order.lt (rank other) (rank key)
          then (Sum.inr (resolveTable order rank resolve input choices other) : Sum Unit β)
          else Sum.inl ()), input), choices key) = _
  rw [same]

theorem resolveTable_coordinate_measurable (order : WellOrder ι) (rank : κ → ι)
    {resolve : (κ × Masked κ β × α) × ζ → β}
    (measurable : MeasurableMap (Space.product (RecSource keySpace source target) choiceSpace)
      target resolve) (input : α) (key : κ) :
    MeasurableMap (Space.pi fun _ : κ => choiceSpace) target
      (fun choices => resolveTable order rank resolve input choices key) := by
  refine (InvImage.wf rank order.wf).induction
    (C := fun key => MeasurableMap (Space.pi fun _ : κ => choiceSpace) target
      (fun choices => resolveTable order rank resolve input choices key)) key ?_
  intro key previous
  have unfolded : (fun choices => resolveTable order rank resolve input choices key) =
      fun choices => resolve ((key, lowerTable order rank (rank key)
        (resolveTable order rank resolve input choices), input), choices key) :=
    funext fun choices => resolveTable_unfold order rank resolve input choices key
  have composed : MeasurableMap (Space.pi fun _ : κ => choiceSpace) target
      (fun choices => resolve ((key, lowerTable order rank (rank key)
        (resolveTable order rank resolve input choices), input), choices key)) :=
    MeasurableMap.comp measurable
      (Space.pair_measurable
        (Space.pair_measurable (MeasurableMap.constant _ keySpace key)
          (Space.pair_measurable
            (lowerTable_comp_measurable order rank (rank key) fun other below => previous other below)
            (MeasurableMap.constant _ source input)))
        (Space.coordinate_measurable (fun _ : κ => choiceSpace) key))
  rw [unfolded]
  exact @composed

theorem resolveTable_measurable (order : WellOrder ι) (rank : κ → ι)
    {resolve : (κ × Masked κ β × α) × ζ → β}
    (measurable : MeasurableMap (Space.product (RecSource keySpace source target) choiceSpace)
      target resolve) (input : α) :
    MeasurableMap (Space.pi fun _ : κ => choiceSpace) (Space.pi fun _ : κ => target)
      (resolveTable order rank resolve input) :=
  Space.pi_measurable fun key => resolveTable_coordinate_measurable order rank measurable input key

/-- The recursive table of a resolved body resolves the choices its seeds draw. -/
theorem recTable_resolved (order : WellOrder ι) (rank : κ → ι) (encode : κ → Nat)
    {choice : Kernel (Space.product keySpace source) choiceSpace} (selection : Randomizer choice)
    {resolve : (κ × Masked κ β × α) × ζ → β}
    (measurable : MeasurableMap (Space.product (RecSource keySpace source target) choiceSpace)
      target resolve) (input : α) (seeds : Nat → UnitInterval) :
    recTable order rank encode (Randomizer.resolved selection measurable) (input, seeds) =
      resolveTable order rank resolve input
        (fun key => selection.function ((key, input), seeds (encode key))) := by
  funext key
  refine (InvImage.wf rank order.wf).induction
    (C := fun key => recTable order rank encode (Randomizer.resolved selection measurable)
        (input, seeds) key = resolveTable order rank resolve input
          (fun key => selection.function ((key, input), seeds (encode key))) key) key ?_
  intro key previous
  rw [recTable_unfold, resolveTable_unfold]
  have lower : lowerTable order rank (rank key)
      (recTable order rank encode (Randomizer.resolved selection measurable) (input, seeds)) =
      lowerTable order rank (rank key) (resolveTable order rank resolve input
        (fun key => selection.function ((key, input), seeds (encode key)))) := by
    funext other
    by_cases below : order.lt (rank other) (rank key)
    · rw [lowerTable_below below, lowerTable_below below, previous other below]
    · rw [lowerTable_above below, lowerTable_above below]
  show resolve (_, _) = _
  rw [lower]

/-- The recursive table of a resolved body is the resolution of the product of its choices. -/
theorem piRec_resolved (order : WellOrder ι) (rank : κ → ι) (encode : κ → Nat)
    {choice : Kernel (Space.product keySpace source) choiceSpace} (selection : Randomizer choice)
    {resolve : (κ × Masked κ β × α) × ζ → β}
    (measurable : MeasurableMap (Space.product (RecSource keySpace source target) choiceSpace)
      target resolve) (input : α) :
    piRec order rank encode (Randomizer.resolved selection measurable) input =
      (Kernel.pi encode selection input).map (resolveTable order rank resolve input)
        (resolveTable_measurable order rank measurable input) := by
  rw [piRec_apply, pi_apply, Measure.map_comp]
  exact Measure.map_congr_function _ _ _
    (funext fun seeds => recTable_resolved order rank encode selection measurable input seeds)

/-- Layeredness reads the body only at the tables below each key. -/
theorem IsLayered.congr_lower {order : WellOrder ι} {rank : κ → ι}
    {body other : Kernel (RecSource keySpace source target) target} {input : α}
    {measure : Measure (Space.pi fun _ : κ => target)}
    (layered : IsLayered order rank body input measure)
    (same : ∀ key table, other (key, lowerTable order rank (rank key) table, input) =
      body (key, lowerTable order rank (rank key) table, input)) :
    IsLayered order rank other input measure := by
  intro bound keys distinct level functions measurable test testMeasurable
  rw [layered bound keys distinct level functions measurable test testMeasurable]
  apply lintegral_congr
  intro table
  congr 1
  apply Pi.massProduct_congr
  intro key member
  rw [← level key member, same]

/-- A layered probability law whose body resolves an independent choice at each key is the
resolution of the product of those choices. -/
theorem IsLayered.eq_resolve {order : WellOrder ι} {rank : κ → ι}
    {body : Kernel (RecSource keySpace source target) target} {input : α}
    {measure : Measure (Space.pi fun _ : κ => target)}
    (layered : IsLayered order rank body input measure) (probability : measure.IsProbability)
    (encode : κ → Nat) (injective : Function.Injective encode)
    {choice : Kernel (Space.product keySpace source) choiceSpace} (selection : Randomizer choice)
    {resolve : (κ × Masked κ β × α) × ζ → β}
    (measurable : MeasurableMap (Space.product (RecSource keySpace source target) choiceSpace)
      target resolve)
    (resolves : ∀ key lower, body (key, lower, input) =
      (choice (key, input)).map (fun value => resolve ((key, lower, input), value))
        (resolve_section_measurable measurable (key, lower, input))) :
    measure = (Kernel.pi encode selection input).map (resolveTable order rank resolve input)
      (resolveTable_measurable order rank measurable input) := by
  have moved : IsLayered order rank (resolvedBody selection measurable) input measure :=
    layered.congr_at fun key lower => by rw [resolves, resolvedBody_apply]
  rw [← piRec_resolved order rank encode selection measurable input]
  exact piRec_unique order rank encode injective _ input probability moved

end Probability.Measure.Kernel
