module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Carrier.Points
public import RePPL.Ch.Meaning.Space.ValueMeasurable
public import Probability.Measure.Space.Countable
import RePPL.Ch.Syntax.Notation
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Space.Keys
open Probability.Measure

/-- A function table over a coded index has measurable singletons when its
entries do. -/
@[trust_claim] theorem singleton_pi {ι value : Type} (indexCode : ι → Nat)
    (injective : Function.Injective indexCode) (element : Space value)
    (singletons : ∀ point, element.Measurable (Set.singleton point)) (table : ι → value) :
    (Space.pi (fun _ : ι => element)).Measurable (Set.singleton table) := by
  classical
  have measurable := (Space.pi (fun _ : ι => element)).i_union_of_nat_injection indexCode injective
    (fun index => fun other : ι → value => other index ≠ table index)
    (fun index => Space.coordinate_measurable (fun _ : ι => element) index
      (element.complement (singletons (table index))))
  have equal : Set.singleton table =
      Set.complement (fun other : ι → value => ∃ index, other index ≠ table index) := by
    apply Set.ext
    intro other
    change (other = table) ↔ ¬ ∃ index, other index ≠ table index
    constructor
    · intro same; subst other; rintro ⟨index, different⟩; exact different rfl
    · intro same
      funext index
      exact Classical.byContradiction (fun different => same ⟨index, different⟩)
  rw [equal]
  exact (Space.pi (fun _ : ι => element)).complement measurable

namespace ValueMeasurable

/-- A countable-key function is measurable coordinate by coordinate. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.memo_lam
    {context : Syntax.Core.Ctx} {ty result : Syntax.Type.Ty} (key : Syntax.Core.Key ty)
    {environment : Carrier.Space.FirstOrderContext context} {resultType : Syntax.FirstOrder result}
    {body : (context, ty) ⊢ result} {pure : Syntax.Core.Pure body}
    (measurable : ValueMeasurable (Carrier.Space.FirstOrderContext.cons key.firstOrder environment)
      resultType body pure) :
    ValueMeasurable environment (.memo key resultType) (.lam body)
      (Bool.and_eq_true_iff.mpr
        ⟨key.total, Bool.and_eq_true_iff.mpr ⟨resultType.total, pure⟩⟩) := by
  simp only [ValueMeasurable, phrase_eval]
  exact Space.pi_measurable fun key =>
    MeasurableMap.comp measurable
      (Space.pair_measurable (MeasurableMap.constant _ _ key) (MeasurableMap.identity _))

/-- A parameter-dependent lookup is a countable union of coordinate readings. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.memo_app
    {context : Syntax.Core.Ctx} {ty result : Syntax.Type.Ty} (evidence : Syntax.Core.Key ty)
    {environment : Carrier.Space.FirstOrderContext context} {resultType : Syntax.FirstOrder result}
    {function : context ⊢ ty → result} {key : context ⊢ ty}
    {functionPure : Syntax.Core.Pure function} {keyPure : Syntax.Core.Pure key}
    (functionMeasurable : ValueMeasurable environment (.memo evidence resultType) function
      functionPure)
    (keyMeasurable : ValueMeasurable environment evidence.firstOrder key keyPure) :
    ValueMeasurable environment resultType (.app function key)
      (Bool.and_eq_true_iff.mpr ⟨functionPure, keyPure⟩) := by
  intro event eventMeasurable
  have applied : (Syntax.Core.Val.app function key).eval Carrier.Base.base
        (Bool.and_eq_true_iff.mpr ⟨functionPure, keyPure⟩) =
      fun input =>
        function.eval Carrier.Base.base functionPure input
          (key.eval Carrier.Base.base keyPure input) := by simp only [phrase_eval]
  have equal : Set.preimage
        ((Syntax.Core.Val.app function key).eval Carrier.Base.base
          (Bool.and_eq_true_iff.mpr ⟨functionPure, keyPure⟩))
        event =
      (fun input =>
        ∃ n,
          Set.inter (fun input => key.eval Carrier.Base.base keyPure input = n)
            (Set.preimage (fun input => function.eval Carrier.Base.base functionPure input n) event)
            input) := by
    rw [applied]
    apply Set.ext
    intro input
    exact ⟨fun member => ⟨key.eval Carrier.Base.base keyPure input, rfl, member⟩,
      fun ⟨n, selected, member⟩ => by
        change event (function.eval Carrier.Base.base functionPure input (key.eval Carrier.Base.base keyPure input))
        rw [selected]
        exact member⟩
  rw [equal]
  exact environment.space.i_union_of_nat_injection (evidence.enumeration Carrier.Base.base).encode
    (fun _ _ equal => (evidence.enumeration Carrier.Base.base).encode_injective _ _ equal) _
    (fun n =>
      environment.space.inter (keyMeasurable (evidence.firstOrder.singleton_measurable n))
        (MeasurableMap.comp
          (Space.coordinate_measurable (fun _ : ty.denote Carrier.Base.base => resultType.space) n)
          functionMeasurable eventMeasurable))

end ValueMeasurable
end RePPL.Ch.Meaning.Space.Keys
