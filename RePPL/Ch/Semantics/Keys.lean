import RePPL.Ch.Semantics.Points
import RePPL.Ch.Semantics.Types
import Problib.Measure.Space.Countable
import RePPL.Ch.TypeNotation
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.Semantics
open Problib.Measure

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
@[trust_claim] theorem memo_lam {context : Ctx} {ty result : Ty} (key : Key ty)
    {environment : FirstOrderContext context} {resultType : FirstOrder result}
    {body : (context, ty) ⊢ result} {pure : Pure body}
    (measurable :
      ValueMeasurable (FirstOrderContext.cons key.countable.firstOrder environment) resultType body
        pure) :
    ValueMeasurable environment (.memo key resultType) (.lam body)
      (Bool.and_eq_true_iff.mpr ⟨key.countable.total,
        Bool.and_eq_true_iff.mpr ⟨resultType.total, pure⟩⟩) :=
  Space.pi_measurable fun key => MeasurableMap.comp measurable
    (Space.pair_measurable (MeasurableMap.constant _ _ key) (MeasurableMap.identity _))

/-- A parameter-dependent lookup is a countable union of coordinate readings. -/
@[trust_claim] theorem memo_app {context : Ctx} {ty result : Ty} (evidence : Key ty)
    {environment : FirstOrderContext context} {resultType : FirstOrder result}
    {function : context ⊢ ty → result} {key : context ⊢ ty}
    {functionPure : Pure function} {keyPure : Pure key}
    (functionMeasurable :
      ValueMeasurable environment (.memo evidence resultType) function functionPure)
    (keyMeasurable : ValueMeasurable environment evidence.countable.firstOrder key keyPure) :
    ValueMeasurable environment resultType (.app function key)
      (Bool.and_eq_true_iff.mpr ⟨functionPure, keyPure⟩) := by
  intro event eventMeasurable
  have equal : Set.preimage ((Val.app function key).eval base (Bool.and_eq_true_iff.mpr ⟨functionPure, keyPure⟩)) event =
      (fun input => ∃ n, Set.inter (fun input => key.eval base keyPure input = n)
        (Set.preimage (fun input => function.eval base functionPure input n) event) input) := by
    apply Set.ext
    intro input
    exact ⟨fun member => ⟨key.eval base keyPure input, rfl, member⟩,
      fun ⟨n, selected, member⟩ => by
        change event (function.eval base functionPure input (key.eval base keyPure input))
        rw [selected]
        exact member⟩
  rw [equal]
  exact environment.space.i_union_of_nat_injection (evidence.countable.enumeration base).encode
    (fun _ _ equal => (evidence.countable.enumeration base).encode_injective _ _ equal) _
    (fun n => environment.space.inter
    (keyMeasurable (evidence.countable.firstOrder.singleton_measurable n))
    (MeasurableMap.comp (Space.coordinate_measurable (fun _ : ty.denote base => resultType.space) n)
      functionMeasurable eventMeasurable))

end ValueMeasurable
end RePPL.Ch.Semantics
