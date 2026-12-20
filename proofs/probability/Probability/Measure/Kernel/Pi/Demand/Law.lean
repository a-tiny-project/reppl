module

public import Probability.Measure.Kernel.Pi.Demand.Execution
public import Probability.Measure.Kernel.Pi.Reads

set_option autoImplicit false

namespace Probability.Measure.Kernel.Demand
public section

universe u v w z

namespace Reader

variable {ι : Type u} {δ : Type v} {γ : Type w}

theorem eval_replace (key : ι) (reader : Reader ι δ γ) (avoids : reader.Avoids key)
    (table : ι → δ) (value : δ) :
    reader.eval (Probability.Measure.Pi.replace table key value) = reader.eval table := by
  induction reader with
  | ret result => rfl
  | ask other next ih =>
      rw [eval, Probability.Measure.Pi.replace_other table value avoids.1]
      exact ih (table other) (avoids.2 (table other))

open Probability.Real

@[expose] noncomputable def expect {space : Space δ} (laws : ι → Measure space) :
    Reader ι δ γ → (γ → ENNReal) → ENNReal
  | .ret value, test => test value
  | .ask key next, test => lintegral (laws key) (fun value => expect laws (next value) test)

theorem expect_eq_lintegral {space : Space δ} {measure : Measure (Space.pi fun _ : ι => space)}
    {laws : ι → Measure space} (product : Probability.Measure.Pi.IsProduct measure laws)
    (reader : Reader ι δ γ) (fresh : reader.NoRepeat) (test : γ → ENNReal)
    (measurable : ENNRealMeasurable (Space.pi fun _ : ι => space) (fun table => test (reader.eval table))) :
    reader.expect laws test = lintegral measure (fun table => test (reader.eval table)) := by
  induction reader with
  | ret value =>
      change test value = lintegral measure (fun _ => test value)
      rw [lintegral_const, product.probability.univ_eq_one, ENNReal.mul_one]
  | ask key next ih =>
      have rewrite (value : δ) (table : ι → δ) :
          (Reader.ask key next).eval (Probability.Measure.Pi.replace table key value) =
            (next value).eval table := by
        rw [eval, Probability.Measure.Pi.replace_same, eval_replace key _ (fresh value).1]
      have joint : ENNRealMeasurable (Space.product space (Space.pi fun _ : ι => space))
          (fun pair => test ((next pair.1).eval pair.2)) := by
        have h := measurable.comp (MeasurableMap.comp (Probability.Measure.Pi.replace_measurable key)
          (Space.swap_measurable _ _))
        simpa only [rewrite] using h
      have each (value : δ) : ENNRealMeasurable (Space.pi fun _ : ι => space)
          (fun table => test ((next value).eval table)) :=
        joint.comp (Kernel.pair_left_measurable value)
      have step := product.lintegral_read key
        (Measure.SFinite.ofFinite product.probability.to_finite)
        (Measure.SFinite.ofFinite (product.law_probability key).to_finite) joint
        (fun value table => congrArg test (eval_replace key _ (fresh value).1 table value))
      change lintegral (laws key) (fun value => expect laws (next value) test) = _
      rw [show (fun table => test ((Reader.ask key next).eval table)) =
        (fun table => test ((next (table key)).eval table)) from rfl, step]
      exact lintegral_congr _ (fun value => ih value (fresh value).2 (each value))

end Reader

namespace Reader

variable {κ : Type u} {β : Type v} {α : Type w} {ι : Type z}
open Probability.Real

theorem expect_rekey {space : Space β} (laws : ι → Measure space)
    (encode : κ → ι) (reader : Reader κ β α) (test : α → ENNReal) :
    (reader.rekey encode).expect laws test = reader.expect (fun key => laws (encode key)) test := by
  induction reader with
  | ret value => rfl
  | ask key next ih => exact lintegral_congr _ (fun value => ih value)

end Reader


namespace Reader

variable {ι : Type u} {δ : Type v} {γ : Type w}

theorem trace_eval (reader : Reader ι δ γ) (held : List ι) (post : γ → List ι → Prop)
    (valid : reader.Trace held post) (table : ι → δ) :
    ∃ finalKeys, post (reader.eval table) finalKeys ∧ ∀ key ∈ held, key ∈ finalKeys := by
  induction reader generalizing held with
  | ret value => exact ⟨held, valid, fun _ member => member⟩
  | ask key next ih =>
      obtain ⟨finalKeys, good, preserves⟩ := ih (table key) _ (valid.2 (table key))
      exact ⟨finalKeys, good, fun other member => preserves other (List.Mem.tail _ member)⟩

open Probability.Real

theorem trace_test_hidden (reader : Reader ι δ γ) (held : List ι) (post : γ → List ι → Prop)
    (valid : reader.Trace held post) (test : γ → (ι → δ) → ENNReal)
    (hidden : ∀ result keys, post result keys → ∀ key ∈ keys, ∀ table value,
      test result (Probability.Measure.Pi.replace table key value) = test result table)
    (key : ι) (member : key ∈ held) (table : ι → δ) (value : δ) :
    test (reader.eval (Probability.Measure.Pi.replace table key value))
        (Probability.Measure.Pi.replace table key value) = test (reader.eval table) table := by
  rw [eval_replace key reader (trace_avoids reader held post valid key member)]
  obtain ⟨keys, good, preserves⟩ := trace_eval reader held post valid table
  exact hidden _ keys good key (preserves key member) table value

theorem expect_residual {space : Space δ} {measure : Measure (Space.pi fun _ : ι => space)}
    {laws : ι → Measure space} (product : Probability.Measure.Pi.IsProduct measure laws)
    (reader : Reader ι δ γ) (held : List ι) (post : γ → List ι → Prop)
    (valid : reader.Trace held post) (test : γ → (ι → δ) → ENNReal)
    (hidden : ∀ result keys, post result keys → ∀ key ∈ keys, ∀ table value,
      test result (Probability.Measure.Pi.replace table key value) = test result table)
    (measurable : ENNRealMeasurable (Space.pi fun _ : ι => space)
      (fun table => test (reader.eval table) table)) :
    reader.expect laws (fun result => lintegral measure (test result)) =
      lintegral measure (fun table => test (reader.eval table) table) := by
  induction reader generalizing held with
  | ret value => rfl
  | ask key next ih =>
      have replace (value : δ) (table : ι → δ) :
          test ((Reader.ask key next).eval (Probability.Measure.Pi.replace table key value))
              (Probability.Measure.Pi.replace table key value) =
            test ((next value).eval table) table := by
        rw [eval, Probability.Measure.Pi.replace_same]
        exact trace_test_hidden _ _ post (valid.2 value) test hidden key (List.Mem.head _) table value
      have joint : ENNRealMeasurable (Space.product space (Space.pi fun _ : ι => space))
          (fun pair => test ((next pair.1).eval pair.2) pair.2) := by
        have h := measurable.comp (MeasurableMap.comp (Probability.Measure.Pi.replace_measurable key)
          (Space.swap_measurable _ _))
        simpa only [replace] using h
      have each (value : δ) : ENNRealMeasurable (Space.pi fun _ : ι => space)
          (fun table => test ((next value).eval table) table) :=
        joint.comp (Kernel.pair_left_measurable value)
      have step := product.lintegral_read key
        (Measure.SFinite.ofFinite product.probability.to_finite)
        (Measure.SFinite.ofFinite (product.law_probability key).to_finite) joint
        (fun value table => trace_test_hidden _ _ post (valid.2 value) test hidden
          key (List.Mem.head _) table value)
      change lintegral (laws key) (fun value => (next value).expect laws
        (fun result => lintegral measure (test result))) = _
      rw [show (fun table => test ((Reader.ask key next).eval table) table) =
        (fun table => test ((next (table key)).eval table) table) from rfl, step]
      exact lintegral_congr _ (fun value => ih value _ (valid.2 value) (each value))

universe a
variable {κ' : Type a}

theorem trace_rekey (encode : ι → κ') (injective : Function.Injective encode)
    (reader : Reader ι δ γ) (held : List ι) (post : γ → List ι → Prop)
    (valid : reader.Trace held post) :
    (reader.rekey encode).Trace (held.map encode)
      (fun result keys => ∃ original, keys = original.map encode ∧ post result original) := by
  induction reader generalizing held with
  | ret value => exact ⟨held, rfl, valid⟩
  | ask key next ih =>
      constructor
      · intro member
        obtain ⟨other, member, same⟩ := List.mem_map.mp member
        exact valid.1 (injective same ▸ member)
      · exact fun value => ih value _ (valid.2 value)

end Reader


end
end Probability.Measure.Kernel.Demand
