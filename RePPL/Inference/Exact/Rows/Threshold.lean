module
public import RePPL.Ch.Meaning.Safe.Equations
import RePPL.Ch.Surface

public import RePPL.Inference.Exact.Rows.Law
public import RePPL.Ch.Meaning.Retry.Threshold
public import Probability.Measure.Integral.Lebesgue.Extensionality

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Rows.Threshold

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.FirstOrder.Values RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe.Rules RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Retry.Threshold
open Probability Probability.Measure Probability.Real Probability.Discrete

abbrev Cut := Retry.Threshold.Cut

def thresholdSource {context : Ctx} (cut : Cut context) : Code context .prob .bool :=
  ch% do
    let draw ← uniform
    return cut.comparison draw

def _root_.RePPL.Inference.Exact.Rows.Table.thresholdMap {context : Ctx} {ty : Ty} (cut : Cut context)
    (high low : Val context ty) (highPure : Pure high) (lowPure : Pure low)
    (highSafe : Safe high Set.univ) (lowSafe : Safe low Set.univ) : Table context ty :=
  ⟨[⟨high, cut.trueWeight, highPure, cut.truePure, highSafe, cut.trueSafe⟩,
      ⟨low, cut.falseWeight, lowPure, cut.falsePure, lowSafe, cut.falseSafe⟩],
    List.cons_ne_nil _ _⟩

def _root_.RePPL.Inference.Exact.Rows.Table.threshold {context : Ctx} (cut : Cut context) :
    Table context .bool :=
  Table.thresholdMap cut (.bool true) (.bool false) rfl rfl (Safe.literal .bool true)
    (Safe.literal .bool false)

theorem thresholdMap_law {context : Ctx} {ty : Ty} (cut : Cut context)
    (value : Val (.real .unitInterval :: context) ty) (pure : Pure value)
    (high low : Val context ty) (highPure : Pure high) (lowPure : Pure low)
    (highSafe : Safe high Set.univ) (lowSafe : Safe low Set.univ)
    (factor : ∀ input draw,
      meaning value (Safe.of_pure pure (region := Set.univ)) (draw, input) =
        cond (cut.holds input draw) (meaning high highSafe input) (meaning low lowSafe input)) :
    Table.LawRows (.bind (.prim .uniform .argsNil) (.ret value))
      (Table.thresholdMap cut high low highPure lowPure highSafe lowSafe) where
  safe := Safe.bind uniform_safe (Safe.ret (Safe.of_pure pure (region := Set.univ)))
  law input := by
    rw [bind_embed_everywhere _ _ _ uniform_safe
        (Safe.ret (Safe.of_pure pure (region := Set.univ))),
      QuasiBorel.SFinite.bind_val]
    apply Measure.ext
    intro set measurable
    rw [Measure.bind_apply _ _ (by exact measurable)]
    simp only [QuasiBorel.SFinite.toKernel_apply]
    rw [lintegral_embed (FirstOrder.real .unitInterval) _ _
        (by exact measurable), uniform_lawMeasure]
    change lintegral Probability.Measure.Real.uniform01
      (fun draw => (Laws.embed .prob (space ty)
        (meaning (.ret value) (Safe.ret (Safe.of_pure pure (region := Set.univ))) (draw, input))).val set) = _
    have returned : ∀ draw,
        (Laws.embed .prob (space ty)
              (meaning (.ret value) (Safe.ret (Safe.of_pure pure (region := Set.univ)))
                (draw, input))).val
            set =
          (Measure.dirac (space ty).toMeasurable
              (cond (cut.holds input draw) (meaning high highSafe input)
                (meaning low lowSafe input)))
            set := by
      intro draw
      rw [ret_everywhere_of _ _ (Safe.of_pure pure (region := Set.univ)), Laws.embed_unit,
        QuasiBorel.SFinite.pure_val, factor]
    simp only [returned]
    rw [← lintegral_map Probability.Measure.Real.uniform01 (cut.holds input)
        (cut.holds_measurable input)
        (integrand := fun answer =>
          (Measure.dirac (space ty).toMeasurable
              (cond answer (meaning high highSafe input) (meaning low lowSafe input)))
            set)
        (fun _ => True.intro),
      lintegral_bool]
    change _ = (Measure.add
      (Measure.smul (ENNReal.finite (meaning cut.trueWeight cut.trueSafe input))
        (Measure.dirac _ (meaning high highSafe input)))
      (Measure.add
        (Measure.smul (ENNReal.finite (meaning cut.falseWeight cut.falseSafe input))
          (Measure.dirac _ (meaning low lowSafe input))) (Measure.zero _))) set
    rw [Measure.add_zero, Measure.add_apply_measurable _ _
        (by exact measurable), Measure.smul_apply_measurable _ _
        (by exact measurable), Measure.smul_apply_measurable _ _
        (by exact measurable), cut.trueWeight_meaning input, cut.falseWeight_meaning input,
      ENNReal.add_comm]
    rfl

theorem threshold_law {context : Ctx} (cut : Cut context) :
    Table.LawRows (thresholdSource cut) (Table.threshold cut) := by
  apply thresholdMap_law cut cut.comparison cut.comparison_pure (.bool true) (.bool false) rfl rfl
    (Safe.literal .bool true) (Safe.literal .bool false)
  intro input draw
  simp only [bool_apply]
  change cut.holds input draw = cond (cut.holds input draw) true false
  cases cut.holds input draw <;> rfl

end RePPL.Inference.Exact.Rows.Threshold
