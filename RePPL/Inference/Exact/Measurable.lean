module

public import RePPL.Ch.Carrier.Space

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Measurable

open Ch Ch.Syntax.Type Ch.Syntax Ch.Carrier.Space Probability.Measure Probability.Real
open Probability.Measure.Real (nonnegativeBorel)

theorem constantPair_measurable {β : Type} (space : Space β) (weight : NNReal) :
    MeasurableMap space (Space.product space nonnegativeBorel) (fun value => (value, weight)) :=
  Space.pair_measurable (MeasurableMap.identity space)
    (MeasurableMap.constant space nonnegativeBorel weight)

theorem constantPair_firstOrder_measurable {ty : Ty} (result : FirstOrder ty) (weight : NNReal) :
    MeasurableMap result.space (FirstOrder.product result (.real .nonneg)).space
      (fun value => (value, weight)) := by
  change MeasurableMap result.space (Space.product result.space (realSpace .nonneg)) _

  exact constantPair_measurable result.space weight

end RePPL.Inference.Exact.Measurable
