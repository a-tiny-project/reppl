module

public import Probability.Measure.Measurability
public import Probability.Measure.Extended.Basic
public import Probability.Measure.Extended.Algebra

/-! `measurability` rules for `ENNRealMeasurable` goals.

An `ENNRealMeasurable` goal becomes a `MeasurableMap` goal into the extended
Borel space, or splits through composition, indicators, piecewise definitions,
products and sums. -/

macro_rules
  | `(tactic| measurability_split) => `(tactic|
      (measurability_target Probability.Measure.ennrealBorel
       measurability_apply Probability.Measure.ENNRealMeasurable.measurableMap
       measurability_core))
macro_rules
  | `(tactic| measurability_split) => `(tactic|
      (measurability_goal Probability.Measure.ENNRealMeasurable
       first
       | measurability_apply Probability.Measure.ENNRealMeasurable.constant
       | measurability_apply Probability.Measure.ENNRealMeasurable.identity
       | (measurability_apply Probability.Measure.ENNRealMeasurable.add <;> measurability_core)
       | (measurability_apply Probability.Measure.ENNRealMeasurable.mul <;> measurability_core)
       | (measurability_apply Probability.Measure.ENNRealMeasurable.piecewise <;> measurability_core)
       | (measurability_apply Probability.Measure.ENNRealMeasurable.indicator <;> measurability_core)
       | (measurability_apply Probability.Measure.ENNRealMeasurable.comp
          measurability_outer Probability.Measure.ENNRealMeasurable.comp
          measurability_core)))
