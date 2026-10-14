import RePPL.Distributions.Categorical.Call
import RePPL.Choir.BoundedList
import RePPL.Choir.BoundedList.Admit
import RePPL.Choir.BoundedList.Analysis
import RePPL.Choir.BoundedList.Bound
import RePPL.Choir.BoundedList.Cover
import RePPL.Choir.BoundedList.Enter
import RePPL.Choir.BoundedList.Open
import RePPL.Choir.BoundedList.Reach
import RePPL.Choir.BoundedList.Rows
import RePPL.Choir.BoundedList.Sound
import RePPL.Choir.BoundedList.Transfer
import RePPL.Choir.Law.Bridge
import RePPL.Choir.Sound.Carried
import RePPL.Choir.Thunk
import RePPL.Choir.Law.Thunk
import RePPL.Choir.Law.Converge
import RePPL.Ch.Stock
import RePPL.Ch.Stock.Real
import RePPL.Ag.Memo.Collapse
import RePPL.Ch.HigherOrder.MemoReconstruct
import RePPL.Ag.Continuous.Law
import RePPL.Ag.Continuous.Law.Weighting
import RePPL.Ag.Continuous.LawEstimate
import RePPL.Ch.HigherOrder.Estimation.Code
import RePPL.Ch.HigherOrder.Estimation.Mass
import RePPL.Ch.HigherOrder.Estimation.Relation
import RePPL.Ch.HigherOrder.Estimation.Rules
import RePPL.Ch.HigherOrder.Estimation.Sample
import RePPL.Ch.Finite.Sound.Law
import RePPL.Ch.Finite.Sound.Represent
import RePPL.Ag.Derive.Moment
import RePPL.Ag.Derive.MomentReport
import RePPL.Examples.Compositional
import RePPL.Ag.Reflection.DiscreteCertificate.Weighted
import RePPL
import RePPL.Examples
import RePPL.Ag.Law
import RePPL.Ag.Inner
import RePPL.Ag.Elimination.Classify
import RePPL.Ag.Templates.Gibbs
import RePPL.Ag.Continuous.Condition
import RePPL.Examples.Alarm
import RePPL.Examples.Alarm.Requests
import RePPL.Examples.Alarm.Derivative
import RePPL.Examples.Categorical
import RePPL.Examples.FiniteChain
import RePPL.Examples.Observations
import RePPL.Examples.PitmanYor
import RePPL.Examples.PitmanYor.Exchange
import RePPL.Examples.PitmanYor.Seating
import RePPL.Examples.PitmanYor.Deletion
import RePPL.Examples.CollapsedGibbs.Gaussian
import RePPL.Examples.CollapsedGibbs.Mixture
import RePPL.Examples.CollapsedGibbs.Positivity
import RePPL.Examples.CollapsedGibbs.Template
import RePPL.Examples.World
import RePPL.Examples.Relations
import RePPL.Examples.RSA
import RePPL.Examples.DreamCoder
import RePPL.Examples.Traces.Walk
import RePPL.Examples.Traces.Copy
import RePPL.Examples.Traces.Pace
import RePPL.Examples.Traces.Facts
import RePPL.Examples.Traces.Lexicon
import RePPL.Examples.Traces.Speaker
import RePPL.Examples.Traces.Listener
import RePPL.Examples.Traces.Content
import RePPL.Examples.Traces.Session
import RePPL.Examples.Traces.Shell
import RePPL.Examples.Traces.Synthesis
import RePPL.Examples.Traces.Predictive
import RePPL.Examples.Traces.Library
import RePPL.Examples.Gaussian
import RePPL.Examples.Gaussian.Requests
import RePPL.Examples.Gaussian.ADEV
import RePPL.Examples.Plots
import RePPL.Ch.Surface
import RePPL.Ch.Surface.Print
import RePPL.Ch.Surface.Notation
import RePPL.Distributions.Prelude
import RePPL.Distributions.Normal.Likelihood
import Trust.Command

#register_trust_claims allowing [propext, Quot.sound, Classical.choice] claims [
  Problib.Inference.normalized_properlyWeighted,
  Problib.Inference.blockDraw_properlyWeighted,
  Problib.Inference.blockDraw_bind,
  Problib.Measure.Memo.Indexed.law_probability,
  Problib.Measure.Memo.Indexed.ofBody_coordinate,
  Problib.Measure.Memo.Indexed.lazy_eq_table,
  Problib.Measure.Memo.Indexed.encoding_independent,
  Problib.Measure.Memo.Indexed.ofBody_eq_pi,
  Problib.Measure.Memo.law_probability,
  Problib.Measure.Memo.law_cylinder,
  Problib.Measure.Memo.Query.lazy_eq_table,
  Problib.Measure.ListSpace.fold_measurable,
  Problib.QuasiBorel.Space.listFold_apply,
  Problib.Analysis.Real.secant_reflect_zero,
  Problib.Analysis.Real.hasDerivative_of_opposite_right,
  Problib.Inference.Derivative.Continuous.approachesOn_right_iff,
  Problib.Inference.Derivative.Continuous.hasDerivativeOn_right_iff,
  Problib.Inference.Derivative.Continuous.Estimates.interchange_right
]

#audit_registered_claims

#audit_package [RePPL] allowing [
  propext,
  Quot.sound,
  Classical.choice
]
