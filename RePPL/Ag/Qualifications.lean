import RePPL.Ag.Continuous.MonteCarlo

/-! Mathematical forms and their qualifications.

`Integral integrand` asks for the existing finite signed integral.
It is exact by default. `Unbiased[delivery] request` and
`Consistent[delivery] request` qualify that mathematical request and select
an estimator or estimator sequence as the delivered artifact. Consistency
means convergence in probability at every input.

For example, with the corresponding interfaces in scope:

```
Answer subject
  (Consistent[sequenceDelivery] (Integral integrand)) program
```

The source stays in `Answer`. The default integral interface is a mathematical
Lean value, with no executable-scalar claim. The low-level form
`Integral[scalarDelivery] integrand` selects another scalar representation.
Bracketed qualifier interfaces specify the candidate artifact independently.
Qualification needs an exact mathematical witness, but does not require an
executable exact answer: `Answer.ofGuarantee` constructs it from a source law,
a guarantee, and a candidate realizer.

These scoped forms expand to `realIntegralRequest` and generic `qualify`.
`Qualified[delivery, guarantee] request` admits any witness relation, including
`Guarantee.comp` and `Guarantee.conj`. Conjunction relates the same exact
witness and candidate through one delivery interface. The existing nonnegative
extended integral form remains `Continuous.integralRequest`.
-/

namespace RePPL.Ag.Qualifications

/-- An exact finite signed integral with mathematical-value delivery. -/
scoped macro "Integral" integrand:term:arg : term =>
  `(RePPL.Ag.Continuous.realIntegralRequest
    (RePPL.Ag.Continuous.semanticValue _) $integrand)

/-- The low-level integral form with an explicit scalar delivery interface. -/
scoped macro "Integral[" delivery:term "]" integrand:term:arg : term =>
  `(RePPL.Ag.Continuous.realIntegralRequest $delivery $integrand)

/-- An open qualification with an explicit candidate delivery interface. -/
scoped macro "Qualified[" delivery:term "," guarantee:term "]" anchor:term:arg : term =>
  `(RePPL.Ag.qualify $anchor $delivery $guarantee)

/-- An estimator whose expectation equals the requested real-valued witness. -/
scoped macro "Unbiased[" delivery:term "]" anchor:term:arg : term =>
  `(RePPL.Ag.qualify $anchor $delivery RePPL.Ag.Continuous.unbiased)

/-- An estimator sequence converging in probability to the requested witness. -/
scoped macro "Consistent[" delivery:term "]" anchor:term:arg : term =>
  `(RePPL.Ag.qualify $anchor $delivery RePPL.Ag.Continuous.consistentInProbability)

end RePPL.Ag.Qualifications
