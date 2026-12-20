module

public meta import Trust.Claim
public import RePPL.Aggregated

/-! # RePPL

`import RePPL` loads the library under `RePPL/`. Before building the library,
Lake runs `trust-aggregate` to generate the imports in `RePPL.Aggregated`.
Examples and the execution commands have separate roots, `Examples` and
`RePPLRun`. -/

@[expose] public section
