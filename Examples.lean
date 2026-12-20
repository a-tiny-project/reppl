module

public import Examples.Aggregated

/-! # Examples

`import Examples` loads every example: each module under `Examples/`. Top-level
files under `Examples/` are self-contained reader walkthroughs and scripts.
`Examples/Studies/` holds multi-module inference and compiler studies,
`Examples/Papers/` holds literature reproductions, and `Examples/Domains/` holds
reusable domain modeling components. The examples build on the library alone,
and `RePPL` imports none of them. Trust's `trust-aggregate` writes the imports
in `Examples.Aggregated` alongside those in `RePPL.Aggregated`. -/

@[expose] public section
