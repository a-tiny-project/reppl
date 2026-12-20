module

public import Examples.Aggregated

/-! # RePPL examples

Import one example, e.g. `Examples.WeightedCoin`, to follow a model from its
definition through the construction and proof of an inference algorithm.
`import Examples` loads the whole collection.

The files directly under `Examples/` are self-contained. `Studies/` contains
larger examples that span several modules, `Papers/` contains reproductions of
published work, and `Domains/` defines models we reuse across examples.

Lake uses `trust-aggregate` to generate `Examples.Aggregated`. The examples
depend on `RePPL`, so importing the library alone leaves them out. -/

@[expose] public section
