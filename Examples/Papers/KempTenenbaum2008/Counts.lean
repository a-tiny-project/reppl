module

public import Examples.Domains.Cognition.Structural.Counts
meta import Examples.Domains.Cognition.Structural.Counts

meta import RePPL.Inference.Core.Tactic.Options

/-! # Structural form discovery

Kemp and Tenenbaum's [2008 paper](https://doi.org/10.1073/pnas.0802631105) chooses a structural
form and its best graph jointly. This directory currently implements the count component of its
normalized structure prior. The Gaussian and relational likelihoods, grammar search and fitted
figures remain unimplemented.

This file returns the ten rows of Supporting Information Table S1 for a nonempty list of cluster
labels. Labels are unit values, so a list of length k supplies k. The shared functions in
`Examples/Domains/Cognition/Structural/Counts.lean` use exact positive arithmetic and list
folds. The order is partition, directed chain, undirected chain, order, connected, directed
ring, undirected ring, directed hierarchy, undirected hierarchy, and tree.

For k = 4 the result is `[1, 24, 12, 24, 1, 6, 3, 64, 16, 3]`. These are instances of the
paper's formulas, not a numeric table printed in the article. The released `structcounts.m`
supplies the one- and two-cluster symmetry cases; the empty list returns no rows. No random
draws or observations are needed for this combinatorial component.

The runtime checks in `Tests/Examples/Papers/KempTenenbaum2008/Counts.lean` lower the Church
values to Choir and evaluate exact rational counts at k = 1, 2, 3, 4, 5, 6 and 8, including the
low-order symmetry cases and invalid empty input.
`Tests.Examples.Papers.KempTenenbaum2008.Counts.run` runs them, also included in the ordinary
examples suite. This is lowered reference execution; it does not establish native or WASM
execution, a general combinatorial counting theorem, or reproduction of the paper's fitted
graphs.

The reference data and code stay outside the repository because their release contains no
redistribution grant. `provenance.json` records source URLs, retrieval times and SHA-256 hashes.
No author code was executed. The animal archive has 33 × 102 features after documented removal
of four all-zero columns from the collected 106; the main article describes 106 and its
developmental illustration uses effective counts 5, 20 and 110. A later reproduction must report
which input it uses. -/

set_option reppl.derive.production true

@[expose] public section

namespace Examples.Papers.KempTenenbaum2008.Counts

open RePPL.Ch Examples.Domains.Cognition.Structural.Counts

-- ANCHOR: table-s1
ch def tableS1 (clusters : Count) ⊢ Prob (List ℝ>0) :=
  pure (structureCounts clusters)
-- ANCHOR_END: table-s1

end Examples.Papers.KempTenenbaum2008.Counts
