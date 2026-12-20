module

public import Examples.Domains.Cognition.Structural.Counts
meta import Examples.Domains.Cognition.Structural.Counts

meta import RePPL.Inference.Core.Tactic.Options

/-! # Counting structures

Kemp and Tenenbaum's [2008 paper](https://doi.org/10.1073/pnas.0802631105)
infers a structural form together with a graph of that form. To normalize the
prior we need to count how many structures each form admits on `k` labeled
clusters.

We represent the clusters by a list of `k` unit values. For a nonempty list
the result follows the order of Table S1 in the supporting information. The
ten forms are partition, directed chain, undirected chain, order, connected,
directed ring, undirected ring, directed hierarchy, undirected hierarchy and
tree. For `k = 4` the formulas give `[1, 24, 12, 24, 1, 6, 3, 64, 16, 3]`. The
symmetry cases for one and two clusters follow the authors' `structcounts.m`.
The empty list gives no rows.

`Examples.Domains.Cognition.Structural.Counts` computes these counts with
exact arithmetic and list folds. Fitting the graphs would also require the
Gaussian and relational likelihoods, the grammar search and a choice of data.
For the animal features the archive has 33 rows and 102 columns after removing
four columns of zeros. The paper describes 106 features and uses effective
counts of 5, 20 and 110 in its developmental illustration. The example
includes neither the authors' code nor their data. -/

set_option reppl.derive.production true

@[expose] public section

namespace Examples.Papers.KempTenenbaum2008.Counts

open RePPL.Ch Examples.Domains.Cognition.Structural.Counts

ch def tableS1 (clusters : Count) ⊢ Prob (List ℝ>0) :=
  pure (structureCounts clusters)

end Examples.Papers.KempTenenbaum2008.Counts
