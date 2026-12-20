module

public import Examples.Papers.Tenenbaum2000.NumberGame

meta import RePPL.Inference.Core.Tactic.Options

/-! # The thesis number game

This file is a **reconstructed input** client of the full interval/mathematical mixture in
`Examples/Papers/Tenenbaum2000/NumberGame.lean`. It enumerates the 34 mathematical families
actually listed in Table 2, p. 211 of Joshua B. Tenenbaum, *A Bayesian framework for concept
learning*, MIT thesis (1999), and uses the thesis settings lambda = 2/3 and scale = 10. It
retains duplicate extensions as distinct hypotheses. Powers start at exponent 1, matching the
thesis's introductory enumeration. The thesis also claims 40 mathematical hypotheses and 5,090
total on pp. 211–213; the listed families yield 34 + 5,050 = 5,084. Six families are not
invented to force its claimed count. These inputs are separate from the 2000 paper's implied 33
and BBS 2001's explicit 33.

The reconstructed thesis mathematical group normalizes over its 34 listed rows, so its per-row
prior is lambda/34 rather than the text’s lambda/40. Multiples of 10 and the ending-in-0 family
remain distinct rows with equal extensions. This discrepancy is explicit; no claim is made that
the reconstruction is the missing 40-row original.

`SOURCES.json` pins legal public copies and their rights. PDFs remain outside the repository and
are fetched manually from the recorded URLs, outside every build. Posterior figure comparisons
await the original matrices and unchanged general inference rules; no whole-model proof or
paper-specific sampler is supplied. Model-computation checks live in
`Tests/Examples/Papers/ConceptModels.lean`. -/

set_option reppl.derive.production true

@[expose] public section

namespace Examples.Papers.Tenenbaum1999.NumberGame

open RePPL.Ch Examples.Domains.Cognition.Concepts

ch def odd ⊢ Hypothesis :=
  (1, (50, [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 65, 67, 69, 71, 73, 75, 77, 79, 81, 83, 85, 87, 89, 91, 93, 95, 97, 99]))

ch def even ⊢ Hypothesis :=
  (1, (50, [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100]))

ch def square ⊢ Hypothesis :=
  (1, (10, [1, 4, 9, 16, 25, 36, 49, 64, 81, 100]))

ch def cube ⊢ Hypothesis :=
  (1, (4, [1, 8, 27, 64]))

ch def prime ⊢ Hypothesis :=
  (1, (25, [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]))

ch def multiple3 ⊢ Hypothesis :=
  (1, (33, [3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 42, 45, 48, 51, 54, 57, 60, 63, 66, 69, 72, 75, 78, 81, 84, 87, 90, 93, 96, 99]))

ch def multiple4 ⊢ Hypothesis :=
  (1, (25, [4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72, 76, 80, 84, 88, 92, 96, 100]))

ch def multiple5 ⊢ Hypothesis :=
  (1, (20, [5, 10, 15, 20, 25, 30, 35, 40, 45, 50, 55, 60, 65, 70, 75, 80, 85, 90, 95, 100]))

ch def multiple6 ⊢ Hypothesis :=
  (1, (16, [6, 12, 18, 24, 30, 36, 42, 48, 54, 60, 66, 72, 78, 84, 90, 96]))

ch def multiple7 ⊢ Hypothesis :=
  (1, (14, [7, 14, 21, 28, 35, 42, 49, 56, 63, 70, 77, 84, 91, 98]))

ch def multiple8 ⊢ Hypothesis :=
  (1, (12, [8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96]))

ch def multiple9 ⊢ Hypothesis :=
  (1, (11, [9, 18, 27, 36, 45, 54, 63, 72, 81, 90, 99]))

ch def multiple10 ⊢ Hypothesis :=
  (1, (10, [10, 20, 30, 40, 50, 60, 70, 80, 90, 100]))

ch def multiple11 ⊢ Hypothesis :=
  (1, (9, [11, 22, 33, 44, 55, 66, 77, 88, 99]))

ch def multiple12 ⊢ Hypothesis :=
  (1, (8, [12, 24, 36, 48, 60, 72, 84, 96]))

ch def power2 ⊢ Hypothesis :=
  (1, (6, [2, 4, 8, 16, 32, 64]))

ch def power3 ⊢ Hypothesis :=
  (1, (4, [3, 9, 27, 81]))

ch def power4 ⊢ Hypothesis :=
  (1, (3, [4, 16, 64]))

ch def power5 ⊢ Hypothesis :=
  (1, (2, [5, 25]))

ch def power6 ⊢ Hypothesis :=
  (1, (2, [6, 36]))

ch def power7 ⊢ Hypothesis :=
  (1, (2, [7, 49]))

ch def power8 ⊢ Hypothesis :=
  (1, (2, [8, 64]))

ch def power9 ⊢ Hypothesis :=
  (1, (2, [9, 81]))

ch def power10 ⊢ Hypothesis :=
  (1, (2, [10, 100]))

ch def ending0 ⊢ Hypothesis :=
  (1, (10, [10, 20, 30, 40, 50, 60, 70, 80, 90, 100]))

ch def ending1 ⊢ Hypothesis :=
  (1, (10, [1, 11, 21, 31, 41, 51, 61, 71, 81, 91]))

ch def ending2 ⊢ Hypothesis :=
  (1, (10, [2, 12, 22, 32, 42, 52, 62, 72, 82, 92]))

ch def ending3 ⊢ Hypothesis :=
  (1, (10, [3, 13, 23, 33, 43, 53, 63, 73, 83, 93]))

ch def ending4 ⊢ Hypothesis :=
  (1, (10, [4, 14, 24, 34, 44, 54, 64, 74, 84, 94]))

ch def ending5 ⊢ Hypothesis :=
  (1, (10, [5, 15, 25, 35, 45, 55, 65, 75, 85, 95]))

ch def ending6 ⊢ Hypothesis :=
  (1, (10, [6, 16, 26, 36, 46, 56, 66, 76, 86, 96]))

ch def ending7 ⊢ Hypothesis :=
  (1, (10, [7, 17, 27, 37, 47, 57, 67, 77, 87, 97]))

ch def ending8 ⊢ Hypothesis :=
  (1, (10, [8, 18, 28, 38, 48, 58, 68, 78, 88, 98]))

ch def ending9 ⊢ Hypothesis :=
  (1, (10, [9, 19, 29, 39, 49, 59, 69, 79, 89, 99]))

ch def table2 ⊢ List Hypothesis :=
  [odd, even, square, cube, prime, multiple3, multiple4, multiple5, multiple6, multiple7, multiple8, multiple9, multiple10, multiple11, multiple12, power2, power3, power4, power5, power6, power7, power8, power9, power10, ending0, ending1, ending2, ending3, ending4, ending5, ending6, ending7, ending8, ending9]

-- ANCHOR: thesis-table2
ch def reconstructed (examples : List ℕ) (query : ℕ) ⊢ Measure 𝔹 :=
  Tenenbaum2000.NumberGame.model table2 examples (2/3) 10 true query
-- ANCHOR_END: thesis-table2

end Examples.Papers.Tenenbaum1999.NumberGame
