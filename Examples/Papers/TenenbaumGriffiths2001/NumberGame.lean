module

public import Examples.Domains.Cognition.Concepts

meta import RePPL.Inference.Core.Tactic.Options

/-! # Generalization, similarity, and Bayesian inference

Joshua B. Tenenbaum and Thomas L. Griffiths, “Generalization, similarity, and Bayesian
inference,” *Behavioral and Brain Sciences 24* (2001), 629–640 in the author copy, DOI
10.1017/S0140525X01000061. This file implements Figure 5's explicitly named 33 mathematical
hypothesis families, a uniform prior on those hypotheses, and strong-sampling evidence 60.
`forward` draws from the prior and tests query membership; it is not the conditioned Figure 5
result.

The extension lists are **reconstructed input** from the caption over integers 1..100. Powers
include exponent 0; repeated two-digit values are 11..99; the stated “less than 100” extension
excludes 100. Starting powers at exponent 1 would not affect conditioning on 60, which belongs
to none of those power families. Hypothesis identities and prior mass remain distinct even when
extensions coincide.

`SOURCES.json` records the public author copy, hash and rights. The paper's original figures are
not redistributed. Normalized conditional inference is requested only through existing general
rules. Results those rules cannot supply remain unreproduced. No handwritten posterior sum
or model-specific certificate is provided. -/

set_option reppl.derive.production true

@[expose] public section

namespace Examples.Papers.TenenbaumGriffiths2001.NumberGame

open RePPL.Ch Examples.Domains.Cognition.Concepts

ch def even ⊢ Hypothesis :=
  (1, (50, [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100]))

ch def odd ⊢ Hypothesis :=
  (1, (50, [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 65, 67, 69, 71, 73, 75, 77, 79, 81, 83, 85, 87, 89, 91, 93, 95, 97, 99]))

ch def prime ⊢ Hypothesis :=
  (1, (25, [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]))

ch def square ⊢ Hypothesis :=
  (1, (10, [1, 4, 9, 16, 25, 36, 49, 64, 81, 100]))

ch def cube ⊢ Hypothesis :=
  (1, (4, [1, 8, 27, 64]))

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

ch def power2 ⊢ Hypothesis :=
  (1, (7, [1, 2, 4, 8, 16, 32, 64]))

ch def power3 ⊢ Hypothesis :=
  (1, (5, [1, 3, 9, 27, 81]))

ch def power4 ⊢ Hypothesis :=
  (1, (4, [1, 4, 16, 64]))

ch def power5 ⊢ Hypothesis :=
  (1, (3, [1, 5, 25]))

ch def power6 ⊢ Hypothesis :=
  (1, (3, [1, 6, 36]))

ch def power7 ⊢ Hypothesis :=
  (1, (3, [1, 7, 49]))

ch def power8 ⊢ Hypothesis :=
  (1, (3, [1, 8, 64]))

ch def power9 ⊢ Hypothesis :=
  (1, (3, [1, 9, 81]))

ch def power10 ⊢ Hypothesis :=
  (1, (3, [1, 10, 100]))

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

ch def repeated ⊢ Hypothesis :=
  (1, (9, [11, 22, 33, 44, 55, 66, 77, 88, 99]))

ch def less100 ⊢ Hypothesis :=
  (1, (99, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99]))

ch def hypotheses ⊢ List Hypothesis :=
  [even, odd, prime, square, cube, multiple3, multiple4, multiple5, multiple6, multiple7, multiple8, multiple9, multiple10, power2, power3, power4, power5, power6, power7, power8, power9, power10, ending1, ending2, ending3, ending4, ending5, ending6, ending7, ending8, ending9, repeated, less100]

-- ANCHOR: number-game
ch def model (query : ℕ) ⊢ Measure 𝔹 :=
  Examples.Domains.Cognition.Concepts.model hypotheses [60] true query

ch def forward (query : ℕ) ⊢ Prob 𝔹 := do
  let hypothesis ← draw hypotheses
  return contains hypothesis.2.2 query
-- ANCHOR_END: number-game

end Examples.Papers.TenenbaumGriffiths2001.NumberGame
