module

public import Examples.Papers.Baker2017.Model
meta import Examples.Papers.Baker2017.Model

meta import RePPL.Inference.Core.Tactic.Options

/-! # Percepts for the Bayesian theory of mind

The model of Baker et al. (2017), and its citation, are in `Model.lean`. This file turns cell
visibility fractions into percept probabilities. Each world-dependent cell is independently seen
with probability `(1-noise)*visibleArea`; otherwise it emits the failure symbol. Supply distinct
observation patterns covering every possible outcome, excluding the failure symbol from object
identities. Rows are normalized as in the release, and the finished state emits the selected
terminal percept. This builds probabilities from supplied areas; it does not compute the
visibility polygons or their cell intersections. Visibility can be fractional even at zero
observation noise. -/

set_option reppl.derive.production true

@[expose] public section

namespace Examples.Papers.Baker2017.Perception

open scoped RePPL
open RePPL.Ch Examples.Domains.Cognition

-- ANCHOR: visible-area-percepts
ch def visibilityObservations {s w c o k : Nat}
    (objects : ((Fin [k])^[c])^[w]) (patterns : ((Fin [k])^[c])^[o])
    (failureSymbol : Fin [k]) (visibleAreas : ((𝕀^[c])^[s])^[w])
    (noise : 𝕀) (finished : Fin [s]) (terminalPercept : Fin [o])
    ⊢ ((ℝ≥0^[o])^[s])^[w] :=
  ⟨world position ↦
    if position == finished then
      ⟨observed ↦ if observed == terminalPercept then 1 else 0⟩
    else
      Planning.normalizeWeights ⟨observed ↦
        ∏ cell,
          let seen := (1 - toReal noise) * toReal visibleAreas[world, position, cell]
          if patterns[observed, cell] == failureSymbol then
            toNNReal (1 - seen)
          else if patterns[observed, cell] == objects[world, cell] then
            toNNReal seen
          else 0⟩⟩

-- ANCHOR_END: visible-area-percepts

end Examples.Papers.Baker2017.Perception
