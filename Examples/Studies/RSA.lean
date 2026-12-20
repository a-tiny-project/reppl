module
public import RePPL.Ch.Surface.Derived.Normalize
import RePPL.Ch.Surface.Notation
public import RePPL.Ch.Surface.Derived.Bool

public import RePPL.Inference.Exact.Enumerated
public import RePPL.Inference.Derive.Command
public import RePPL.Inference.Exact.Inner
public import RePPL.Ch.Carrier.Stock.Real
public import Probability.Analysis.Exponential
meta import RePPL.Inference.Derive.Command
public meta import RePPL.Inference.Exact.Enumerated
meta import RePPL.Inference.Exact.Inner

@[expose] public section

/-! Rational Speech Acts: the scalar implicature of "some".

A state is whether all of a group did something, and a word is whether the
speaker says "all" or "some". Each level is a normalized program over a fair
prior:
- the literal listener hears a word and keeps the states it is true of;
- the speaker, in a state, scores each word by the literal listener's
  probability of that state, sharpened to the power 3/2;
- the pragmatic listener hears a word and scores each state by the speaker's
  probability of that word.

The speaker and the pragmatic listener read the level below through `prob`,
whose runtime receipt is derived automatically from the registered exact
program. RSA/Laws.lean proves the closed-form laws of each level.
-/

set_option autoImplicit false
set_option reppl.derive.production true

namespace Examples.Studies.RSA

open RePPL

open Ch Ch.Syntax.Core
open RePPL.Ch.Syntax.Type.Domain hiding positive
open RePPL.Inference.Core RePPL.Inference.Core.Request RePPL.Inference.Derive
open RePPL.Inference.Exact.Blocks.ExactBlock RePPL.Inference.Exact.Requests
open scoped Rat

def half : RatIn .unitInterval := ⟨1 / 2, by decide +kernel⟩

ch def literalListener (word : 𝔹) ⊢ Prob 𝔹 := promote (normalizeOk (do
  let state ← Code.flip half
  score (if word then (if state then 1 else 0) else 1)
  return state))

ch def sharpen (heard : ℝ) : ℝ≥0 :=
  match toPositive? heard with
  | inl _none => 0
  | inr positive => toNNReal (exp ((3 /. 2) * log positive) : ℝ>0)

/-- The speaker, reading the literal listener through `prob` with an
automatically derived runtime receipt. -/
ch def speaker (state : 𝔹) ⊢ Prob 𝔹 := promote (normalizeOk (do
  let word ← Code.flip half
  score (sharpen (toReal (prob (literalListener word) state)))
  return word))

/-- The pragmatic listener, reading the speaker through `prob` with an
automatically derived runtime receipt. -/
ch def pragmaticListener (word : 𝔹) ⊢ Prob 𝔹 := promote (normalizeOk (do
  let state ← Code.flip half
  score (prob (speaker state) word)
  return state))

ch def trueIndicator (value : 𝔹) ⊢ ℝ≥0 := if value then 1 else 0

request literalListenerSampler : NormalizedSampler literalListener := derive
request speakerSampler : NormalizedSampler speaker := derive
request pragmaticListenerSampler : NormalizedSampler pragmaticListener := derive

request literalListenerTrueProb : Integral literalListener trueIndicator := derive
request speakerTrueProb : Integral speaker trueIndicator := derive
request pragmaticListenerTrueProb : Integral pragmaticListener trueIndicator := derive

end Examples.Studies.RSA
