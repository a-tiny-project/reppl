module

public import Probability.Real.Grind.Basic

/-! Opt-in `grind` algebra for the selected real carrier.

Real algebra in probability is stated through explicit operations on
`selection.Carrier`, so a proof that only reassociates, distributes, or moves
summands across an inequality has to spell every step as a rewrite. Core `grind`
decides commutative-ring equalities and linear order over any type with
`Lean.Grind` instances. This module gives the carrier those instances, built
from the proved laws: `CommRing`, `Field` (with `inverse zero = zero` as the
junk value), `IsCharP _ 0`, the linear order classes, and `OrderedRing`. Numerals
and casts go through `selection.ofRat`, so `selection.ofRat 2` and the numeral
`2` agree by `rfl`. Every field is satisfied.

The instances are scoped to `Probability.Real.Grind`. A file that never opens the
namespace keeps the explicit interface of the Real boundary: no `+`, `*`, or
`≤` resolves on the carrier, and public statements keep their explicit form.
The `real_grind` tactic opens the namespace for one call. It rewrites the
explicit operations to notation by the `rfl` bridges below and runs `grind`.
-/

set_option autoImplicit false

/-- `real_grind` closes a goal about the selected real carrier stated through
the explicit operations. It rewrites `add`, `mul`, `neg`, `sub`, `inverse`,
`div`, `le`, `lt`, `zero`, `one` and numeral `ofRat` in the goal and every
hypothesis to notation, then runs `grind` with the scoped instances of
`Probability.Real.Grind` open. Optional `grind` parameters pass through. -/
syntax (name := realGrind) "real_grind"
  (" [" withoutPosition(Lean.Parser.Tactic.grindParam,*) "]")? : tactic

macro_rules
  | `(tactic| real_grind $[[$params,*]]?) => `(tactic|
      open scoped Probability.Real.Grind in
      ((try simp only [Probability.Real.Grind.add_eq, Probability.Real.Grind.mul_eq,
          Probability.Real.Grind.neg_eq, Probability.Real.Grind.sub_eq,
          Probability.Real.Grind.inverse_eq, Probability.Real.Grind.div_eq,
          Probability.Real.Grind.le_eq, Probability.Real.Grind.lt_eq,
          Probability.Real.Grind.zero_eq, Probability.Real.Grind.one_eq,
          Probability.Real.Grind.ofRat_ofNat] at *) <;>
       grind $[[$params,*]]?))
