set_option autoImplicit false

namespace RePPL.Ag

/-- The register that owns a premise, by the kind of artifact that discharges
it. The four are the paper's.

- `construct`: a construction with its proof, `Σ Q, Prf (Ψ Q)`. A structural
  rule of the fold, and the interpretation or measurability evidence a hole
  leaves, are constructions.
- `rep`: a representation artifact with the equation that says what it
  denotes, such as a finite table or a supremum bound.
- `prf`: a proposition. Every finite semantic premise is one, as is a
  registered law and the normalizability a `normalize` node needs.
- `ans`: a complete answer to a request, such as a registered answer family. -/
inductive Register : Type where
  | construct
  | rep
  | prf
  | ans
  deriving DecidableEq, Repr, Inhabited

/-- The named premises an answer can leave: the mathematical premises a finite
Agora semantics must discharge, and the contracts of external contributions
closed by name rather than by a checked artifact. -/
inductive PremiseName : Type where
  | finiteReturn
  | finiteScore
  | finiteLift
  | finiteBind
  | finiteCases
  | uniformThreshold
  | normalization
  | normalizedLaw
  | functionality
  | finiteBoolSuperpose
  | finiteSuperpose
  | finiteVmap
  | externalIntegral
  | externalSampler
  | externalDensity
  deriving DecidableEq, Repr

/-- The premises an answer consumed, in the order it consumed them. -/
inductive Ledger : Type where
  | nil
  | cons (register : Register) (name : PremiseName) (rest : Ledger)
  deriving DecidableEq, Repr

/-- Concatenate two ledgers, keeping the first ledger's entries in front. -/
def Ledger.append : Ledger → Ledger → Ledger
  | .nil, second => second
  | .cons register name rest, second => .cons register name (rest.append second)

end RePPL.Ag
