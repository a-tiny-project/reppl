module

public import RePPL.Ch.Meaning.Safe.Certificate
public import RePPL.Distributions.Normal.Direct.Law
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # The direct Gaussian's safety certificate

The direct Gaussian is one promote: two uniform draws and a Box–Muller arm
whose casts fail only on the null set where the radius draw is one. Its
certificate is the sampler with `Law.gaussianDirect_safe`, which covers a call
`gaussianDirect (m, s)` at admitted parameters wherever code draws it, so an
acceptance stated over certificates (`Ch.Meaning.Safe.Generative`, Choir's
`PlainWith`) takes it.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Direct.Certificates

open RePPL.Ch.Meaning.Safe (Certificate)

/-- The direct Gaussian at its parameters, safe everywhere. -/
def sampler : Certificate := ⟨_, _, Code.gaussianDirect, Law.gaussianDirect_safe⟩

/-- The certificates a direct Gaussian draw needs. -/
def all : List Certificate := [sampler]

end RePPL.Distributions.Normal.Direct.Certificates

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
