module

public import RePPL.Ch.Meaning.Safe.Certificate
public import RePPL.Distributions.Normal.Polar.Family.Kernel
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # The polar Gaussian's safety certificates

The polar Gaussian is a promoted retry of one polar attempt, which is itself a
promote: two uniform draws and a classified accept arm whose casts fail on no
draw. Its two certificates are the attempt with `Polar.attempt_safe` and the
sampler with `gaussian_safe`. Together they cover a call `gaussian (m, s)` at
admitted parameters wherever code draws it, so an acceptance stated over
certificates (`Ch.Meaning.Safe.Generative`, Choir's `PlainWith`) takes it.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Polar.Certificates

open RePPL.Ch.Meaning.Safe (Certificate)

/-- One polar attempt, safe everywhere. -/
def attempt : Certificate := ⟨_, _, Polar.attempt, Polar.attempt_safe⟩

/-- The polar Gaussian at its parameters, safe everywhere. -/
def sampler : Certificate := ⟨_, _, Polar.Family.Kernel.gaussian, Polar.Family.Kernel.gaussian_safe⟩

/-- The certificates a polar Gaussian draw needs. -/
def all : List Certificate := [sampler, attempt]

end RePPL.Distributions.Normal.Polar.Certificates

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
