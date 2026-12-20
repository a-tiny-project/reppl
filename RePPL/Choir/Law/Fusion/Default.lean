module

public import RePPL.Choir.Lower.Fusion.Default
public import RePPL.Choir.Law.Fusion.Categorical
public import RePPL.Choir.Law.Sound
meta import Trust.Claim

@[expose] public section

/-! # The assembled fusions are lawful

Each family exports the certificate that its fusion is lawful. This module
installs the certificate of exactly the default selection, `Distributions.fusions`,
built from them (`fusionsLawful`), for the lowering's soundness. At that selection
the categorical code's lowering has its law (`Categorical.lawful_code`).
-/

set_option autoImplicit false

namespace RePPL.Choir.Law.Fusion.Default

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Choir.Lower.Fusion

/-- The certificate of the default selection, and of no other. -/
instance fusionsLawful : @Fusions.Lawful Default.fusions := Categorical.fusionsLawful

namespace Categorical

variable {count : Nat}

/-- The fused code's lowering has its law. -/
@[trust_claim] theorem lawful_code (budget : Dialect.Loops) [NeZero count] {context : Ctx}
    (weights : Val context (.tensor [count] (.real .nonneg)))
    (weightsIH : Sound.Lawful budget weights) :
    Sound.Lawful budget (Distributions.Categorical.Code.code count weights) :=
  Sound.lawful_fused weights Distributions.Categorical.Code.beneath
    Default.Categorical.fused?_beneath weightsIH

end Categorical

end RePPL.Choir.Law.Fusion.Default
