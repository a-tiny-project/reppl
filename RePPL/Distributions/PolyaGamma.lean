module

public import RePPL.Distributions.PolyaGamma.Identity
public import RePPL.Distributions.PolyaGamma.Code
public import RePPL.Distributions.PolyaGamma.Prob
public import RePPL.Distributions.PolyaGamma.Variational

@[expose] public section

/-! # Polya-Gamma augmentation, declarative `Prob` transitions, PG-CAVI, and MacKay moderation

Umbrella re-export of:
- `RePPL.Distributions.PolyaGamma.Identity`: exact Polson-Scott-Windle bridge,
  scalar and linear-Gaussian network conditional posterior proofs, elementary
  Jaakkola-Jordan / PG-CAVI variational lower bound, and MacKay probit
  moderation theorems.
- `RePPL.Distributions.PolyaGamma.Code`: Choir-lowerable pure `ch def`
  combinators and `eval` proofs on `base`.
- `RePPL.Distributions.PolyaGamma.Prob`: declarative `Prob` and `SFin`
  Bernoulli-logit scoring and exact conditional Gaussian Polya-Gamma transitions
  with `FirstOrderInterpretation` kernel and `PG(1, 0)` mixture bridge proofs.
- `RePPL.Distributions.PolyaGamma.Variational`: multi-site multi-feature PG-CAVI
  ELBO monotonicity proofs and composable Choir-lowerable window sweep kernel
  plugging into `RePPL.Inference.SMC.Consolidation`.
-/
