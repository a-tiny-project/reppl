module

public import RePPL.Ch.Meaning.Space.Values
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Space.Traversal

open Probability

/-! Assemble an environment morphism from its typed coordinate maps. Lookup
at a coordinate reads the corresponding map. These shared carrier equations
are independent of any particular program evaluator. -/

/-- Build a QBS environment morphism from its typed coordinate morphisms. -/
noncomputable def assemble {target : Syntax.Core.Ctx} :
    {source : Syntax.Core.Ctx} →
      ({ty : Syntax.Type.Ty} →
        Syntax.Core.Var source ty →
        QuasiBorel.Hom (Types.environment target) (Types.space ty)) →
      QuasiBorel.Hom (Types.environment target) (Types.environment source)
  | [], _ => QuasiBorel.Space.terminate _
  | _ :: _, values =>
      QuasiBorel.Space.pair (values .head) (assemble (fun boundVar => values (.tail boundVar)))

@[simp, trust_claim] theorem lookup_assemble {source target : Syntax.Core.Ctx}
    (values : {ty : Syntax.Type.Ty} →
      Syntax.Core.Var source ty →
      QuasiBorel.Hom (Types.environment target) (Types.space ty))
    {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty)
    (input : (Types.environment target).Carrier) :
    Types.lookup boundVar (assemble values input) = values boundVar input := by
  induction boundVar with
  | head => rfl
  | tail boundVar induction => exact induction _

end RePPL.Ch.Meaning.Space.Traversal
