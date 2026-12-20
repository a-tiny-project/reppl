module

public import RePPL.Ch.Meaning.Space.Traversal
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Space.Renaming

open Probability

/-- Contravariant context action of typed source renaming. -/
noncomputable def renameEnvironment {source target : Syntax.Core.Ctx}
    (contextMap : Syntax.Binding.Renaming source target) :
    QuasiBorel.Hom (Types.environment target) (Types.environment source) :=
  Traversal.assemble (fun boundVar => Types.lookup (contextMap boundVar))

/-- Lifting a renaming under a binder keeps pointwise agreement at any new head. -/
@[trust_claim] theorem renamed_agreement {source target : Syntax.Core.Ctx} {bound : Syntax.Type.Ty}
    (contextMap : Syntax.Binding.Renaming source target)
    (input : (Types.environment target).Carrier) (original : (Types.environment source).Carrier)
    (agreement : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
      Types.lookup (contextMap boundVar) input = Types.lookup boundVar original)
    (argument : (Types.space bound).Carrier) :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (bound :: source) ty),
      Types.lookup (contextMap.lift boundVar) (argument, input) =
        Types.lookup boundVar (argument, original) := by
  intro ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar => exact agreement boundVar

end RePPL.Ch.Meaning.Space.Renaming
