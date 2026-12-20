module

import Lean.Parser.Term
public import Lean.Environment

@[expose] public section

/-! The templates the `template` command has read and that wait for their
`contract`. `RePPL.Inference.Density.Template` imports this module as `meta`, so
every module that can run either command runs the store's initializer. -/

set_option autoImplicit false

namespace RePPL.Inference.Density.Template

open Lean

/-- A template the command has read, before its contract. -/
structure Pending where
  command : Syntax
  doc : Option (TSyntax ``Lean.Parser.Command.docComment)
  name : Ident
  declName : Name
  binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)
  conclusion : Term
  exhibit : Term
  deriving Inhabited

namespace Pending

initialize pendingTemplates : EnvExtension (NameMap Pending) ←
  registerEnvExtension (pure {})

end Pending

end RePPL.Inference.Density.Template
