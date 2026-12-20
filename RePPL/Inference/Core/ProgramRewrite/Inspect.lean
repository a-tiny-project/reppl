module

public import RePPL.Inference.Core.ProgramRewrite
public import Lean.Expr

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Core.ProgramRewrite

open Lean

def predicateSource? (predicate : Expr) : Option Expr := do
  let (``Ch.Meaning.Rewrite.LawRefines, #[_, judgment, source]) := predicate.eta.getAppFnArgs | none
  guard (judgment.isAppOf ``Ch.Syntax.Core.Judgment.code)
  return source

def source? (type : Expr) : Option Expr := do
  let (``Subtype, #[_, predicate]) := type.getAppFnArgs | none
  predicateSource? predicate

end RePPL.Inference.Core.ProgramRewrite
