module

public import Lean.Meta.Basic
import Lean.Util.Recognizers
public import RePPL.Ch.Syntax.Binding.Substitution
import RePPL.Ch.Registry.Provenance
public meta import RePPL.Ch.Registry.Provenance

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Binding.SubstRule

open Lean Meta Core

initialize rules : SimpleScopedEnvExtension (Name × Nat × Name) (NameMap (Nat × Name)) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun table (op, arity, rule) => table.insert op (arity, rule)
  }

def lookup (env : Environment) (op : Name) (arity : Nat) : Option Name := do
  let (expected, rule) ← (rules.getState env).find? op
  guard (arity == expected)
  return rule

def operator? (decl : ConstantInfo) : MetaM (Option (Name × Nat)) :=
  forallTelescope decl.type fun vars conclusion => do
    let some (_, lhs, rhs) := conclusion.eq? | return none
    unless lhs.isAppOfArity ``Phrase.subst 5 && vars.size >= 4 do return none
    let #[src, _, original, tgt, sub] := lhs.getAppArgs | return none
    let .app f x := original | return none
    let .const op levels := f.getAppFn | return none
    let params := vars.extract 0 (vars.size - 4)
    unless levels == decl.levelParams.map Level.param && vars == params ++ #[src, tgt, sub.eta, x] &&
        f.getAppArgs == #[src] ++ params do return none
    let .app g y := rhs | return none
    unless g == mkAppN (mkApp f.getAppFn tgt) params && y.isAppOfArity ``Phrase.subst 5 do
      return none
    let #[src', _, input, tgt', sub'] := y.getAppArgs | return none
    unless #[src', input, tgt', sub'.eta] == #[src, x, tgt, sub.eta] do return none
    return some (op, original.getAppNumArgs)

initialize registerBuiltinAttribute {
  name := `phrase_subst
  descr := "push substitution through an operator with static parameters and one phrase argument"
  add := fun decl stx kind => do
    Attribute.Builtin.ensureNoArgs stx
    let info ← getConstInfo decl
    let some (op, arity) ← MetaM.run' (operator? info)
      | throwError "{decl}: `@[phrase_subst]` needs `∀ params… Γ Δ σ x, \
          (op Γ params… x).subst σ = op Δ params… (x.subst σ)`"
    rules.add (op, arity, decl) kind
    RePPL.Ch.Registry.Provenance.record `phrase_subst decl kind
}

end RePPL.Ch.Syntax.Binding.SubstRule
