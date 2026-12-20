module
import Lean.Meta.Tactic.Simp.RegisterCommand

meta import Lean.Meta.Tactic.Simp.Attr
public meta import Lean.Meta.Tactic.Simp.Simproc
public import Lean.Meta.Basic
import RePPL.Ch.Registry.Provenance
public meta import RePPL.Ch.Registry.Provenance
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Parser.Extension
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Parser.Extension
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! # The registries of the client interface

`@[safe_rule]` registers a safety rule, a theorem concluding `Safe phrase
region`, under the head constant its phrase exposes by reducible unfolding.
The `safe` tactic (`Safe/Tactic.lean`) applies the rules registered at a goal's
head. `meaning_simps` is the simp set of `meaning` and `meaningOn` equations
that clients rewrite with in place of unfolding the sealed semantics.

A registered rule or equation is proved from the rules and the owners'
equations, never against a sealed body: `Tests.Audit.ImportDirection` checks that each
one is declared in an owner or in a module that holds no `import all` of a
sealed module. -/

namespace RePPL.Ch.Meaning.Safe.TacticAttr

open Lean Meta

/-- The equations of `meaning` and `meaningOn` at each construct, and the
lookups they leave. -/
register_simp_attr meaning_simps

meta initialize RePPL.Ch.Registry.Provenance.recordAttribute `meaning_simps

/-- The registered safety rules, each under the head constant of the phrase it
concludes about. -/
initialize safeRuleExtension : SimpleScopedEnvExtension (Name × Name) (NameMap (Array Name)) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun rules (head, rule) => rules.insert head (((rules.find? head).getD #[]).push rule)
  }

/-- The phrase a safety statement `Safe phrase region` is about. -/
def safePhrase? (type : Expr) : Option Expr :=
  if type.isAppOfArity `RePPL.Ch.Meaning.Safe 4 then some (type.getArg! 2) else none

/-- Expose a phrase's constructor. When reduction stops on a projection,
keep the application so its named projection can index a rule. -/
def phraseForm (phrase : Expr) : MetaM Expr := do
  let exposed ← whnfR phrase
  return if exposed.isProj then phrase.consumeMData else exposed

/-- The constant under which a phrase's safety rules are registered. -/
def phraseHead? (phrase : Expr) : MetaM (Option Name) := return (← phraseForm phrase).getAppFn.constName?

initialize registerBuiltinAttribute {
  name := `safe_rule
  descr := "register a safety rule `… → Safe phrase region` under its phrase's head constant, \
    which the `safe` tactic applies at a goal with that head"
  applicationTime := .afterCompilation
  add := fun declName stx attributeKind => do
    Attribute.Builtin.ensureNoArgs stx
    let type := (← getConstInfo declName).type
    let head? ← MetaM.run' <| forallTelescope type fun _ conclusion => do
      match safePhrase? conclusion with
      | some phrase => phraseHead? phrase
      | none => return none
    let some head := head?
      | throwError "{declName}: `@[safe_rule]` needs a statement `… → Safe phrase region` \
          whose phrase has a head constant"
    safeRuleExtension.add (head, declName) attributeKind
    Registry.Provenance.record `safe_rule declName attributeKind
}

register_option reppl.safe.searchHeartbeats : Nat := {
  defValue := 0
  descr := "the heartbeats, in thousands, that one `safe` search may take between all its \
    candidates. Each candidate keeps its own budget as well (`reppl.safe.candidateHeartbeats`). \
    0 leaves only the enclosing limit."
}

register_option reppl.safe.candidateHeartbeats : Nat := {
  defValue := 20000
  descr := "the heartbeats, in thousands, that one rule candidate of a `safe` search may take, \
    its premises' searches included, before it counts as stopped and the next candidate is \
    tried. 0 leaves only the enclosing limit."
}

/-- The rules registered at a head constant, in registration order. -/
def safeRules (environment : Environment) (head : Name) : Array Name :=
  ((safeRuleExtension.getState environment).find? head).getD #[]

/-- Every registered rule. -/
def allSafeRules (environment : Environment) : Array Name :=
  (safeRuleExtension.getState environment).foldl (init := #[]) fun found _ rules => found ++ rules

end RePPL.Ch.Meaning.Safe.TacticAttr

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
