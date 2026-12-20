module

public import RePPL.Inference.Density.Law
public import RePPL.Ch.Surface.Notation
public meta import RePPL.Ch.Surface.Notation
public meta import RePPL.Ch.Registry.Provenance
public meta import Lean.OriginalConstKind
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Density

open Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning.Space.Types
open Probability.QuasiBorel

def IsLikelihood {context : Ctx} {result : Ty} {domain : Domain}
    (draw : Code context .prob result)
    (weight : Val (result :: context) (.real domain)) : Prop :=
  ∃ (supported : (Ch.Carrier.Stock.infer result).isSome = true)
    (answer : Core.Law.LawAnswer
      (Law.densityAt (Hom.identity (environment context)) result (fun _ => Law.stockLaw supported))
      draw)
    (le : domain ≤ .nonneg),
    answer.exhibit.value = if h : domain = .nonneg then h ▸ weight else .widen le weight

@[trust_claim] theorem IsLikelihood.safe {context : Ctx} {result : Ty} {domain : Domain}
    {draw : Code context .prob result} {weight : Val (result :: context) (.real domain)}
    (law : IsLikelihood draw weight) : Ch.Meaning.Safe weight Probability.Measure.Set.univ := by
  obtain ⟨_, answer, le, same⟩ := law
  have executable := answer.exhibit.executable
  rw [same] at executable
  apply Ch.Meaning.Safe.of_pure
  split at executable
  · subst domain
    exact executable
  · exact executable

namespace Observation

open Lean Elab Term

meta initialize likelihoods : SimpleScopedEnvExtension (Name × Name) (NameMap (Array Name)) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun table (draw, weight) =>
      table.insert draw ((table.getD draw #[]).push weight)
  }

meta initialize registerBuiltinAttribute {
  name := `observation
  descr := "register a proved likelihood for `observe y ~ draw …`"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    Attribute.Builtin.ensureNoArgs stx
    let env ← getEnv
    let info ← getConstInfo decl
    let (``IsLikelihood, #[_, _, _, .const draw [], .const weight []]) := info.type.getAppFnArgs
      | throwErrorAt stx "`@[observation]` takes a theorem `IsLikelihood draw weight` \
          naming the draw and its likelihood."
    unless getOriginalConstKind? env decl == some .thm do
      throwErrorAt stx "`@[observation]` takes a theorem."
    if let some previous := (likelihoods.getState env).find? draw then
      throwErrorAt stx "`{draw}` already has a likelihood, `{previous[0]!}`."
    likelihoods.add (draw, weight) kind
    Ch.Registry.Provenance.record `observation decl kind
}

elab "ch_likelihood% " draw:ident : term => do
  let some (.const name _) ← resolveId? draw (withInfo := true)
    | throwErrorAt draw "`observe` expects a named draw."
  match (likelihoods.getState (← getEnv)).getD name #[] with
  | #[weight] => return mkConst weight
  | #[] => throwErrorAt draw "No likelihood is registered for `{draw}`. Use an explicit `score` \
      or register an `IsLikelihood` theorem with `@[observation]`."
  | _ => throwErrorAt draw "Several likelihoods are registered for `{draw}`. \
      Choose one with an explicit `score`."

open Ch.Surface.Expand

macro_rules
  | `(ch_code_notation% observe $value:term ~ $source:term) => do
    let source := Ch.Surface.Core.unparen source
    let (draw, args) := (Ch.Surface.Core.appParts? source).getD (source, #[])
    unless draw.isIdent do Macro.throwErrorAt draw "`observe` expects a named draw."
    let draw : Ident := ⟨draw⟩
    let weight ← `(ch_likelihood% $draw:ident)
    `(score $(applyWithResult draw weight (args.map (⟨·⟩)) value))

end Observation
end RePPL.Inference.Density
