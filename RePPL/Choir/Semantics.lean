module

public import RePPL.Choir.Semantics.Symbolic.Run

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Semantics

open RePPL.Ch RePPL.Ch.Syntax.Type

def integrateAtReturn {α : Type} (run : Control.UniformCut → Option α) : Option α :=
  run .first <|> run .throughValues

theorem integrateAtReturn_some {α : Type} {run : Control.UniformCut → Option α} {value : α}
    (found : integrateAtReturn run = some value) :
    ∃ cut, run cut = some value := by
  cases first : run .first with
  | some result =>
      simp only [integrateAtReturn, first] at found
      exact ⟨.first, first.trans found⟩
  | none =>
      exact ⟨.throughValues, by simpa [integrateAtReturn, first] using found⟩

@[runtime_only] def runModule (result : Ty) (module : Dialect.Module) :
    Option (Exact.Table (Dialect.Value result)) :=
  integrateAtReturn fun cut => Symbolic.Run.runModule result module cut

@[runtime_only] def runModuleAt (result : Ty) (module : Dialect.Module)
    (argument : Dialect.Value.Entry) : Option (Exact.Table (Dialect.Value result)) :=
  integrateAtReturn fun cut => Symbolic.Run.runModuleAt result module argument cut

end RePPL.Choir.Semantics
