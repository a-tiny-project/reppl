import Lake
open Lake DSL

package probability where
  testDriver := "Probability"
  leanOptions := #[⟨`autoImplicit, false⟩]

require trust from "../trust"

def arguments : Array String := #["--write", "--source", ".", "--library", "Probability"]

/-- Runs Trust's `trust-aggregate`, which writes `M.Aggregated` for each aggregate `M`
from the modules on disk: the library's root `Probability`, and every package audit. -/
target umbrella pkg : Unit := do
  let some generator ← findLeanExe? `«trust-aggregate»
    | error "the trust package's `trust-aggregate` is missing"
  (← generator.exe.fetch).mapM fun file => do
    proc {cmd := file.toString, cwd := pkg.dir, args := arguments}

/-- A library's Lean artifacts, built once its `needs` have run, so its written root is on disk.
Lake keys a library facet by name across the workspace, so its name carries the package. -/
library_facet probabilityAfterNeeds lib : Unit := do
  discard (← lib.extraDep.fetch).await
  lib.leanArts.fetch

@[default_target]
lean_lib Probability where
  needs := #[umbrella]
  defaultFacets := #[LeanLib.facetKind ++ `probabilityAfterNeeds]
