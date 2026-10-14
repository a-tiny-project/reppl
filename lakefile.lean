import Lake
open Lake DSL
package reppl where
  leanOptions := #[⟨`autoImplicit, false⟩]
require problib from "proofs/libraries/problib"
require trust from "proofs/trust"
@[default_target]
lean_lib RePPL where
  roots := #[`RePPL, `RePPL.Examples]
@[default_target]
lean_lib RePPLRun where
