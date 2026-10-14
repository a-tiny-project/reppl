import RePPL.Ag.Memo.Adaptive
import RePPL.Ag.Continuous.Plan
import Trust.Claim

set_option autoImplicit false

/-! # Deliveries of memo programs

A program that allocates a memo table runs no sampler Choir can lower, so it is
delivered through one of its rewrites. `Deliverable.ofMemReadsInterpreted` delivers a
program that reads its table only at keys it holds as `memReads?` rewrites it,
and `Deliverable.ofMemAdaptive` one that reads it in a chain of let-bound reads
as `memAdaptive` rewrites it. Each delivered program is the rewrite, which
allocates no table, and its law is the source's by `memReads_sound` or
`memAdaptive_sound`. On a closed program the rewrite premise closes by `rfl` and
the buildable premises by `decide`. Held-key delivery reuses the source body
interpretation, including a loop, and builds only the abstracted continuation.
`Deliverable.ofMemReads` retains the loop-free builder as a compatible rule.
-/

namespace RePPL.Ag.Continuous
open RePPL.Ch RePPL.Ch.Semantics RePPL.Ag.Memo

variable {outer : Ctx} {key result : Ty} {grade : Grade} {ty : Ty}

/-- Deliver a rewrite using the source body interpretation, even when that
body contains loops and cannot be reconstructed by the loop-free builder. -/
@[trust_claim] noncomputable def Deliverable.ofMemReadsInterpreted {environment : FirstOrderContext outer}
    {resultType : FirstOrder ty} {keyType : Key key} {body : Code (key :: outer) .prob result}
    {continuation : Code (Ty.arrow key result :: outer) grade ty}
    {rewritten : Code outer (Grade.join .prob grade) ty}
    (rewrote : memReads? (.bind (.mem keyType body) continuation) = some rewritten)
    (built : (readPlan? continuation).all (fun plan => buildable plan.abstracted) = true)
    (source : Interpretation environment resultType (.bind (.mem keyType body) continuation)) :
    Deliverable environment resultType (Grade.join .prob grade) ⟦source⟧ :=
  ⟨rewritten, by
    obtain ⟨tableType, _, _, _, _, _⟩ := source.derivation
    obtain ⟨target⟩ := memReads_interpret rewrote built tableType.memo_result source
    exact ⟨target, memReads_sound rewrote built tableType.memo_result source target⟩⟩

/-- A program that reads its table only at keys it holds is delivered as
`memReads?` rewrites it. -/
@[trust_claim] noncomputable def Deliverable.ofMemReads {environment : FirstOrderContext outer}
    {resultType : FirstOrder ty} {keyType : Key key} {body : Code (key :: outer) .prob result}
    {continuation : Code (Ty.arrow key result :: outer) grade ty}
    {rewritten : Code outer (Grade.join .prob grade) ty}
    (rewrote : memReads? (.bind (.mem keyType body) continuation) = some rewritten)
    (built : (readPlan? continuation).all (fun plan => buildable plan.abstracted) = true)
    (rewrittenBuilt : Buildable rewritten)
    (source : Interpretation environment resultType (.bind (.mem keyType body) continuation)) :
    Deliverable environment resultType (Grade.join .prob grade) ⟦source⟧ :=
  ⟨rewritten, Interpretation.ofBuildable environment resultType rewritten rewrittenBuilt, by
    obtain ⟨tableType, _, _, _, _, _⟩ := source.derivation
    exact memReads_sound rewrote built tableType.memo_result source _⟩

/-- A program that reads its table in a chain of let-bound reads is delivered
as `memAdaptive` rewrites it. -/
@[trust_claim] noncomputable def Deliverable.ofMemAdaptive {environment : FirstOrderContext outer}
    {resultType : FirstOrder ty} {keyType : Key key} {body : Code (key :: outer) .prob result}
    {continuation : Code (Ty.arrow key result :: outer) grade ty}
    {rewritten : Code outer (Grade.join .prob grade) ty}
    (rewrote : memAdaptive (.bind (.mem keyType body) continuation) = .ok rewritten)
    (built : ((chain? adaptiveLimit (depth := 0) continuation).toOption.map
      fun found => found.1.buildable) = some true)
    (rewrittenBuilt : Buildable rewritten)
    (source : Interpretation environment resultType (.bind (.mem keyType body) continuation)) :
    Deliverable environment resultType (Grade.join .prob grade) ⟦source⟧ :=
  ⟨rewritten, Interpretation.ofBuildable environment resultType rewritten rewrittenBuilt, by
    obtain ⟨tableType, _, _, _, _, _⟩ := source.derivation
    exact memAdaptive_sound rewrote built tableType.memo_result source _⟩

end RePPL.Ag.Continuous
