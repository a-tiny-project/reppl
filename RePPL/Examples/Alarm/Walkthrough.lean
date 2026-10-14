import RePPL.Ag.Derive
import RePPL.Ag.Finite.Premises
import RePPL.Ag.Sampling
import RePPL.Choir.Lower
import RePPL.Ch.Surface.Print

/-! The Alarm, from model to native code, as the paper's first figure shows it.

The model draws a rare fault, scores an alarm that is likely under a fault and
unlikely without one, and returns the fault. The request asks for a sampler of
its posterior, and the request is the compiler program's type. The compiler
program builds the model's exact table with `derive` and emits a
one-threshold sampler from it. `unfolded` is the term
`derive` builds: one rule per construct of the model, and a cut at the prior,
whose isolated Uniform draw has no finite table. The figure prints these
listings without the semantics and premise arguments every call shares, the
programs Lean infers, and the purity proofs `rfl` closes.

The delivered program is `flip posterior`, with `posterior = 19/118`. It lowers
to four Choir operations, which `Tests/Choir.lean` pins byte for byte for the
fixture's equal table.
-/

set_option autoImplicit false

namespace RePPL.Examples.Alarm.Walkthrough

open RePPL.Ch RePPL.Ch.Code RePPL.Ag RePPL.Choir Problib.Probability
open scoped Rat

def prior : IntervalLiteral := ⟨⟨1 /. 100, by decide +kernel⟩, by decide +kernel⟩
def hit : NNRat := ⟨19 /. 20, by decide +kernel⟩
def miss : NNRat := ⟨1 /. 20, by decide +kernel⟩

ch def flip (p : 𝕀) ⊢ Prob 𝔹 := do
  let u ← uniform
  return u < p

ch def alarm :
    Measure 𝔹 := do
  let fault ← flip prior
  score (if fault then hit
         else miss)
  return fault

/-- A sampler for a Boolean probability program: runnable code whose law is
the program's. -/
abbrev Sampler (source : ⊢ Prob 𝔹) :=
  Answer (finiteSubject finiteSemantics finiteMathPremises .prob (ty% 𝔹))
    (sample finiteSemantics) source

/-- The term `derive` builds for the model's table. -/
def unfolded : Need finiteSemantics finiteMathPremises alarm :=
  Need.bind finiteSemantics finiteMathPremises _ _
    -- cut: the prior's table
    (Need.uniformThreshold finiteSemantics finiteMathPremises prior)
    (Need.bind finiteSemantics finiteMathPremises _ _
      (Need.score finiteSemantics finiteMathPremises _
        (Need.ite finiteSemantics finiteMathPremises _ _ _
          (Need.var finiteSemantics finiteMathPremises _)
          (Need.nnrat finiteSemantics finiteMathPremises _ hit)
          (Need.nnrat finiteSemantics finiteMathPremises _ miss)) rfl)
      (Need.ret finiteSemantics finiteMathPremises _
        (Need.var finiteSemantics finiteMathPremises _) rfl))

theorem derive_unfolds : (by derive : Need finiteSemantics finiteMathPremises alarm) = unfolded :=
  rfl

def table : TableRep finiteSemantics alarm :=
  finiteTable finiteSemantics finiteMathPremises alarm (by derive)

theorem table_rows : (table.table ()).rational?.map FiniteMeasure.weights =
    some [(false, ⟨99 /. 2000, by decide +kernel⟩), (true, ⟨19 /. 2000, by decide +kernel⟩)] := by
  decide +kernel

/-- The table's mass, which normalizing divides by. -/
theorem mass : (table.table ()).total.val = .rat (59 /. 1000) := by
  decide +kernel

/-- The compiler program. The first `derive` writes the table's construction,
`unfolded`. The second proves the table's mass positive. -/
def compiler :
    Sampler (normalize alarm) :=
  sampleNormalizedTable finiteSemantics finiteMathPremises alarm
    (finiteTable finiteSemantics finiteMathPremises alarm (by derive))
    (by derive)  -- mass 59/1000 > 0

def posterior : IntervalLiteral := ⟨⟨19 /. 118, by decide +kernel⟩, by decide +kernel⟩

/-- The threshold's term folds to the posterior literal. -/
theorem threshold : (tableThreshold (table.table ())).val = .rat posterior.value.val := by
  decide +kernel

/-- The delivered program. -/
theorem program : compiler.exhibit.code = ch% flip posterior := by
  have delivered : compiler.exhibit.code = Code.flip posterior :=
    sampleNormalizedTable.code_eq _ _ _ _ _ _ (finiteCompile_literal threshold)
  exact delivered

/-- The module the program lowers to, or an empty one that no pin matches. -/
def module : Module :=
  (lowerModule compiler.exhibit.code).getD { entry := .mk none [] 0, result := .unit }

theorem lowers : (lowerModule compiler.exhibit.code).isSome = true :=
  lowerModule_lowered _ (Code.flip_lowered [] _)

theorem operations :
    module.entry.body.map Op.mnemonic = [.uniform, .interval, .intervalLt, .ret] := by
  decide +kernel

theorem attributes :
    module.entry.body.map Op.attributes =
      [[], [("num", .int 19), ("den", .int 118)], [], []] := by
  decide +kernel

end RePPL.Examples.Alarm.Walkthrough
