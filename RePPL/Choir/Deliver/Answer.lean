module

public import RePPL.Inference.Core.Answer
public import RePPL.Choir.Deliver
public meta import RePPL.Choir.Deliver
public meta import RePPL.Meta.Kernel.Result
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Meta.Instances
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Instances
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Deliver

open Lean Elab Tactic Meta

meta def executableExhibit : TacticM Unit :=
  RePPL.Meta.Kernel.fillEquation fun exhibit _ => do
    let exposed ← expose exhibit
    let (ready, proof) ← realizeCode exposed
    let same ← match proof with
      | some proof => pure proof
      | none => mkEqRefl exposed
    return (ready, same)

end RePPL.Choir.Deliver

namespace RePPL.Inference.Core.Answer

universe u

/-- Keep the inference request and its guarantee when compiling an answer.
`answer.executable` brings the answer's exhibit into an ordinary definition
using the same exposure and realization as `#deliver`. Its type is the
original answer type, so callers can collect alternatives, run their
exhibits and return a selected answer with its proof. -/
@[api answers, macro_inline] def _root_.RePPL.Inference.Core.Answer.executable
    {X : Type u} {S : Subject X} {r : Request X} {source : Src S}
    (answer : Answer S r source)
    (ready : {exhibit // answer.exhibit = exhibit} := by
      run_tac RePPL.Choir.Deliver.executableExhibit) :
    Answer S r source :=
  answer.reexhibit ready.val ready.property

@[simp, trust_claim] theorem _root_.RePPL.Inference.Core.Answer.executable_eq
    {X : Type u} {S : Subject X} {r : Request X} {source : Src S}
    (answer : Answer S r source)
    (ready : {exhibit // answer.exhibit = exhibit}) :
    answer.executable ready = answer := by
  obtain ⟨exhibit, eq⟩ := ready
  subst exhibit
  rfl

end RePPL.Inference.Core.Answer

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
