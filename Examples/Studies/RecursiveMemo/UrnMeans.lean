module

public import Examples.Studies.RecursiveMemo.Collapse
public import RePPL.Ch.Meaning.Memo.Read
import RePPL.Ch.Syntax.EvalSimp

@[expose] public noncomputable section

set_option autoImplicit false

namespace Examples.Studies.RecursiveMemo.UrnMeans

open RePPL Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Safe.FirstOrder Ch.Carrier.Space Ch.Carrier.Base
open Probability
open RePPL.Distributions.Normal.Polar.Family.Kernel (gaussian)

abbrev RealTy : Ty := .real .all
abbrev TableTy : Ty := .arrow .nat RealTy

abbrev argument {context : Ctx} : Val (.nat :: context) Distributions.Normal.Polar.Proposal.parameterType :=
  ch% (0, 1)

def body {context : Ctx} : Code (.nat :: context) .prob RealTy := ch% gaussian argument

def program {context : Ctx} : Code context .prob TableTy := ch% mem (label : ℕ) ↦ body

theorem bodyMeaning {context : Ctx} (e : FirstOrderContext context) :
    FirstOrderInterpretation (.cons .nat e) (.real .all) body :=
  ⟨Paper.Collapse.gaussianCall_safe argument rfl⟩

theorem programMeaning {context : Ctx} (e : FirstOrderContext context) :
    FirstOrderInterpretation e (.memo .nat (.real .all)) program :=
  ⟨Safe.mem_firstOrder .nat (bodyMeaning e).safe (.real .all)⟩

theorem body_kernel {context : Ctx} (e : FirstOrderContext context)
    (input : Env base (.nat :: context)) :
    (bodyMeaning e).kernel input = Paper.Collapse.baseMeaning.kernel () := by
  let current : FirstOrderInterpretation (.cons .nat e) (.real .all)
      (gaussian.subst (Assignment.cons (argument (context := context)) Assignment.nil).substitution) :=
    ⟨(bodyMeaning e).safe⟩
  have closed : FirstOrderInterpretation FirstOrderContext.nil (.real .all)
      (gaussian.subst (Assignment.cons Paper.Collapse.baseArgument Assignment.nil).substitution) :=
    ⟨Paper.Collapse.baseMeaning.safe⟩
  rw [FirstOrderInterpretation.kernel_congr (bodyMeaning e) current rfl,
    FirstOrderInterpretation.kernel_congr Paper.Collapse.baseMeaning closed Paper.Collapse.base_call,
    RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian_call_kernel rfl
      (Safe.of_pure rfl _) current input,
    RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian_call_kernel rfl
      (Safe.of_pure rfl _) closed ()]
  simp only [argument, Paper.Collapse.baseArgument, phrase_eval]

theorem program_product {context : Ctx} (e : FirstOrderContext context) (input : Env base context) :
    Measure.Pi.IsProduct ((programMeaning e).kernel input)
      (fun _ => Paper.Collapse.baseMeaning.kernel ()) :=
  (FirstOrderInterpretation.kernel_mem_isProduct .nat (programMeaning e) (bodyMeaning e) input).congr_laws
    (fun label => body_kernel e (label, input))

end Examples.Studies.RecursiveMemo.UrnMeans
