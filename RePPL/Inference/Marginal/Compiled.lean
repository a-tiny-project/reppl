module

public import RePPL.Inference.Marginal.Collapsed
public import RePPL.Inference.Core.Law

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Compiled

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type
open Ch.Meaning Ch.Meaning.Space.Types Ch.Meaning.Rewrite
open RePPL.Inference.Marginal.Frame
open Probability Probability.QuasiBorel

variable {Γ : Ctx} {g h : Grade} {A : Ty}

def CompiledCollapse (source output : Code Γ g A) : Prop :=
  ∃ collapsed : Collapsed source, ∃ outputSafe : Safe output Measure.Set.univ,
    ∀ input, RePPL.Inference.Marginal.law collapsed.program collapsed.programSafe input =
      RePPL.Inference.Marginal.law output outputSafe input

theorem CompiledCollapse.lawRefines {source output : Code Γ g A}
    (compiled : CompiledCollapse source output) : LawRefines source output := by
  obtain ⟨collapsed, outputSafe, same⟩ := compiled
  exact Collapsed.refines collapsed outputSafe same

theorem CompiledCollapse.sourceSafe {source output : Code Γ g A}
    (compiled : CompiledCollapse source output) : Safe source Measure.Set.univ := by
  obtain ⟨collapsed, _, _⟩ := compiled
  exact collapsed.sourceSafe

theorem transport {p : Code Γ h A} {q : Code Γ g A} (graded : h = g) (same : HEq p q)
    (pSafe : Safe p Measure.Set.univ) :
    ∃ qSafe : Safe q Measure.Set.univ, ∀ input, RePPL.Inference.Marginal.law p pSafe input = RePPL.Inference.Marginal.law q qSafe input := by
  subst graded
  cases same
  exact ⟨pSafe, fun _ => rfl⟩

theorem CompiledCollapse.of {source : Code Γ g A} (collapsed : Collapsed source) {output : Code Γ g A}
    (graded : collapsed.grade.join .prob = g) (same : HEq collapsed.program output) :
    CompiledCollapse source output := by
  obtain ⟨outputSafe, same⟩ := transport graded same collapsed.programSafe
  exact ⟨collapsed, outputSafe, same⟩

theorem CompiledCollapse.ofParts {source : Code Γ g A}
    (grade : Grade) (result : Ty) (residual : Code Γ grade result)
    (after : Frame (result :: Γ) (A :: Γ)) (readback : Code (result :: Γ) .prob A)
    {rawResult : Ty} {raw : Code Γ grade rawResult} {rawAfter : Frame (rawResult :: Γ) (A :: Γ)}
    (derivation : J .refl .refl (Frame.same Γ) source raw rawAfter)
    (plain : Plain (Collapse.mk grade rawResult raw rawAfter rawAfter.readback)
      (Collapse.mk grade result residual after readback))
    {output : Code Γ g A}
    (graded : grade.join .prob = g) (same : HEq (Code.bind residual readback) output) :
    CompiledCollapse source output :=
  CompiledCollapse.of (Collapsed.mk grade result residual after readback derivation plain)
    graded same

theorem CompiledCollapse.ofSameParts {source : Code Γ g A}
    (grade : Grade) (result : Ty) (residual : Code Γ grade result)
    (after : Frame (result :: Γ) (A :: Γ)) (readback : Code (result :: Γ) .prob A)
    (derivation : J .refl .refl (Frame.same Γ) source residual after)
    (plain : Plain (Collapse.mk grade result residual after after.readback)
      (Collapse.mk grade result residual after readback))
    {output : Code Γ g A}
    (graded : grade.join .prob = g) (same : HEq (Code.bind residual readback) output) :
    CompiledCollapse source output :=
  CompiledCollapse.of (Collapsed.mk grade result residual after readback derivation plain)
    graded same

theorem CompiledCollapse.ofRefines {source : Code Γ g A} (collapsed : Collapsed source)
    {intermediate output : Code Γ g A}
    (graded : collapsed.grade.join .prob = g) (same : HEq collapsed.program intermediate)
    (refines : LawRefines intermediate output) :
    CompiledCollapse source output := by
  obtain ⟨intermediateSafe, eq⟩ := transport graded same collapsed.programSafe
  obtain ⟨outputSafe, outEq⟩ := refines.meaning intermediateSafe
  refine ⟨collapsed, outputSafe, fun input => (eq input).trans ?_⟩
  exact congrArg (fun law => (Space.Monad.Laws.embed g (space A)).apply (law.apply input))
    outEq.symm

theorem CompiledCollapse.ofRefinesParts {source : Code Γ g A}
    (grade : Grade) (result : Ty) (residual : Code Γ grade result)
    (after : Frame (result :: Γ) (A :: Γ)) (readback : Code (result :: Γ) .prob A)
    {rawResult : Ty} {raw : Code Γ grade rawResult} {rawAfter : Frame (rawResult :: Γ) (A :: Γ)}
    (derivation : J .refl .refl (Frame.same Γ) source raw rawAfter)
    (plain : Plain (Collapse.mk grade rawResult raw rawAfter rawAfter.readback)
      (Collapse.mk grade result residual after readback))
    {intermediate output : Code Γ g A}
    (graded : grade.join .prob = g) (same : HEq (Code.bind residual readback) intermediate)
    (refines : LawRefines intermediate output) :
    CompiledCollapse source output :=
  CompiledCollapse.ofRefines (Collapsed.mk grade result residual after readback derivation plain)
    graded same refines

theorem CompiledCollapse.ofSameRefinesParts {source : Code Γ g A}
    (grade : Grade) (result : Ty) (residual : Code Γ grade result)
    (after : Frame (result :: Γ) (A :: Γ)) (readback : Code (result :: Γ) .prob A)
    (derivation : J .refl .refl (Frame.same Γ) source residual after)
    (plain : Plain (Collapse.mk grade result residual after after.readback)
      (Collapse.mk grade result residual after readback))
    {intermediate output : Code Γ g A}
    (graded : grade.join .prob = g) (same : HEq (Code.bind residual readback) intermediate)
    (refines : LawRefines intermediate output) :
    CompiledCollapse source output :=
  CompiledCollapse.ofRefines (Collapsed.mk grade result residual after readback derivation plain)
    graded same refines

@[macro_inline] def answerOfCompiled
    {request : Inference.Core.Request (Inference.Core.Law.LawFamily (environment Γ) (space A))}
    {source output : Code Γ g A} (compiled : CompiledCollapse source output)
    (answer : Inference.Core.Answer (Inference.Core.Law.churchLawSubject Γ g A) request output) :
    Inference.Core.Answer (Inference.Core.Law.churchLawSubject Γ g A) request source :=
  Inference.Core.Answer.ofLawRefines compiled.lawRefines compiled.sourceSafe answer

@[macro_inline] def answerOfPrepared
    {request : Inference.Core.Request (Inference.Core.Law.LawFamily (environment Γ) (space A))}
    {source output prepared : Code Γ g A} (compiled : CompiledCollapse source output)
    (refines : LawRefines output prepared)
    (answer : Inference.Core.Answer (Inference.Core.Law.churchLawSubject Γ g A) request prepared) :
    Inference.Core.Answer (Inference.Core.Law.churchLawSubject Γ g A) request source :=
  Inference.Core.Answer.ofLawRefines (compiled.lawRefines.trans refines) compiled.sourceSafe answer

end RePPL.Inference.Marginal.Compiled
