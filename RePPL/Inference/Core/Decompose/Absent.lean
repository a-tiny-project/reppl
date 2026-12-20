module

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Inference.Core.Law

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Core.Decompose.Absent

/-- A construct applied to its actual source parts. Frames are added only
when a counterexample needs them; at present the registration control uses lift. -/
inductive Frame : Ch.Syntax.Core.Ctx → Ch.Syntax.Type.Grade → Ch.Syntax.Type.Ty → Type where
  | lift {context : Ch.Syntax.Core.Ctx} {result : Ch.Syntax.Type.Ty} (part : Ch.Syntax.Core.Code context .prob result) :
      Frame context .sfin result

/-- The source is reconstructed from the frame, never supplied separately. -/
abbrev Frame.source {context : Ch.Syntax.Core.Ctx} {grade : Ch.Syntax.Type.Grade}
    {result : Ch.Syntax.Type.Ty} :
    Frame context grade result → Ch.Syntax.Core.Code context grade result
  | .lift part => ch% lift part

/-- Actual answers to a frame's parts, at the specified part request. Lift
has one part in the same context, at the probability grade. -/
def Frame.Answers {context : Ch.Syntax.Core.Ctx} {grade : Ch.Syntax.Type.Grade}
    {result : Ch.Syntax.Type.Ty} (frame : Frame context grade result)
    (partRequest : Request (Law.LawFamily (Ch.Meaning.Space.Types.environment context)
      (Ch.Meaning.Space.Types.space result))) : Type :=
  match frame with
  | .lift part => Answer (Law.churchLawSubject context .prob result) partRequest part

/-- Only the exhibits delivered by the part answers reach the builder. The
nominal request index distinguishes requests with the same exhibit carrier. -/
structure Frame.Inputs {context : Ch.Syntax.Core.Ctx} {grade : Ch.Syntax.Type.Grade} {result : Ch.Syntax.Type.Ty}
    (frame : Frame context grade result)
    (partRequest : Request (Law.LawFamily (Ch.Meaning.Space.Types.environment context)
      (Ch.Meaning.Space.Types.space result))) where
  exhibit : Request.RequestExh partRequest

/-- Extract the exhibits of the actual part answers. No independent supplied
input exists: the requests used here supply none. -/
def Frame.inputs {context : Ch.Syntax.Core.Ctx} {grade : Ch.Syntax.Type.Grade}
    {result : Ch.Syntax.Type.Ty} {frame : Frame context grade result}
    {partRequest : Request (Law.LawFamily (Ch.Meaning.Space.Types.environment context)
      (Ch.Meaning.Space.Types.space result))}
    (answers : frame.Answers partRequest) : frame.Inputs partRequest :=
  match frame, answers with
  | .lift _, answer => ⟨answer.exhibit⟩

/-- A concrete failure of the named builder on genuine answers to the actual
parts. The source has its Church denotation, but the built exhibit realizes no
witness satisfying the output request there. This refutes this builder, not
all possible builders for the cell. -/
structure _root_.RePPL.Inference.Core.Decompose.Absent {context : Ch.Syntax.Core.Ctx} {grade : Ch.Syntax.Type.Grade} {result : Ch.Syntax.Type.Ty}
    (frame : Frame context grade result)
    (partRequest outputRequest : Request (Law.LawFamily (Ch.Meaning.Space.Types.environment context)
      (Ch.Meaning.Space.Types.space result)))
    (builder : frame.Inputs partRequest → Request.RequestExh outputRequest)
    (answers : frame.Answers partRequest) : Prop where
  failure : ∃ target, Answer.Sem (Law.churchLawSubject context grade result) frame.source target ∧
    ¬ ∃ witness, Request.Sat outputRequest target witness ∧
      Request.Realizes (Request.Iface outputRequest) (builder (Frame.inputs answers)) witness

end RePPL.Inference.Core.Decompose.Absent
