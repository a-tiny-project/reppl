module
public import RePPL.Api
public import RePPL.Inference.Core.RequestMetadata.State.RequestName

public import RePPL.Ch.Meaning.Safe
import RePPL.Inference.Core.RequestMetadata
meta import RePPL.Inference.Core.RequestMetadata

@[expose] public section

namespace RePPL.Inference.Core

/-- Surface request name for global semantic well-definedness of a λCh program:
`Interpreted program` elaborates to `Safe program Set.univ`, asserting that
`program` denotes a well-defined law at every environment. Unlike sampler or
mass requests, it is a pure semantic proposition and delivers no executable
exhibit.

Discharged automatically by `derive` for standard programs or proved as a
subgoal when partial operations or domain guards require explicit safety
evidence, and many inference rules and `law` references take it as a premise.

Written as `Interpreted myProgram` in premise positions or custom rule
signatures, and rarely declared as a top-level `request`. -/
@[api extending]
def Interpreted : Core.RequestMetadata.State.Algorithms.Command.RequestName := {}

request_metadata {
  key := ``Ch.Meaning.Safe
  constant := ``Interpreted
  form := { answer := ``Ch.Meaning.Safe, programs := #[`phrase], everywhere? := `region }
  construction := .interpreted
  printHeads := #[``Ch.Meaning.Safe]
  explanation := "Safe everywhere: the Church computation has a law at every environment. This safety proposition supplies an Interpreted premise for law references; it does not ask for a semantic answer, category, decomposition schema or plan." }

end RePPL.Inference.Core
