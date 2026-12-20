module
public import RePPL.Api
public import RePPL.Inference.Core.RequestMetadata.State.RequestName

public import RePPL.Ch.Meaning.Safe
import RePPL.Inference.Core.RequestMetadata
meta import RePPL.Inference.Core.RequestMetadata

@[expose] public section

namespace RePPL.Inference.Core

/-- Does `program` have a well-defined meaning at every input? `Interpreted
program` stands for `Safe program Set.univ`. This is a proposition, so an
answer consists of a proof alone.

Many inference rules take this proposition as a premise. `derive` can often
prove it from the program. A partial operation may require a separate proof
that its input lies in its domain. -/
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
