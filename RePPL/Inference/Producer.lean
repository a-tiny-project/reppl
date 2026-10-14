import RePPL.Inference.Protocol
import RePPL.Inference.Weight
import Trust.Claim

namespace RePPL.Inference

open Problib.Probability

/-- A request retains its source and one exact parameter for each shared Boolean choice. -/
structure Request where
  source : Circuit
  parameters : Fin source.variables → Ch.IntervalLiteral

/-- Array construction checks the parameter arity before admitting a request. -/
def Request.ofArray (source : Circuit) (parameters : Array Ch.IntervalLiteral) :
    Except String Request :=
  if aligned : parameters.size = source.variables then
    .ok ⟨source, fun index => parameters[index.val]'(by omega)⟩
  else
    .error "the circuit requires one exact parameter per Boolean variable"

/-- Only declared coordinates can be queried by an accepted compilation. -/
def Request.probabilities (request : Request) : Probabilities := fun key =>
  if bound : key < request.source.variables then request.parameters ⟨key, bound⟩
  else ⟨0, by decide⟩

/-- A producer result retains the evidence that authorizes its source-indexed answer. -/
structure Exact (request : Request) where
  checked : Checked request.source

/-- Evaluate the true event in one exact pass over the checked decision diagram. -/
def Exact.probability {request : Request} (result : Exact request) : NNRat :=
  result.checked.compilation.diagram.weight request.probabilities
    (result.checked.compilation.rootAt request.source.root)

/-- The returned rational is exactly the requested source event probability. -/
@[trust_claim] theorem Exact.probability_correct {request : Request} (result : Exact request) :
    result.probability = (request.source.law request.probabilities).mass true :=
  checkCompilation_weight result.checked.accepted request.probabilities

/-- The compressed output law merges equal Boolean results. -/
def Exact.law {request : Request} (result : Exact request) : FiniteMeasure Bool :=
  result.checked.compilation.diagram.law request.probabilities
    (result.checked.compilation.rootAt request.source.root)

/-- Compression preserves every Boolean integral without imposing source row ordering. -/
@[trust_claim] theorem Exact.law_correct {request : Request} (result : Exact request) :
    result.law ≈ₘ request.source.law request.probabilities :=
  checkCompilation_law result.checked.accepted request.probabilities

/-- An untrusted backend response can produce an answer only after source-bound checking. -/
def produce (request : Request) (certificate : String) : Except String (Exact request) := do
  return ⟨← Protocol.decode request.source certificate⟩

end RePPL.Inference
