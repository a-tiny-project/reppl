module

public import RePPL.Inference.Circuits.Protocol
public import RePPL.Inference.Circuits.Weight
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

namespace RePPL.Inference.Circuits.Producer

open Probability.Inference.KnowledgeCompilation
open Probability.Discrete

/-- A request retains its source and one exact parameter for each shared Boolean choice. -/
structure Request where
  source : Circuit
  parameters : Fin source.variables → Ch.Syntax.Type.Domain.RatIn .unitInterval

/-- Array construction checks the parameter arity before admitting a request. -/
def Request.ofArray (source : Circuit)
    (parameters : Array (Ch.Syntax.Type.Domain.RatIn .unitInterval)) : Except String Request :=
  if aligned : parameters.size = source.variables then
    .ok ⟨source, fun index => parameters[index.val]'(by omega)⟩
  else .error "the circuit requires one exact parameter per Boolean variable"

/-- Only declared coordinates can be queried by an accepted compilation. -/
def Request.probabilities (request : Request) : Weight.Probabilities :=
  fun key =>
    if bound : key < request.source.variables then request.parameters ⟨key, bound⟩
    else ⟨0, by decide⟩

/-- A producer result retains the evidence that authorizes its source-indexed answer. -/
structure Exact (request : Request) where
  checked : Protocol.Checked request.source

/-- Evaluate the true event in one exact pass over the checked decision diagram. -/
def Exact.probability {request : Request} (result : Exact request) : NNRat :=
  result.checked.compilation.diagram.weight request.probabilities.weights
    (result.checked.compilation.rootAt request.source.root)

/-- The returned rational is exactly the requested source event probability. -/
@[trust_claim] theorem Exact.probability_correct {request : Request} (result : Exact request) :
    result.probability = (request.source.law request.probabilities.weights).mass true :=
  checkCompilation_weight result.checked.accepted request.probabilities.normalized

/-- The compressed output law merges equal Boolean results. -/
def Exact.law {request : Request} (result : Exact request) : FiniteMeasure Bool :=
  result.checked.compilation.diagram.law request.probabilities.weights
    (result.checked.compilation.rootAt request.source.root)

/-- Compression preserves every Boolean integral without imposing source row ordering. -/
@[trust_claim] theorem Exact.law_correct {request : Request} (result : Exact request) :
    result.law ≈ₘ request.source.law request.probabilities.weights :=
  checkCompilation_law result.checked.accepted request.probabilities.normalized

/-- An untrusted backend response can produce an answer only after source-bound checking. -/
def produce (request : Request) (certificate : String) : Except String (Exact request) := do
  let echoed ← Protocol.circuit (← Lean.Json.parse certificate)
  if echoed.variables != request.source.variables ||
      echoed.operations != request.source.operations ||
      echoed.root != request.source.root then
    throw "certificate belongs to a different circuit"
  return ⟨← Protocol.decode request.source certificate⟩

end RePPL.Inference.Circuits.Producer

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
