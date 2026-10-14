import RePPL.Ag.Reflection.DiscreteCertificate.Rational
import RePPL.Ag.Weighted.Finite
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ag.Reflection.Discrete.CheckedTable

open Problib.Measure Problib.Real Problib.Probability
open Problib.Inference.KnowledgeCompilation
open RePPL.Ch RePPL.Ch.Semantics

variable {context : Ctx} {grade : Grade} {source : Code context grade (ty% 𝔹)}
    {fragment : Fragment source}

/-- The ordinary finite row compiler consumes the checked counts directly. -/
def compile (table : CheckedTable fragment) (weights : Weights NNRat) :
    Except String (RePPL.Ag.Weighted.RowSampler (ty := .bool) (table.rows weights)) :=
  RePPL.Ag.Weighted.compileRows .bool (table.rows weights) false

/-- The shared row sampler derives proper weighting from checked counts. Numeric
input representation and the decoder's interpretation are local children. -/
@[trust_claim] theorem properlyWeighted (table : CheckedTable fragment) (weights : Weights NNRat)
    (sampler : RePPL.Ag.Weighted.RowSampler (ty := .bool) (table.rows weights))
    (decoder : Interpretation FirstOrderContext.nil .bool sampler.code)
    (input : Env base context)
    (represents : ∀ key, ((weights key).1.toENNReal, (weights key).2.toENNReal) =
      fragment.compile.weights input key)
    {environment : FirstOrderContext context}
    (interpretation : Interpretation environment FirstOrder.bool source) :
    Problib.Inference.ProperlyWeighted (interpretation.meaning.kernel input)
      ((sampler.interpretation .bool decoder).meaning.kernel ()) :=
  sampler.properlyWeighted .bool decoder (table.rows_law weights input represents interpretation)

/-- Closed supported sources supply all numeric representation evidence. -/
@[trust_claim] theorem closed_properlyWeighted {grade : Grade} {source : Code [] grade (ty% 𝔹)}
    {fragment : Fragment source} (table : CheckedTable fragment)
    (sampler : RePPL.Ag.Weighted.RowSampler (ty := .bool) (table.rows fragment.compile.rationalWeights))
    (decoder : Interpretation FirstOrderContext.nil .bool sampler.code)
    (interpretation : Interpretation FirstOrderContext.nil FirstOrder.bool source) :
    Problib.Inference.ProperlyWeighted (interpretation.meaning.kernel ())
      ((sampler.interpretation .bool decoder).meaning.kernel ()) :=
  table.properlyWeighted fragment.compile.rationalWeights sampler decoder ()
    fragment.compile.rationalWeights_eq interpretation

/-- The external producer preserves the original source in the same Answer
constructor used by ordinary finite rows. Neither source nor decoder meaning
is stored in the executable exhibit. -/
@[trust_claim] def answer {grade : Grade} {source : Code [] grade (ty% 𝔹)}
    {fragment : Fragment source} (table : CheckedTable fragment)
    (sampler : RePPL.Ag.Weighted.RowSampler (ty := .bool) (table.rows fragment.compile.rationalWeights))
    (interpreted : Nonempty (Interpretation FirstOrderContext.nil .bool source))
    (decoded : Nonempty (Interpretation FirstOrderContext.nil .bool sampler.code)) :=
  RePPL.Ag.Weighted.rowsAnswer source .bool (table.rows fragment.compile.rationalWeights)
    sampler (interpreted.elim fun meaning =>
      ⟨meaning, table.rows_law fragment.compile.rationalWeights ()
        fragment.compile.rationalWeights_eq meaning⟩) decoded

end RePPL.Ag.Reflection.Discrete.CheckedTable
