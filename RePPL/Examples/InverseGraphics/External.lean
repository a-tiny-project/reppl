import RePPL.Examples.InverseGraphics
import RePPL.Ag.Reflection.DiscreteCertificate.Weighted
import Trust.Claim

/-! The same graphics ownership subrequest answered by an authentic Pluck
certificate. Construction reads checked diagram counts, without enumerating
the source. Both geometries have the same circuit and different literal weights. -/

set_option autoImplicit false

namespace RePPL.Examples.InverseGraphics.External

open Ch Ch.Semantics Ag Ag.Reflection.Discrete
open Problib.Probability

def fragment (geometry : Bool) : Fragment (ownership geometry) :=
  .bind (.flip (.literal fair))
    (.score (.ite (.var .head) (.literal (scoreWeight geometry true))
      (.literal (scoreWeight geometry false))) (.ret (.var (.tail .head))))

/-- Native `pluck --certify` output for the circuit emitted by `fragment true`. -/
def artifact : String :=
  "{\"schema\":\"reppl.certificate/v2\",\"order\":[0,1,2],\"nodes\":[[0,0,1],[0,1,0],[1,0,1],[1,1,0],[0,5,4],[2,0,1],[2,1,0],[0,7,8],[1,7,0],[1,0,8],[0,10,11],[0,0,11],[0,10,0]],\"roots\":[2,1,1,0,2,3,4,0,1,3,6,7,0,1,2,9,0,12,1,0,12,0,12,0,13,0,1,3,0,14],\"claims\":[[0,1,0,0,0,0,0,0],[1,1,0,1,0,0,0,0],[2,1,0,2,1,0,0,1],[0,0,1,1,0,0,0,0],[1,0,1,0,0,0,0,0],[2,0,1,3,1,0,3,4],[2,0,1,3,1,0,3,4],[4,0,1,5,1,1,3,4],[4,1,0,4,1,1,0,1],[4,2,3,6,1,0,7,8],[3,0,1,2,1,0,4,3],[7,1,0,7,1,2,0,1],[7,0,1,8,1,2,3,4],[7,3,2,9,1,0,11,12],[1,7,0,7,0,0,0,0],[0,7,0,0,0,0,0,0],[5,7,0,10,1,1,14,15],[0,8,0,0,0,0,0,0],[1,8,0,8,0,0,0,0],[4,8,0,11,1,1,17,18],[6,9,0,12,1,0,16,19],[10,1,0,10,1,1,11,0],[8,1,0,8,1,2,1,0],[11,1,0,11,1,1,0,22],[12,1,0,12,1,0,21,23],[1,12,0,12,0,0,0,0],[10,0,0,0,0,0,0,0],[12,2,0,13,1,0,26,23],[2,0,1,3,1,0,3,4],[11,0,0,0,0,0,0,0],[12,3,0,14,1,0,21,29]],\"steps\":[0,0,0,0,2,5,0,0,0,6,9,0,0,0,10,13,0,20,0,0,24,0,25,0,27,0,0,28,0,30]}"

def compilation : Problib.Inference.KnowledgeCompilation.Compilation where
  order := [0, 1, 2]
  diagram.nodes := #[⟨0, 0, 1⟩, ⟨0, 1, 0⟩, ⟨1, 0, 1⟩, ⟨1, 1, 0⟩, ⟨0, 5, 4⟩, ⟨2, 0, 1⟩, ⟨2, 1, 0⟩, ⟨0, 7, 8⟩, ⟨1, 7, 0⟩, ⟨1, 0, 8⟩, ⟨0, 10, 11⟩, ⟨0, 0, 11⟩, ⟨0, 10, 0⟩]
  roots := #[2, 1, 1, 0, 2, 3, 4, 0, 1, 3, 6, 7, 0, 1, 2, 9, 0, 12, 1, 0, 12, 0, 12, 0, 13, 0, 1, 3, 0, 14]
  claims := #[⟨⟨0, 1, 0, 0⟩, .terminal⟩,
    ⟨⟨1, 1, 0, 1⟩, .terminal⟩,
    ⟨⟨2, 1, 0, 2⟩, .split 0 0 1⟩,
    ⟨⟨0, 0, 1, 1⟩, .terminal⟩,
    ⟨⟨1, 0, 1, 0⟩, .terminal⟩,
    ⟨⟨2, 0, 1, 3⟩, .split 0 3 4⟩,
    ⟨⟨2, 0, 1, 3⟩, .split 0 3 4⟩,
    ⟨⟨4, 0, 1, 5⟩, .split 1 3 4⟩,
    ⟨⟨4, 1, 0, 4⟩, .split 1 0 1⟩,
    ⟨⟨4, 2, 3, 6⟩, .split 0 7 8⟩,
    ⟨⟨3, 0, 1, 2⟩, .split 0 4 3⟩,
    ⟨⟨7, 1, 0, 7⟩, .split 2 0 1⟩,
    ⟨⟨7, 0, 1, 8⟩, .split 2 3 4⟩,
    ⟨⟨7, 3, 2, 9⟩, .split 0 11 12⟩,
    ⟨⟨1, 7, 0, 7⟩, .terminal⟩,
    ⟨⟨0, 7, 0, 0⟩, .terminal⟩,
    ⟨⟨5, 7, 0, 10⟩, .split 1 14 15⟩,
    ⟨⟨0, 8, 0, 0⟩, .terminal⟩,
    ⟨⟨1, 8, 0, 8⟩, .terminal⟩,
    ⟨⟨4, 8, 0, 11⟩, .split 1 17 18⟩,
    ⟨⟨6, 9, 0, 12⟩, .split 0 16 19⟩,
    ⟨⟨10, 1, 0, 10⟩, .split 1 11 0⟩,
    ⟨⟨8, 1, 0, 8⟩, .split 2 1 0⟩,
    ⟨⟨11, 1, 0, 11⟩, .split 1 0 22⟩,
    ⟨⟨12, 1, 0, 12⟩, .split 0 21 23⟩,
    ⟨⟨1, 12, 0, 12⟩, .terminal⟩,
    ⟨⟨10, 0, 0, 0⟩, .terminal⟩,
    ⟨⟨12, 2, 0, 13⟩, .split 0 26 23⟩,
    ⟨⟨2, 0, 1, 3⟩, .split 0 3 4⟩,
    ⟨⟨11, 0, 0, 0⟩, .terminal⟩,
    ⟨⟨12, 3, 0, 14⟩, .split 0 21 29⟩]
  steps := #[0, 0, 0, 0, 2, 5, 0, 0, 0, 6, 9, 0, 0, 0, 10, 13, 0, 20, 0, 0, 24, 0, 25, 0, 27, 0, 0, 28, 0, 30]

@[trust_claim] theorem accepted (geometry : Bool) :
    Problib.Inference.KnowledgeCompilation.checkCompilation
      (fragment geometry).compile.circuit compilation = true := by
  cases geometry <;> decide +kernel

def checked (geometry : Bool) : CheckedTable (fragment geometry) :=
  ⟨compilation, accepted geometry⟩

def rows (geometry : Bool) := (checked geometry).rows (fragment geometry).compile.rationalWeights

def sampler (geometry : Bool) : Weighted.RowSampler (ty := .bool) (rows geometry) :=
  ((checked geometry).compile (fragment geometry).compile.rationalWeights).toOption.get
    (by cases geometry <;> decide +kernel)

noncomputable def decoder (geometry : Bool) :
    Interpretation FirstOrderContext.nil .bool (sampler geometry).code := by
  cases geometry <;> exact Interpretation.ofBuildable _ _ _ (by decide +kernel)

/-- An ordinary answer whose source is the original ownership program. -/
def answer (geometry : Bool) :=
  (checked geometry).answer (sampler geometry) ⟨sourceInterpretation geometry⟩ ⟨decoder geometry⟩

noncomputable def innerMeaning (geometry : Bool) :=
  (sampler geometry).interpretation .bool (decoder geometry)

@[trust_claim] theorem inner_properlyWeighted (geometry : Bool) :
    Problib.Inference.ProperlyWeighted ((sourceInterpretation geometry).meaning.kernel ())
      ((innerMeaning geometry).meaning.kernel ()) :=
  (checked geometry).closed_properlyWeighted (sampler geometry) (decoder geometry)
    (sourceInterpretation geometry)

def nextInference : [𝔹] ⊢ Prob ((𝔹 × 𝔹) × ℝ≥0) :=
  Weighted.weightedMap
    (Context.select (answer true).exhibit (answer false).exhibit)
    (Context.retain .bool).value

def inference : ⊢ Prob ((𝔹 × 𝔹) × ℝ≥0) :=
  Weighted.weightedBind priorInference nextInference

noncomputable def selectedMeaning :=
  Context.selectInterpretation (.product .bool .nnreal) (innerMeaning true) (innerMeaning false)

noncomputable def nextMeaning :=
  Weighted.weightedMapInterpretation Context.environment .bool (.product .bool .bool)
    selectedMeaning (Context.retain .bool)

@[trust_claim] theorem next_properlyWeighted (geometry : Bool) :
    Problib.Inference.ProperlyWeighted (continuationInterpretation.meaning.kernel (geometry, ()))
      (nextMeaning.meaning.kernel (geometry, ())) := by
  apply Weighted.weightedMap_properlyWeighted Context.environment .bool (.product .bool .bool)
    selectedSourceInterpretation selectedMeaning (Context.retain .bool)
  simp only [selectedSourceInterpretation, selectedMeaning, Context.select_apply]
  cases geometry <;> exact inner_properlyWeighted _

noncomputable def inferenceMeaning :
    Interpretation FirstOrderContext.nil (.product (.product .bool .bool) .nnreal) inference :=
  Weighted.weightedBindInterpretation FirstOrderContext.nil .bool (.product .bool .bool)
    (priorSampler.interpretation .bool priorDecoder) nextMeaning

@[trust_claim] theorem inference_properlyWeighted :
    Problib.Inference.ProperlyWeighted (modelInterpretation.meaning.kernel ())
      (inferenceMeaning.meaning.kernel ()) :=
  Weighted.weightedBind_properlyWeighted FirstOrderContext.nil .bool (.product .bool .bool)
    priorInterpretation continuationInterpretation
    (priorSampler.interpretation .bool priorDecoder) nextMeaning ()
    (priorSampler.properlyWeighted .bool priorDecoder
      (Finite.sound priorInterpretation priorSampler.out)) next_properlyWeighted

def output : FiniteTable inference := by derive

def posterior : Finite.Term :=
  (Finite.NNTerm.div
    (output.val.integral fun draw => Finite.NNTerm.mul draw.2 (secondGeometry draw.1))
    (output.val.integral Prod.snd)).val

@[trust_claim] theorem posterior_value : posterior = .rat (2 / 3) := by decide +kernel

/-- A delivered sampler's table on the term evaluator, with its weights and
each draw's paired weight read as the rationals they are. -/
def executedRows? (code : ⊢ Prob (𝔹 × ℝ≥0)) : Option (FiniteMeasure (Bool × NNRat)) := do
  let measure ← Finite.rationalTable? code ()
  let rows ← measure.weights.mapM fun (draw, mass) =>
    (Finite.NNTerm.rational? draw.2).map fun weight => ((draw.1, weight), mass)
  pure ⟨rows⟩

def run : IO Unit := do
  for geometry in [false, true] do
    let admitted ← IO.ofExcept (CheckedTable.decode (fragment geometry) artifact)
    let total := (admitted.rows (fragment geometry).compile.rationalWeights).mass
    unless (total : Rat) == (if geometry then 4 else 2) do
      throw (IO.userError "checked graphics count lost its normalizer")
    let delivered ← IO.ofExcept (admitted.compile (fragment geometry).compile.rationalWeights)
    let executed ← match executedRows? delivered.weightedCode with
      | some law => pure law
      | none => throw (IO.userError "decoded graphics sampler failed to execute")
    unless executed.total == 1 && executed.integral Prod.snd == total do
      throw (IO.userError "decoded graphics sampler lost probability or total weight")
    for owner in [false, true] do
      let mass := executed.integral (fun draw => if draw.1 == owner then draw.2 else 0)
      unless mass == potential geometry owner do
        throw (IO.userError "decoded graphics sampler changed an ownership mass")
  unless posterior == .rat (2 / 3) do
    throw (IO.userError "external graphics composition changed the posterior")
  IO.println s!"checked Pluck graphics: Z(0)=2, Z(1)=4; composed posterior={posterior.render}"

end RePPL.Examples.InverseGraphics.External
