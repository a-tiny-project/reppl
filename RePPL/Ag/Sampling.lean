import RePPL.Ag.Answer
import RePPL.Ag.Producer
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! Normalized Boolean sampling over a parametric semantics.

A certified finite table for a scored Boolean source compiles to one Uniform
threshold, where its threshold is a rational literal. The answer's target is
the source's normalized table, by the `normalization` premise. Its witness is
the Bernoulli table of the threshold, which the `uniformThreshold` premise
evaluates the delivered `flip` to. The request compares the two by their laws,
which the `normalizedLaw` premise makes equal: the normalized table keeps every
row, and the Bernoulli table has two. The exhibit is the table compiler's
output, so it does not depend on any proof.

A threshold that is a real term has no `flip`. The compiler refuses it, and
`deriveSample` samples such a table by cutting one Uniform draw at its running
totals.
-/

set_option autoImplicit false

namespace RePPL.Ag

open RePPL.Ch
open RePPL.Ag

/-- Closed Church code at a given grade denotes the output measures its
evaluation selects. The premise record supplies functionality. -/
def finiteSubject (semantics : Semantics) (math : MathPremises semantics) (grade : Grade)
    (ty : Ty) : Subject (semantics.Measure ty) where
  Source := Ch.Code [] grade ty
  denotes source target := Nonempty (Eval semantics source () target)
  functional := fun ⟨left⟩ ⟨right⟩ => math.functionality [] grade ty _ () _ _ left right

/-- Closed Boolean probability code in the directly runnable fragment. -/
structure RunBool : Type where
  code : ⊢ Prob 𝔹
  runnable : Ch.Runnable code

/-- A Boolean draw is delivered as runnable code that evaluates to the witness. -/
@[implicit_reducible] def draw (semantics : Semantics) : Interface (semantics.Measure (ty% 𝔹)) where
  Exhibit := RunBool
  realizes exhibit witness := Nonempty (Eval semantics exhibit.code () witness)

/-- Request a sampler whose law is the target's. -/
@[implicit_reducible] def sample (semantics : Semantics) : Request (semantics.Measure (ty% 𝔹)) :=
  request (draw semantics) fun target witness =>
    semantics.law (ty% 𝔹) target = semantics.law (ty% 𝔹) witness

/-- Normalize a certified positive-mass Boolean table into one Uniform threshold.
The compiler must deliver the code, which it does where the threshold is a
rational literal; `decide +kernel` shows it at a concrete table, and a refusal
names `deriveSample`. -/
@[trust_claim] def sampleNormalizedTable (semantics : Semantics) (math : MathPremises semantics)
    (source : ⊢ Measure 𝔹) (representation : TableRep semantics source)
    (positive : PositiveMass (representation.table ()))
    (compiled : (finiteCompile (representation.table ())).toOption.isSome = true := by
      decide +kernel) :
    Answer (finiteSubject semantics math .prob (ty% 𝔹)) (sample semantics)
      (Ch.Code.normalize source) where
  exhibit := ⟨compiledCode compiled, finiteCompile_runnable (finiteCompile_compiledCode compiled)⟩
  ledger := MathPremises.ledger
  holds := by
    obtain ⟨threshold, literal, delivered⟩ := finiteCompile_flip (finiteCompile_compiledCode compiled)
    refine ⟨semantics.table .bool (normalized (representation.table ())),
      semantics.table .bool (bernoulli (Finite.base.intervalLiteral threshold)),
      ⟨math.normalization source representation positive⟩, ?_, ?_⟩
    · show semantics.law _ _ = semantics.law _ _
      rw [← unitLiteral?_spec literal]
      exact math.normalizedLaw _ positive
    · show Nonempty (Eval semantics (compiledCode compiled) () _)
      rw [delivered]
      exact ⟨math.uniformThreshold [] threshold ()⟩

/-- The generated code is exactly the proof-independent table compiler's output. -/
@[trust_claim] theorem sampleNormalizedTable.code (semantics : Semantics) (math : MathPremises semantics)
    (source : ⊢ Measure 𝔹) (representation : TableRep semantics source)
    (positive : PositiveMass (representation.table ()))
    (compiled : (finiteCompile (representation.table ())).toOption.isSome = true) :
    finiteCompile (representation.table ()) =
      .ok (sampleNormalizedTable semantics math source representation positive compiled).exhibit.code :=
  finiteCompile_compiledCode compiled

/-- The delivered code is the code the table compiles to. -/
@[trust_claim] theorem sampleNormalizedTable.code_eq (semantics : Semantics)
    (math : MathPremises semantics) (source : ⊢ Measure 𝔹)
    (representation : TableRep semantics source)
    (positive : PositiveMass (representation.table ()))
    (compiled : (finiteCompile (representation.table ())).toOption.isSome = true)
    {code : ⊢ Prob 𝔹} (compiles : finiteCompile (representation.table ()) = .ok code) :
    (sampleNormalizedTable semantics math source representation positive compiled).exhibit.code =
      code :=
  Except.ok.inj ((finiteCompile_compiledCode compiled).symm.trans compiles)

/-- The answer records every premise of the record it consumed. -/
@[trust_claim] theorem sampleNormalizedTable.ledger (semantics : Semantics) (math : MathPremises semantics)
    (source : ⊢ Measure 𝔹) (representation : TableRep semantics source)
    (positive : PositiveMass (representation.table ()))
    (compiled : (finiteCompile (representation.table ())).toOption.isSome = true) :
    (sampleNormalizedTable semantics math source representation positive compiled).ledger =
      MathPremises.ledger :=
  rfl

/-- Any presentation of the certified rows compiles to the delivered code. -/
@[trust_claim] theorem sampleNormalizedTable.presented_code (semantics : Semantics)
    (math : MathPremises semantics) (source : ⊢ Measure 𝔹)
    (representation : TableRep semantics source)
    (positive : PositiveMass (representation.table ()))
    (compiled : (finiteCompile (representation.table ())).toOption.isSome = true)
    (rows : Finite.Table Bool) (equal : representation.table () = rows) :
    finiteCompile rows =
      .ok (sampleNormalizedTable semantics math source representation positive compiled).exhibit.code :=
  equal ▸ finiteCompile_compiledCode compiled

end RePPL.Ag
