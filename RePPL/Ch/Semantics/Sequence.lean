import Problib.Measure.StandardBorel.Pi
import RePPL.Ch.Semantics.Giry
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.Semantics

open Problib.QuasiBorel
open Problib.Measure hiding Space
open Problib.Measure.Real (borel unitBorel uniform01)

universe u

/-- Curried quasi-Borel Uniform decoder for countable sequences of real
random variables parameterized by a Giry probability law on Nat -> Real. -/
@[trust_claim] noncomputable def giryRealSequenceUniformDecoder :
    Hom (Space.ofMeasurable borel (Giry.space (Problib.Measure.Space.pi (fun _ : Nat => borel))))
      (Space.exponential (Space.ofMeasurable borel unitBorel)
        (Space.ofMeasurable borel (Problib.Measure.Space.pi (fun _ : Nat => borel)))) :=
  giryUniformDecoder StandardBorel.realSequence

/-- Each parameter law yields a measurable decoder fiber from the unit interval
into the sequence space. -/
@[trust_claim] theorem giryRealSequenceUniformDecoder_fiber_measurable
    (law : Giry.Law (Problib.Measure.Space.pi (fun _ : Nat => borel))) :
    MeasurableMap unitBorel (Problib.Measure.Space.pi (fun _ : Nat => borel))
      (fun seed => giryRealSequenceUniformDecoder law seed) :=
  giryUniformDecoder_fiber_measurable StandardBorel.realSequence law

/-- Pushing forward the standard uniform measure under the real sequence decoder
recovers the parameter joint law exactly. -/
@[trust_claim] theorem giryRealSequenceUniformDecoder_law
    (law : Giry.Law (Problib.Measure.Space.pi (fun _ : Nat => borel))) :
    uniform01.map (fun seed => giryRealSequenceUniformDecoder law seed)
      (giryRealSequenceUniformDecoder_fiber_measurable law) = law.val :=
  giryUniformDecoder_law StandardBorel.realSequence law

/-- The pushforward law of the sequence decoder parameterized by a monadic
bind equals the underlying measure bind. -/
@[trust_claim] theorem giryRealSequenceUniformDecoder_bind {α : Type u} {source : Problib.Measure.Space α}
    (law : Giry.Law source)
    (family : α → Giry.Law (Problib.Measure.Space.pi (fun _ : Nat => borel)))
    (measurable : MeasurableMap source
      (Giry.space (Problib.Measure.Space.pi (fun _ : Nat => borel))) family) :
    uniform01.map (fun seed => giryRealSequenceUniformDecoder (Giry.bind law family measurable) seed)
      (giryRealSequenceUniformDecoder_fiber_measurable (Giry.bind law family measurable)) =
      law.val.bind (Giry.toKernel family measurable) :=
  giryUniformDecoder_bind StandardBorel.realSequence law family measurable

end RePPL.Ch.Semantics
