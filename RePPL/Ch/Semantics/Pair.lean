import Problib.Measure.StandardBorel.Pair
import RePPL.Ch.Semantics.Giry
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.Semantics

open Problib.QuasiBorel
open Problib.Measure hiding Space
open Problib.Measure.Real (borel unitBorel uniform01)

universe u

/-- Deterministic uniform decoder for probability laws on the measurable real product space. -/
@[trust_claim] noncomputable def giryRealPairUniformDecoder :
    Hom (Space.ofMeasurable borel (Giry.space (Problib.Measure.Space.product borel borel)))
      (Space.exponential (Space.ofMeasurable borel unitBorel)
        (Space.ofMeasurable borel (Problib.Measure.Space.product borel borel))) :=
  giryUniformDecoder StandardBorel.realPair

/-- Each decoder fiber is a measurable map from the unit interval into the real product space. -/
@[trust_claim] theorem giryRealPairUniformDecoder_fiber_measurable
    (law : Giry.Law (Problib.Measure.Space.product borel borel)) :
    MeasurableMap unitBorel (Problib.Measure.Space.product borel borel)
      (fun seed => giryRealPairUniformDecoder law seed) :=
  giryUniformDecoder_fiber_measurable StandardBorel.realPair law

/-- Pushing forward uniform measure on the unit interval along the decoder fiber recovers the joint real law. -/
@[trust_claim] theorem giryRealPairUniformDecoder_law
    (law : Giry.Law (Problib.Measure.Space.product borel borel)) :
    uniform01.map (fun seed => giryRealPairUniformDecoder law seed)
      (giryRealPairUniformDecoder_fiber_measurable law) = law.val :=
  giryUniformDecoder_law StandardBorel.realPair law

/-- Pushing forward uniform01 along the decoder parameterized by Giry.bind equals the measure bind. -/
@[trust_claim] theorem giryRealPairUniformDecoder_bind {α : Type u} {source : Problib.Measure.Space α}
    (law : Giry.Law source) (family : α → Giry.Law (Problib.Measure.Space.product borel borel))
    (measurable : MeasurableMap source (Giry.space (Problib.Measure.Space.product borel borel)) family) :
    uniform01.map (fun seed => giryRealPairUniformDecoder (Giry.bind law family measurable) seed)
      (giryRealPairUniformDecoder_fiber_measurable (Giry.bind law family measurable)) =
      law.val.bind (Giry.toKernel family measurable) :=
  giryUniformDecoder_bind StandardBorel.realPair law family measurable

end RePPL.Ch.Semantics
