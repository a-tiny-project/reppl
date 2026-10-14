import Problib.Measure.StandardBorel.Real
import RePPL.Ch.Semantics.Giry
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.Semantics

open Problib.QuasiBorel
open Problib.Measure hiding Space
open Problib.Measure.Real (borel unitBorel uniform01)

universe u

/-- Universal semantic curried Uniform decoder for Giry real probability laws,
instantiating the standard-Borel decoder through the concrete real presentation. -/
@[trust_claim] noncomputable def giryRealUniformDecoder :
    Hom (Space.ofMeasurable borel (Giry.space borel))
      (Space.exponential (Space.ofMeasurable borel unitBorel) (Space.ofMeasurable borel borel)) :=
  giryUniformDecoder StandardBorel.real

/-- Fiber measurability of the real-law Giry uniform decoder from the unit Borel
seed space into the real Borel space. -/
@[trust_claim] theorem giryRealUniformDecoder_fiber_measurable (law : Giry.Law borel) :
    MeasurableMap unitBorel borel (fun seed => giryRealUniformDecoder law seed) :=
  giryUniformDecoder_fiber_measurable StandardBorel.real law

/-- Pushforward of the standard uniform measure under the real uniform decoder
recovers the input probability law. -/
@[trust_claim] theorem giryRealUniformDecoder_law (law : Giry.Law borel) :
    uniform01.map (fun seed => giryRealUniformDecoder law seed)
      (giryRealUniformDecoder_fiber_measurable law) = law.val :=
  giryUniformDecoder_law StandardBorel.real law

/-- Pushforward of the standard uniform measure under the decoder parameterized by
the bound real law recovers the measure bind. The initial law varies over an
arbitrary measurable source. -/
@[trust_claim] theorem giryRealUniformDecoder_bind {α : Type u} {source : Problib.Measure.Space α}
    (law : Giry.Law source) (family : α → Giry.Law borel)
    (measurable : MeasurableMap source (Giry.space borel) family) :
    uniform01.map (fun seed => giryRealUniformDecoder (Giry.bind law family measurable) seed)
      (giryRealUniformDecoder_fiber_measurable (Giry.bind law family measurable)) =
      law.val.bind (Giry.toKernel family measurable) :=
  giryUniformDecoder_bind StandardBorel.real law family measurable

end RePPL.Ch.Semantics
