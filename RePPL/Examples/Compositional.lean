import RePPL.Examples.InverseGraphics
import RePPL.Examples.InverseGraphics.External
import RePPL.Examples.Hospital
import RePPL.Examples.Teaching

/-! Executable finite companions. Exact interpretation exposes the complete
law over exact reals, so expected weighted queries can be compared with source
oracles. -/

set_option autoImplicit false

namespace RePPL.Examples.Compositional

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

def run : IO Unit := do
  InverseGraphics.External.run
  require (InverseGraphics.inferredPosterior == .rat (2 / 3)) "graphics source posterior changed"
  require (InverseGraphics.droppedPosterior == .rat (1 / 2)) "normalizer-loss witness changed"
  require (Hospital.weightedEvidence.val == .rat (7 / 32)) "Hospital source evidence changed"
  require (Hospital.inferredPosterior == .rat (3 / 7)) "Hospital source posterior changed"
  require (Hospital.redrawnPosterior == .rat (1 / 2)) "shared-name witness changed"
  require (Teaching.innerEstimate.integral id == 1) "inner estimator is biased"
  require ((Teaching.innerEstimate.integral Teaching.normalizedFirst : Rat) == 1 / 3)
    "normalization-bias witness changed"
  -- Compare every retained latent state, including impossible shared-name pairs.
  for context in [false, true] do
    for first in [false, true] do
      let scene := (context, first)
      let sceneMass := InverseGraphics.output.val.integral
        fun (draw : (Bool × Bool) × Ch.Finite.NNTerm) =>
          if draw.1 == scene then draw.2 else Ch.Finite.NNTerm.zero
      require (sceneMass == InverseGraphics.sourceTable.val.weightWhere
          fun (value : Bool × Bool) => value == scene)
        "graphics inference changed a joint state mass"
      for second in [false, true] do
        let database := (context, (first, second))
        let databaseMass := Hospital.output.val.integral
          fun (draw : (Bool × (Bool × Bool)) × Ch.Finite.NNTerm) =>
            if draw.1 == database then draw.2 else Ch.Finite.NNTerm.zero
        require (databaseMass == Hospital.sourceTable.val.weightWhere
            fun (value : Bool × (Bool × Bool)) => value == database)
          "Hospital inference changed a joint state mass"
  IO.println s!"graphics: Z(0)={(InverseGraphics.table false).val.total.val.render}, Z(1)={(InverseGraphics.table true).val.total.val.render}; posterior={InverseGraphics.inferredPosterior.render}; dropped Z={InverseGraphics.droppedPosterior.render}"
  IO.println s!"Hospital: shared likelihood={(Hospital.table true).val.total.val.render}, separate likelihood={(Hospital.table false).val.total.val.render}; evidence={Hospital.weightedEvidence.val.render}; shared posterior={Hospital.inferredPosterior.render}; redrawn name={Hospital.redrawnPosterior.render}"
  IO.println s!"teaching: unbiased mass mean={(Teaching.innerEstimate.integral id).val}; normalized estimate mean={(Teaching.innerEstimate.integral Teaching.normalizedFirst).val}; exact normalized mass={(Teaching.normalizedFirst 1).val}"

end RePPL.Examples.Compositional
