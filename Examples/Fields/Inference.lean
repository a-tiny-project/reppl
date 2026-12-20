module

public import Examples.Fields
public import RePPL.Inference.Derive.Command
public import RePPL.Inference.Exact.Enumerate.BindMap
public import RePPL.Inference.Exact.Enumerated
import RePPL.Choir.Deliver
meta import RePPL.Inference.Derive.Command
meta import RePPL.Inference.Exact.Enumerated

@[expose] public section

set_option autoImplicit false
set_option reppl.derive.production true

namespace Examples.Fields

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Inference.Exact.Requests

open scoped RePPL.Inference.Exact.Enumerate.BindMap

ch def overlap (multiple : 𝔹) ⊢ ℝ≥0 := if multiple then 1 else 0

request evidence : Mass observe := derive

request joint : Integral observe overlap := derive

request separateEvidence : Mass separateFrames := derive

request separateJoint : Integral separateFrames overlap := derive

request bandEvidence : Mass band := derive

request bandJoint : Integral band overlap := derive

request clearEvidence : Mass clearSensor := derive

request clearJoint : Integral clearSensor overlap := derive

abbrev ObserveInputs : Ctx := [.real .all, .real .all, .list Interval]

#deliver evidenceCode : Val ObserveInputs (.real .nonneg) := evidence.exhibit.value

#deliver jointCode : Val ObserveInputs (.real .nonneg) := joint.exhibit.value

#deliver separateEvidenceCode : Val [] (.real .nonneg) := separateEvidence.exhibit.value

#deliver separateJointCode : Val [] (.real .nonneg) := separateJoint.exhibit.value

#deliver bandEvidenceCode : Val [.bool] (.real .nonneg) := bandEvidence.exhibit.value

#deliver bandJointCode : Val [.bool] (.real .nonneg) := bandJoint.exhibit.value

#deliver clearEvidenceCode : Val [] (.real .nonneg) := clearEvidence.exhibit.value

#deliver clearJointCode : Val [] (.real .nonneg) := clearJoint.exhibit.value

ch def runQueries (parts : List Interval) ⊢ Prob (ℝ≥0 × ℝ≥0) := do
  return (evidenceCode parts 0 1, jointCode parts 0 1)

end Examples.Fields
