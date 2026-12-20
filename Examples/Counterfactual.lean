module

public import Examples.Counterfactual.Identification
public import Examples.Counterfactual.Response
public import RePPL.Derive
public import RePPL.Inference.Weighted.Enumerated
import RePPL.Choir.Deliver

@[expose] public section

set_option autoImplicit false
set_option reppl.derive.production true

namespace Examples.Counterfactual

open RePPL RePPL.Ch RePPL.Inference.Core.Law
open RePPL.Inference.Exact.Requests RePPL.Inference.Weighted.Request

request sampler : WeightedSampler (response.bind askAbsent) := derive
request evidence : Mass (response.bind askAbsent) := derive
request numerator : Integral (response.bind askAbsent) indicator := derive

def direct := bindQuery response_safe askAbsent ask_safe

noncomputable def counterfactual := direct.throughView sampler

#deliver draw := counterfactual.exhibit
#deliver evidenceCode := (direct.throughView evidence).exhibit.value
#deliver numeratorCode := (direct.throughView numerator).exhibit.value

request untreatedRate : Integral reduceJoint.exhibit indicator := derive
request treatedRate : Integral response treated := derive

noncomputable def reducedNumerator := numeratorFromJoint reduceJoint untreatedRate
noncomputable def reducedEvidence := evidenceFromRate treatedRate

#deliver reducedNumeratorCode := reducedNumerator.exhibit.value
#deliver reducedEvidenceCode := reducedEvidence.exhibit.value

end Examples.Counterfactual
