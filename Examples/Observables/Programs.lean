module

public import Examples.Observables.Counterfactual
public import Examples.Observables.Instrument
public import Examples.Observables.Minimax
public import RePPL.Inference.Observables.Program
import RePPL.Choir.Deliver

@[expose] public section

set_option autoImplicit false

namespace Examples.Observables.Programs

open RePPL.Inference.Observables.Lowering

def effect := affineProgram Counterfactual.unrestricted (Counterfactual.effect.answer
  (by decide +kernel))

def conditional := ratioProgram Counterfactual.monotone Counterfactual.restricted

def localEffect := ratioProgram Instrument.design Instrument.answer

def forecast := ratioProgram Filtering.means Minimax.twoSteps.answer

#deliver effectCode := effect.exhibit
#deliver conditionalCode := conditional.exhibit
#deliver localEffectCode := localEffect.exhibit
#deliver forecastCode := forecast.exhibit

end Examples.Observables.Programs
