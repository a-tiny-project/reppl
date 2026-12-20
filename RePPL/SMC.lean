module

public import RePPL.Inference.SMC.Block
public import RePPL.Inference.SMC.CollapsedIBIS
public import RePPL.Inference.SMC.Consistency
public import RePPL.Inference.SMC.Factor
public import RePPL.Inference.SMC.IBIS
public import RePPL.Inference.SMC.Loop
public import RePPL.Inference.SMC.MoveAgreement
public import RePPL.Inference.SMC.Particle.ExactIndexBlock
public import RePPL.Inference.SMC.Particle.PMMH
public import RePPL.Inference.SMC.Particle.Program
public import RePPL.Inference.SMC.Particle.Selection
public import RePPL.Inference.SMC.Population.Approximation
public import RePPL.Inference.SMC.Preserve
public import RePPL.Inference.SMC.SMCP3.Preserving
public import RePPL.Inference.SMC.SMCP3.Weighted
public import RePPL.Inference.SMC.Statistic.Traceback
public import RePPL.Inference.SMC.TableFilter

/-! # Sequential Monte Carlo

As new observations arrive we can update a collection of weighted samples
(*particles*) to approximate each successive posterior. For example, a
particle filter propagates each particle through the model, weights it by the
likelihood of the next observation and resamples the population.

`runSMC` composes updates whose proofs relate the incoming and outgoing
populations to their respective targets. These updates include resampling,
rejuvenation, IBIS, SMCP3 and conditional exact inference. The library also
supports particle Gibbs and particle marginal Metropolis-Hastings. -/

@[expose] public section
