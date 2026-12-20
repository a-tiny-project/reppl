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

/-! # RePPL.SMC

Sequential Monte Carlo library: evolve weighted particle populations over
sequences of observations using verified resampling, rejuvenation moves,
`runSMC`, IBIS, SMCP3, conditional exact blocks, particle Gibbs, and particle
marginal Metropolis-Hastings (PMMH). -/

@[expose] public section
