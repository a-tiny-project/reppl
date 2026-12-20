module

public import RePPL.Inference.MCMC.Auxiliary.Ball.Hamming
public import RePPL.Inference.MCMC.Auxiliary.Ball.Window
public import RePPL.Inference.MCMC.CRP
public import RePPL.Inference.MCMC.HMC.Vector
public import RePPL.Inference.MCMC.Invariant.After
public import RePPL.Inference.MCMC.Invariant.Normalize
public import RePPL.Inference.MCMC.LogWeight
public import RePPL.Inference.MCMC.Minorization
public import RePPL.Inference.MCMC.Minorization.Law
public import RePPL.Inference.MCMC.Refresh
public import RePPL.Inference.MCMC.Scale
public import RePPL.Inference.MCMC.Sequence
public import RePPL.Inference.MCMC.Slot
public import RePPL.Inference.MCMC.Stay

/-! # Markov chain Monte Carlo

A transition preserves a target distribution if starting with a draw from the
target and taking one step gives another draw with the same distribution.
`InvariantSampler` asks for a transition program together with a proof of this
property.

We can compose transitions that preserve the same target. The library includes
Metropolis-Hastings and involutive updates, scalar and vector Hamiltonian
Monte Carlo, Gibbs updates, refresh moves and auxiliary-variable methods.
Couplings and minorization bounds address the separate question of convergence
from other starting distributions. -/

@[expose] public section
