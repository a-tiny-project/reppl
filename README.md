# RePPL

RePPL is a probabilistic programming system for verified inference in Lean.

It supports *interactive inference proving*. Users write an *inference script*
(a tactic script in Lean 4) which synthesizes both an inference algorithm
and a machine-checked proof that the algorithm satisfies its mathematical
specification for the model.

<!-- identified -->

[Project page](https://a-tiny-project.github.io/reppl/) ·
[The RePPL Interactive Inference Prover (preprint)](https://a-tiny-project.github.io/reppl/downloads/reppl-lafi-preprint.pdf) ·
[Becker et al., LAFI 2027](https://popl27.sigplan.org/details/lafi-2027-papers/8/The-RePPL-Interactive-Inference-Prover)

<!-- /identified -->

## Features

### Program the model

- Write and compose probabilistic programs in λCh, a higher-order probabilistic
  programming language embedded in Lean 4.
- Define models using discrete and continuous random variables, stochastic
  functions, recursion, and conditioning.
- Specify a model independently of the algorithms used to perform inference
  on it.

### Program the inference algorithm

- Construct verified samplers, density evaluators, normalizing constant
  estimators, and estimators of expectations.
- Combine exact and approximate inference within a single algorithm using
  enumeration, analytical marginalization, and Monte Carlo sampling.
- Construct custom Markov chain Monte Carlo (MCMC) kernels using
  Metropolis–Hastings, Gibbs updates, and involutive MCMC.
- Program sequential Monte Carlo (SMC) algorithms by composing propagation,
  importance sampling, resampling, and MCMC rejuvenation steps.
- Construct unbiased gradient estimators using automatic differentiation of
  expected values (ADEV).
- Combine interactive tactics with automated search to specialize inference
  algorithms to the structure of a model.

### Program the inference prover

- Define new inference operations by specifying their mathematical correctness
  requirements as Lean types, called *requests*.
- Develop reusable *inference construction rules* that compose inference
  algorithms together with their correctness proofs.
- Extend the library with new inference methods, register rules with the
  automated search procedure, and write custom tactics in Lean.

## Install

Clone the repository or download the
[source archive](https://github.com/a-tiny-project/reppl/releases/download/v26.12.0/reppl-v26.12.0.tar.gz).

```sh
git clone --depth 1 --branch v26.12.0 https://github.com/a-tiny-project/reppl.git
cd reppl
```

RePPL supports x86-64 Linux and Apple silicon macOS. With Nix installed,
enter the development environment with

```sh
nix develop
```

Alternatively, install [Lean 4.35.0](lean-toolchain), its matching version of
Lake, and [Zig 0.17.0](build.zig.zon).

On x86, the native runtime requires a processor that supports x86-64-v3.
On macOS outside the Nix shell, install the Xcode Command Line Tools or set
`SDKROOT` to the path of your macOS SDK.

## Use

Build the library and run its checks with

```sh
lake build
lake test
```

To use RePPL in a Lean file, import the library with

```lean
import RePPL
```

The [Examples](Examples/) directory contains probabilistic models and
inference scripts. The [inference library](RePPL/Inference/) contains the
specifications, construction rules, and tactics used to develop them.

## License

RePPL is distributed under the [MIT license](LICENSE). See the
[third-party notices](THIRD_PARTY_NOTICES.md)
for bundled dependencies.
