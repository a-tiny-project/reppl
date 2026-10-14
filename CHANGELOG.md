# RePPL changelog

## v26.10.4

- Checked index addition and subtraction lower and run natively, returning
  below, above, or inside with a wrapped index in every branch. The exact value
  semantics and QBS lowering law cover both operations, including operands of
  different extents.
- The Choir lowering inlines statically known thunks. `lowerWithin` and
  `lowerWithinAt` lower `RePPL.Choir.Thunk.prepare code`, which is the code
  itself when the fragment holds it, and otherwise, for an `Inlinable` code
  whose inlining `RePPL.Choir.Thunk.inlineWork` counts at no more than
  `inlineNodes` (65,536 steps), the code with each bind of a returned thunk
  removed and the thunk's code copied to each force. `inlineWork` counts the
  steps `inline` may take before any copy is built, including copies it later
  erases and each weakening of a copy under a binder, so the cap bounds
  compile-time work and not only the result. That the count bounds the work is
  tested, not proved. Each force runs the code again, and a value drawn before
  the thunk was built stays shared. A thunk's code may not force, normalize,
  memoize or recur, and a thunk passed through data, a function or a result
  stays refused. `lowerModule` lowers the code as written. Inlining keeps the
  meaning of a plain phrase (`interpret_inline_at`) and a guarded loop's shape
  (`inline_loop`), and a program the lowering refuses as written and lowers
  after inlining has a source law at every budget, which its module computes
  (`lowerWithin_prepare_law`). Without a loop that law is the program's meaning
  (`lowerWithin_inline_meaning`).
- A closed program with a budgeted finite table lowers, and its module has a law
  the table represents (`RePPL.Choir.Law.lowerWithin_represents`).
  `RePPL.Choir.Within.represents` carries the representation through every bind,
  case, map and loop. At a first-order result the module's law measure is the
  table's (`RePPL.Choir.Law.lowerWithin_lawMeasure`), so its mass is the chance
  that every loop accepts within the budget.
- Tensor literals lower and run natively with products, indices and nested
  tensors, within `RePPL.Choir.Limits.executing`: 512 lanes, 4,096 payload
  bytes, 2,048 attribute nodes, depth 64 and 4,096 expanded operations. Exact
  finite and QBS readback cover their recursive entries; the writer rounds each
  real leaf once at its declared type.
- `RePPL.Choir.Region.rewrite` replaces each `normalize` on a program's spine of
  binds, cases, maps and lifts with an exact sampler of its body. A body it
  samples is a finite measure region: categorical draws, superpositions over a
  one-dimensional index, scores, cases, maps and nested normalizes, with a
  continuous draw only where nothing weighs its result. It returns `none` for a
  program that memoizes or recurses, that normalizes outside that spine and the
  region bodies it samples, or whose region it cannot sample. It also returns
  `none` when its bound on the work of building the regions, samplers' nodes
  included, exceeds `RePPL.Choir.Region.regionWork` (65,536), which it checks
  before building any, or when its bound on the rewritten program's evaluations
  per call exceeds `RePPL.Choir.Region.regionEvaluations` (1,048,576). The
  second bound treats a thunk, a force, a list fold, a value of a type that
  holds a list, a binder, used or not, of a type that holds a function, and a
  categorical, or a bound vector of weights, over more than 4,096 lanes as
  unbounded wherever they remain in the rewritten program, so such a program has
  no rewrite. Neither bound is proved; tests check the work bound against an
  instrumented count of the builders' walks. Where the program's meaning is
  defined (`Interpretable`), the rewritten program has the same meaning
  (`RePPL.Choir.Region.interpret_rewrite`). When the lowering accepts the
  rewritten program, its module's law is that meaning at every budget
  (`RePPL.Choir.Region.region_meaning`).
- `RePPL.Choir.Region.draw_positive` says that where a region's mass is
  positive, as it is at each `normalize` of an `Interpretable` program, the
  region's sampler almost surely makes no categorical draw whose weights total
  zero. There the sampler with each categorical draw scored by whether its total
  is positive (`RePPL.Choir.Region.guard`, used in proofs and tests and never
  emitted by lowering) has the sampler's own law, so the runs that meet a zero
  total, where the categorical falls back to a uniform draw, have probability
  zero. The statement is about exact laws: it says nothing of a single run or of
  a floating-point total.
- `RePPL.Choir.lowerWithin` and `RePPL.Choir.lowerWithinAt` lower a program that
  normalizes when `RePPL.Choir.Region.rewrite` replaces its regions and they
  accept the result. Where copying its thunks leaves a program they refuse, they
  rewrite its regions first (`RePPL.Choir.Region.prepareRegions`) and lower the
  rewritten program. Every program that lowered before lowers to the same module
  (`RePPL.Choir.Region.prepareRegions_of_lowerable`), and every closed module
  comes from one of the two routes (`RePPL.Choir.Region.lowerWithin_covered`).
  Through the second, the module's law is the program's meaning
  (`RePPL.Choir.Region.lowerWithin_region_meaning`), provided each `normalize`
  has finite, positive mass at every input, which the lowering does not check.
  Each categorical draw a sampler makes requires a positive total: the native
  call refuses, rather than answers, a draw that meets a weight outside [0, the
  largest finite double] or a total that is not a positive finite number. Even
  where every `normalize` has finite, positive mass, floating-point overflow,
  underflow or rounding in what the region weighs can cause such a refusal. A
  categorical in the program whose own weights total zero in floating point is
  read as uniform, the categorical's rule at a zero total, before the region
  weighs its outcomes. That fallback alone causes no refusal. A `normalize` of
  zero mass can cause a refusal too, but need not: the lowered
  `normalize (score 0)` answers `()`.
- The Pitman–Yor mixture's table of means is a memo block whose Gaussian
  certificate holds at every key and every number of items
  (`Examples.CollapsedFilter.block_scored`). A key's Church state carries the
  Normal parameters and the evidence, updated once per item at the key
  (`stateAfter`, `stateAfter_apply`), and the prior scored by those items'
  likelihoods is the final evidence times the Normal law at the final parameters
  (`foldAt_law`). `keyAnswers` delivers the block's mass and posterior through
  `Templates.scoredAnswers`, which builds both from a pure mass and a per-key
  scored-law identity. `MemoBlock.localScored_of_lawMeasure` turns a measure
  identity on the carrier into that scored-law identity, using
  `lawMeasure_sfin_injective`.
- Native `church.categorical` with `positive = true` refuses a call when a
  weight is negative or nonfinite, its sum is nonpositive or nonfinite, or a
  guide scaling is nonfinite. A finite-weight sum that overflows refuses rather
  than rescales. Ordinary categorical keeps its zero-total uniform rule; a draw
  after loop exhaustion does not set numerical failure.
- A leave-one-out collapsed Gibbs scan, Neal's Algorithm 3, keeps the collapsed
  posterior over Pitman–Yor partitions in the infinite-block regime
  (`Examples.CollapsedGibbs.scan_invariant`). Each site deletes one item and
  re-seats it at each slot of the others' partition in proportion to its seat
  factor times its posterior predictive given every other item. The proof
  disintegrates the posterior at the site, the others' partition and the item's
  slot (`partitions_site`, `weight_site`), so the item's evidence enters as the
  predictive factor rather than being erased. The likelihood is generic over a
  memo block whose scored law at every key is a mass times a posterior
  (`KeyCertificate`), with the predictive read by `MemoBlock.mass_reassign`, and
  the Pitman–Yor Gaussian mixture's table of means is one
  (`gaussian_scan_invariant`). The claim is invariance only.
- Memo read samplers draw only at a key's first occurrence when a closed result
  value can be synthesized. Duplicate lanes preserve the exact law without extra
  bounded-loop failures. Types without a synthesized value keep the existing
  sampler. Held-key delivery reuses the source interpretation, so `derive`
  delivers memo bodies containing loops.
- The leave-one-out collapsed Gibbs scan is Church code
  (`Examples.CollapsedGibbs.Church.scanCode`) whose section keeps the collapsed
  posterior over Pitman–Yor partitions (`Church.scan_invariant`). Each site
  reads the labels with list folds and draws a slot with the categorical
  primitive, weighted by the seat factor at rational `θ` and `d` times the
  predictive as a ratio of the mass Val. `Templates.collapsedGibbs` delivers it
  as a `ChurchInvariantAnswer` from `memCollapse`'s mass and posterior answers,
  so `rejuvenate` can use it as an SMC move. The claim is semantic: the scan at
  two items is in the native lowering's fragment, but no native run is claimed.
- Appendix D's Pitman–Yor mixture is the urn of its seat weights, then the table
  of means as a memo block, then a view
  (`Examples.CollapsedFilter.mixture_joint`, through `chain_deferred`,
  `source_urnFirst`, `urnFirst_joint`, `urnUpTo`, `view` and `view_returned`).
- `RePPL.Choir.Law.Open` proves the closed lowering theorems for a program in
  one argument. At each argument (`Module.lawAt`), the module `lowerWithinAt`
  lowers it to has the program's law at the module's attempt budget
  (`lowerWithinAt_law`), the program's meaning when it holds no loop
  (`lowerWithinAt_meaning`, `lowerWithinAt_inline_meaning`), the program's own
  law at that budget when it lowers only after its thunks are copied
  (`lowerWithinAt_prepare_law`), and the original program's meaning when it
  lowers only after its normalizes are rewritten
  (`lowerWithinAt_region_meaning`), each under the premises of its closed
  theorem. `lowerWithinAt_covered` splits every module it lowers to between
  these routes. The proviso is the closed one, which the lowering does not
  check: each `normalize` must have finite, positive mass in every environment
  of that `normalize`, including local binders.
- `Examples.CollapsedFilter.collapsedFilter` is a weighted sampler of Appendix
  D's mixture: the urn weighed by the used keys' masses (`urnAnswer`), then the
  occupied tables' posterior means (`memReconstruct`) and the view
  (`viewAnswer`). Fearnhead's per-step predictive weights multiply to the urn's
  weight (`telescoping`). They are real-valued and not Church code.
- Memo reconstruction can deliver a mem-free weighted sampler through its
  synthesized result default, drawing a posterior only at each key's first item.
  Closed certificates and native replay check the kept allocation, entries,
  weight and loop budgets, including duplicate and empty blocks.
- `RePPL.Choir.Law.Converge` relates a guarded loop's budgeted law to its
  meaning. At `n` attempts the accepted law is the `n`-th approximation, from
  the zero measure, of the loop's recursion (`accepted_unroll`). For any attempt
  law, it rises with `n` (`accepted_below`) and with the attempt law
  (`accepted_mono`). Its supremum is the loop's least law (`least_loop_apply`).
  A loop is interpretable exactly when its attempt is, the recursion's binder
  can be held, and the chance of accepting within `n` attempts rises to one at
  every input (`interpretable_loop_iff`). Its law is then that limit
  (`interpret_loop_apply`). `moduleLaw_loop` gives a closed loop's module the
  accepted law at its budget when the attempt is lowered and holds no loop. No
  limit is proved for a program that combines a loop with other code, and no
  rate of convergence.
- `Examples.CollapsedFilter.filterUpTo` writes Fearnhead's filter's model as a
  chain over the items: each step seats an item by the urn's draw and scores its
  predictive weight as Church code. Over every item the chain has the collapsed
  allocation's law (`filter_law`, through `drawUpTo_law` and `telescoping`). No
  sequential Monte Carlo population over it is delivered yet.
- `Ch.HigherOrder.valueMeasurable`: every pure value at first-order types is
  measurable on the first-order carriers, whatever its syntax, so a value's
  measurability premise no longer has to be decided from its code.
- Checked list containers round-trip byte for byte through Choir. The Church
  writer interns a program's list-policy attributes before its body, following
  Choir's table order.
- `Examples.CollapsedGibbs.collapsedSeating` is the urn over every item,
  reweighted by the masses at its distinct keys and read as a seating. At
  `θ = 1`, `d = 1/2`, with a horizon of at least the number of items, its law is
  the collapsed posterior the leave-one-out scan keeps (`collapsedSeating_law`),
  so `Templates.appendixGibbs` delivers the scan with no premise on the target
  and `derive` applies it. On the joint law of the urn and the table of means,
  scanning the seating and redrawing the table from the posteriors at the new
  keys keeps the joint law (`joint_scan_invariant`). Other `θ` and `d` are not
  covered.
- `#run` lowers a closed program as it is, and the kernel compares it with its
  source without pushing a substitution through it. Confirming a closed run of
  512 leaves took 37 ms, down from 6.4 s.
- `Examples.CollapsedFilter.stepAnswer` delivers each item's step of the filter
  chain as a properly weighted sampler at every encoding: a bootstrap step, the
  urn's draw paired with the predictive weight at the drawn seat. Any urn draw
  with an interpretation qualifies, Appendix D's among them (`seatDrawMeaning`).
- `Examples.CollapsedFilter.filterPopulation` runs `prefixSMC` over the filter
  chain with the bootstrap steps. Its population is properly weighted for the
  collapsed allocation, with resampling inside the proved contract, and its
  expected mean weight is the allocation's mass (`filter_evidence`).
- The closed collapsed-filter exhibit has source, delivery, admission and
  budgeted-law proofs. Its weighted urn and conjugate values run through Choir,
  while its nested view's native compile refusal is checked explicitly.
- `Examples.CollapsedGibbs.mixture_scan`: Appendix D's mixture at `θ = 1`,
  `d = 1/2` is the view of the joint law of the urn and the table of means, and
  the leave-one-out scan, redrawing the table from the posteriors at its new
  keys, keeps that joint law.
- `Examples.CollapsedGibbs.scan_primitive`: for `0 ≤ d < 1`, `θ > -d` and
  positive key masses, one collapsed Gibbs scan reaches every partition from
  every partition with positive probability, and Appendix D's Gaussian key
  masses meet the premise (`gaussian_scan_primitive`). No convergence is
  claimed.
- The clamp at zero answers positive zero for a NaN and a negative zero on every
  target.
- The `church` runtime builds and runs natively on aarch64-darwin as well as
  x86_64-linux; any other host is refused by name when Lake builds it. A process
  under Apple's hardened runtime is refused with outcome 58 before anything is
  mapped.
- A function past a bound of the code generator's target is refused with outcome
  59, and the message names the architecture, the bound, its figure and what the
  function asked for. On aarch64 a function holds at most 1,024 operations, so
  the capstone filter is refused there.
- `#run` audits the axioms of every constant its term names, imported ones
  included, where it audited only the current file's. A run of an imported
  answer whose certificate rests on an axiom beyond `propext`,
  `Classical.choice` and `Quot.sound` is now invalidated. Earlier versions
  confirmed it.
- On aarch64 a function holds up to 4,096 operations, so the capstone filter
  compiles and runs natively there as on x86_64.
- `derive` answers the mass and sampler premises of `exactBlock` for a block
  whose context holds an interval parameter, such as a copy probability left
  open. `RePPL.Ag.Rows.compile?` states such a block once as weighted point
  masses whose weights and outcomes are terms over the context, within budgets
  on source nodes, rows and row syntax, and `Rows.table_sound` gives the table's
  law at every input. A uniform draw is admitted when the rest of the block
  reads it only through one threshold. `rowsMass` and `rowsSampler` in
  `RePPL.Ag.Templates.FiniteBlock` answer from those rows, and a block over
  Booleans still takes the finite-context producers.
- `#run` belongs to the reppl package, in its `RePPLRun` library, which needs no
  native code. Without the church package, ordinary Lake elaborates, exposes,
  lowers and writes the program, reports `provisional` with the size of its
  written module, and later `confirmed`, `invalidated` or `unconfirmed`. It
  executes nothing. Importing `Church` still compiles and calls the module
  natively, as before. A run may name the slots of its program's context:
  `#run draws := term with keep ∈ [0, 1] := 3/4` labels one slot. Clauses are
  written outermost first, so clause `i` of `n` labels context index
  `n - 1 - i`. That slot's type must be `real`, `nnreal`, `positive` or
  `interval`, and the range must lie inside it. Each bound and default is
  rounded once from its exact fraction to the nearest double. A native run
  passes the defaults. `RePPL.Choir.Written.admit` checks and writes a module
  against limits its caller names. `Written.of` in `Church` checks against the
  running runtime's limits, and `Program.Refusal` is now
  `RePPL.Choir.Written.Refusal`.
- `toPositive? x` guards a real into `Unit ⊕ ℝ>0`: `inr x` where `x` is positive
  and `inl ()` elsewhere. A program can now reach the positive carrier from a
  real it computed, and case on the answer. The guard is measurable, its two
  pieces are PAP, and ADEV keeps the operand's tangent on the positive branch
  wherever the operand is nonzero. The finite evaluator decides the branch as it
  decides `<`, and refuses a guard it cannot decide. Native Choir conversion
  carries `to_positive`, and NaN answers `inl`.
- `+`, `-` and `<` read naturals: `natAdd`, `natSub` and `natLt` are value rows
  over `ℕ`, with `Nat.sub`'s truncation at zero. A program can now count, step
  and compare naturals it computed. The rows are measurable, and ADEV keeps them
  as they are. Native Choir conversion carries `nat_add`, `nat_sub` and
  `nat_lt`, and a call whose sum passes `2^64 - 1` refuses.
- The native runtime holds a weight of type `ℝ≥0` or `ℝ>0` as an f64 significand
  and a binary exponent while a program holds it as a value. A product, quotient
  or exponential of weights no longer underflows to zero or overflows to ∞
  there: `(10⁻²⁰⁰)² · 10²⁰⁰` answers `10⁻²⁰⁰`. Wherever the f64 answer was
  normal, zero, ∞ or NaN, every answer is unchanged, bit for bit. A weight
  written to a tensor, a list or the answer keeps the f64 range.
- `cut_with?` lists the template lines of each goal it opens beneath that goal's
  trace, as `derive?` does at its root: each template the goal left a parameter
  open for, and each goal that determined more than one template, with the one
  applied.
- `Interpretable.loop` proves a guarded loop interpretable where its attempt has
  a first-order interpretation that accepts with positive mass at every
  environment, stated as `FirstOrderInterpretation.LoopAccepts`. With such an
  acceptance registered for the attempt, `derive` closes the loop's
  `Interpretable` goal outright, where it used to leave the loop's position and
  readiness. A loop behind a plain definition is not read through it.
- `natFloor x` reads a real as a natural: `⌊x⌋` at `x ≥ 0` and zero below. A
  program can now bucket, count and index by a real it computed. The row is
  measurable, and ADEV keeps it constant away from the positive naturals. The
  finite evaluator reads literals and settled enclosures, and refuses a floor it
  cannot read. Native Choir conversion carries `nat_floor`, and a call whose
  operand is NaN, infinite or at least `2^64` refuses.
- `a + w` adds a nonnegative `w` to a positive `a` and stays positive, as a
  conjugate shape update needs. Either order reads, the sum is measurable and
  PAP, and ADEV adds the tangents with no premise. Native Choir lowers it to
  `real_add`.
- `lgamma a` reads `log Γ(a)` at a positive `a`, as a Gamma or Dirichlet
  normalizer needs. The row is measurable. It is outside PAP and ADEV, so a
  gradient through a moving operand is not offered. Native Choir refuses it by
  name until its pinned `lgamma` lands.
- `log1p x` reads `log (1 + x)` of a real, exact on `x > -1` and zero at and
  below `-1`, as a mixture's remaining prior mass `log1p (-(exp t))` needs. The
  row is measurable and PAP, and ADEV differentiates it by the chain rule
  wherever `1 + x` is nonzero. Native Choir lowers it to CORE-MATH's `log1p`
  behind a guard at `-1`.
- A template is keyed by the request its answer asks, read through every
  `Request.pullback` and `qualify` around it, so `derive` tries it only at goals
  asking that request. `@[template r]` registers a template at a named rank
  `r : PolicyRank` of its request's category, and the library's templates take
  named ranks at their former priorities. `@[explicit_cut]` keeps a template,
  such as `stayInvariant`, to `cut_with`.
- `RePPL.Ag.Refinement` is now `RePPL.Refinement`, in the module
  `RePPL.Refinement`, with no alias: write `Refinement` or `RePPL.Refinement`
  where `Ag.Refinement` was written, and import `RePPL.Refinement`.
  `OptionalHole` stays `RePPL.Ag.OptionalHole`, now in
  `RePPL.Ag.Templates.Registry`.
- `sin x`, `cos x` and `atan x` read the sine, cosine and arctangent of a real,
  as rotations, angles and a loop-free Gaussian sampler need. The rows are
  measurable and PAP, and ADEV differentiates them by the chain rule everywhere.
  Native Choir refuses them by name until its pinned routines land, so every
  machine answers the same bits.
- `logBetaOf a b`, `logChooseOf n k` and `atan2Of y x` are library functions
  over those rows. The first two read `log B(a, b)` and `log (n choose k)`
  through `lgamma`, and the third reads the angle of `(x, y)` in `(−π, π]`, with
  its polar inverse proved.
- `derive!` derives strictly: at each goal it tries only the first rank of
  templates the goal matches, accepts only a template that closes every premise,
  and fails with that goal's report when none does. `derive` logs one line when
  it answers a goal with a template ranked below one it tried there first.
  `reppl.derive.searchHeartbeats` bounds the heartbeats one run's template
  candidates take between them, and a candidate it stops is reported as stopped
  by that budget.
- `derive` keeps a template only when its premises leave no open goal. A
  template that leaves a proposition is undone and its open premise reported,
  and a lower-ranked template that closes answers instead; `cut_with` takes a
  template with its premises open.
- When a template listed in `derive using [...]` matches a goal, `derive` tries
  only the listed templates there, and one that fails leaves the goal open
  instead of falling through to a registered template.
- Native church's `exp`, `log`, `log1p`, `expm1`, `sin` and `cos` answer
  CORE-MATH's correctly rounded bits, so x86_64-linux and aarch64-darwin answer
  the same bits for every double. Before, each host's own math library answered
  them, and a value could differ in its last bit from host to host.
- The x86_64 native library now requires an x86-64-v3 processor: Intel Haswell
  (2013) or newer, or AMD with AVX2. Intel processors before Haswell are no
  longer supported, and neither are AMD processors without AVX2, including
  Piledriver and Steamroller, which have FMA3 but no AVX2. CORE-MATH's routines
  need the fused multiply-add instruction, which x86-64-v3 guarantees.
  aarch64-darwin is unchanged.
- The README adds a Related work section, which points to SciLean.
- The torii mark stays visible on a dark background: its ink turns cream there,
  where the portal's black half used to vanish.
- Because native `exp`, `log`, `log1p`, `expm1`, `sin` and `cos` now answer
  correctly rounded results, a result that passes through them can change in its
  last bit from the previous release on some machines. No seeded fixture changed
  in this release. A later release brings a new random generator, which will
  change seeded numbers and show the old and new values side by side.
- Native Choir now computes `sin` and `cos` with CORE-MATH's correctly rounded
  routines, as it computes `exp` and `log`, and still refuses `atan` by name
  until its native routine lands.
- `normalCdf x` reads the standard Gaussian distribution function Φ of a real as
  a probability, so a probit coin is `u < normalCdf (w * x)`, and
  `logNormalCdf x` reads `log Φ(x)` as a real, which stays accurate in the lower
  tail. Both are measurable and PAP. ADEV differentiates `log Φ` with slope
  `φ / Φ`, and gives Φ, a probability, no tangent. `erfOf x` is the error
  function over Φ. Native Choir refuses both rows by name until its routine
  lands.
- Under a list policy, the checked writer admits a `foldM` whose step holds no
  loop, which lowers to one `church.list_iterate`, when the list checker bounds
  every state the step builds. Native church runs it as one loop over the list,
  first element first. Before, such a program was refused unwritten
  (`Written.Refusal.unchecked`).
- The Gamma sampler's parts in `RePPL.Distributions.Gamma` (`attempt`, `body`
  and the rest), the runtime categorical draw
  `RePPL.Distributions.Categorical.Runtime.pick` with its parts, Beta's `body`
  and `first`, the Exponential and Geometric `finish`, and the Normal polar
  `scaledPoint` and `affineValue` are written in `ch def`. Each denotes the same
  program as before and registers its equation as a spelling.
  `Categorical.Runtime.appendLast` is stated at the one context `reversed` uses,
  so `interpret_appendLast` no longer takes a context.
- The proofs archive adds `Problib.Analysis.PAP.Trace`, which certifies a kernel
  between Euclidean components as a countable sum of trace pieces: each piece
  has a return map that is PAP jointly in the environment and the trace, and a
  weight that need only be measurable. Certificates are closed under return,
  draw, score, countable sums, substitution, bind, case splits on a c-analytic
  guard, normalization and sums of strata. A sum-valued output is certified one
  component at a time. `Problib.Analysis.PAP.Jump` shows that a map with upward
  jumps dense in an interval has no PAP representation. `Tests.TraceInvariant`
  certifies a recursive call at a drawn argument, two counted calls, a normalize
  whose normalizer is not PAP, and a bind from a sum-valued source whose payload
  dimension changes with the tag.
- A directional derivative is asked as a request with a guarantee: the program
  delivers its estimator's family of laws, and the guarantee says that family
  estimates the derivative. `DirectionalAnswer` and `DirectionalAnswerAt` read
  the derivative through `jet`, its law through `law`, and the guarantee through
  `estimates`, where code used to read `witness`.
- `derive` closes a guarded loop's position and readiness where the fold leaves
  them beneath a call, a `mem` or a fold's step, from a registered law-side
  acceptance of the loop's attempt. The Normal polar and Gamma attempts register
  theirs (`attempt_lawAccepts`), so the Gaussian, Gamma, Beta and Dirichlet
  sites that left `Recur.Holds` and `Recur.Ready` now close. The Beta, Gamma and
  Dirichlet `total_left` witnesses are now `total_closed`.
  `RePPL.Tests.DeriveLoopReady.wrapped_left` is now `wrapped_closed`, and its
  `gaussian_left` is gone.
- `derive` closes a probability recursion's position, `Recur.Holds`, where the
  result is unit, Boolean, natural, real, nonnegative or positive, at a literal
  of it. Pins with no acceptance in scope now leave only `Recur.Ready`:
  `GaussianNetwork.chain_left`, `total_left` and `fieldHead_left`,
  `DeriveInterpretable.loop_left` and `DeriveLawSide.loop_pinned`.
- `derive` closes the normalizability that `Interpretable (normalize p)` asks of
  `p`'s law kernel. It answers from a hypothesis, from a fact stated at the law,
  from the conditioning rules at the law kernel, or, at `p.weaken`, `p.rename`
  and `p.subst`, from readiness at `p`. `ChargedRegion.uniformBelow` charges the
  draws below a positive rational threshold on a uniform draw, so a likelihood
  positive only below such a threshold is derived, where before positivity on a
  charged region was proved but not derived. A `normalize` that `derive` used to
  leave open at its normalizability, as in `Tests.DeriveInterpretable`'s
  `normalize_left`, now closes from the hypothesis in hand.
  `#normalize_readiness` reports each run's attempts, rollbacks, refusals and
  the route each closing goal kept.
- `ch%` and `ch def` read `let mut`, the reassignments `x := e` and `x ← m`, and
  `for y in ys do …` over a runtime list as the library fold
  `HigherOrder.foldM`, so a template stated at `foldM` matches a surface loop
  with no spelling lemma. The body may draw and score. The forms a fold cannot
  express are refused with a message that says what to write instead: `break`,
  `continue`, `return` in a loop body, `while`, `repeat`, a reassignment in
  nested code or of a name not declared `let mut`, a `let mut` with a pattern, a
  loop over several lists, `for h : x in xs`, an invariant, a value that is not
  a list, an element that binds a state variable's name, and a reassignment of a
  `let` that shadows a mutable variable. Every accepted loop means what its text
  means under ordinary lexical scope.
- A fold the surface wrote prints back as the loop it was written as, so it
  round-trips. Before, it printed as `foldM` over three nested `ch%` programs.
- `#deliver` and `#run` leave a measure kernel as written instead of exposing
  it: a term whose type is `Problib.Measure.Kernel`, through at most four
  reducible aliases, and that names an imported noncomputable constant. An
  `implemented_by`, `extern` or opaque parent that only such a kernel makes
  noncomputable stays folded until its arguments are exposed, and a kernel still
  present in the delivered term is then exposed as before. Delivering the
  template capstone's filter now takes about 161,000 heartbeat units of its
  800,000, where full exposure ran past 6,000,000. A delivery the compiler
  refuses lists the kernel terms the delivered term still holds.
- `derive` answers a call's domain from a registered law-side `Interpretable`
  fact of the callee, moved through the call's own substitution by
  `Interpretable.subst`, before it reflects the callee's code. A call inside a
  larger program is reached by splitting the program at its nodes and unfolding
  named programs down to the call. `Normal.gaussian_lawInterpretable` registers
  the polar Gaussian, so the domain of `Family.gaussian (0, 1)` takes about
  185,000 heartbeats where it took about 46 million, and the chain and field
  head of `Tests.GaussianNetwork` take about 490,000 and 310,000 where they took
  about 121 and 89 million. A program that calls no registered block is
  reflected as before, and no old interpretation is bridged to the law side.
- Each definition `ch def` declares is tagged `chDeclared`. `lake test` checks
  that examples and tests write their models and proposals in `ch def` and
  register no rules of their own, and holds the library's distributions to the
  same rule. Each finding not yet repaired is allowed per module under the
  reason it waits for, and an allowance only shrinks. Registries record each
  rule at the point it is added, local ones included, and the surface records
  each Lean term it keeps in a program, so the check reads both after import.
- A notebook capsule carries definitions whose compilation first creates an
  auxiliary declaration. Before, the capsule refused them, because the
  compiler's aux-declaration cache was missing from its list.
- Source-link build helpers take the source URL from explicit configuration or
  GitHub repository variables. Revision-only helpers resolve commits without a
  source URL.
- The sampling, density, nonnegative-integral and signed-integral plans ask that
  the source be `Interpretable` and state their later premises at that proof's
  first-order kernel. A data premise no law-side rule answers moves to a derived
  old interpretation, as before, and the trace counts each move apart from the
  readiness fallbacks. The data fallback never moves a readiness premise. A gap
  is now labelled by the head of its hole, so a normalizability hole over a loop
  reads as `normalize`.
- In automatic certificate selection, a density goal's reference becomes a call
  only when a certificate at the source's head then meets it. Otherwise the
  reference keeps its spelling, so the conditioning rule, which names its
  reference through the source, still meets it after the source's premise moves.
  `derive using … only` tries no certificate and retypes the reference as
  before.
- A DreamCoder example writes the program-learning model of Ellis et al. (2021)
  in `ch def`: a grammar over arithmetic tokens and three learned functions, a
  prior over those functions, a 0/1 likelihood per task, the joint model over a
  runtime list of tasks, a recognition model and a dream program. Its tests run
  a learned function that calls another, and the likelihood, on the exact
  evaluator, and `derive` interprets the grammar and the library.
- The Pitman–Yor runtime's seat weights are written in `ch def`, and each builds
  the same tree as before.
- The polar Gaussian's readiness facts, its attempt's acceptance and admission,
  the attempt's and the sampler's interpretations, and its law-side domain, are
  registered in `Normal.Polar.Family` beside the sampler instead of in
  `Normal.Density`. A module that calls `gaussian` with only the sampler's
  module imported now gets the same domain answers from `derive`, the sampler's,
  its loop's and its callers', as one that imports the densities. The density
  certificates and realizers stay in `Normal.Density`.
- `Normal.likelihood observation latent variance` is the Gaussian density in its
  variance, a library function with its peak registered as its ceiling
  (`likelihood_ceiling`). `derive` bounds it for the conditioning rule at any
  variance that reads no draw. The Gaussian example scores it in place of its
  own copy.
- Build provenance preserves revision and version outputs when no source URL is
  configured. Consumers that read a source link receive the configuration
  diagnostic during compilation.
- A phrase spliced into a `ch` program beneath several binders is one renaming
  across them, as an open call already reads its callee, instead of one
  weakening per binder. Checking a program that calls others renames each
  variable once. On one thread, counting elaboration and kernel together, the
  DreamCoder likelihood's admission by `rfl` falls from about 52 s to about 5 s,
  and `derive` on its task from about 76 s to about 4 s.
- A Gaussian call's density as a pure value, `gaussianCallValueRealizer`, is
  registered in `Normal.Density` beside the call's density, instead of in the
  SMCP3 template module, and the `gaussianWeight` value it delivers is defined
  beside the Gaussian density's code in `Ag.Continuous.Gaussian`. A caller that
  imports Normal's densities and `derive` gets a Gaussian draw's density against
  Lebesgue measure as a value without importing any template.
- A trace walk example writes one step of an agent trace in `ch def`: a
  mini-shell program or a piece of prose, generated as a walk through its parse
  under an unambiguous grammar, each rule weighted log-linearly in Gaussian
  symbol vectors, with program outputs conditioned on. Its tests evaluate step
  likelihoods on the exact evaluator, and `derive` interprets the prior, a step
  and a trace.
- A trace copy example extends the trace walk: each piece of text is drawn by
  the walk or copied from an earlier piece of the session, with the source
  summed out exactly. Its tests evaluate pieces and a session on the exact
  evaluator, and table the hidden source as a draw to the same value.
- `derive` reads conditioning written as its bind-score-return expansion, as a
  `ch def` do-block writes it, as the `Code.condition` it expands. A scored
  target written in the surface now derives the density its `Code.condition`
  twin derives, against Lebesgue measure as well as its proposal. Programs that
  only resemble the expansion, such as two scores or a score and return behind a
  name, are read as before.
- A trace pace example adds a Markov chain over an agent's step types, each
  step's text its emission, with the types summed out exactly by the forward
  algorithm. Its tests check the forward values against the same chain written
  as explicit draws, on the exact evaluator.
- `derive` opens the syntax's derived operations, such as `Code.condition`,
  toward a registered call beneath them, and sees a call behind named programs.
  The domain of a condition of a Gaussian call cites the registered law-side
  fact instead of reflecting the polar loop, whose reflection measured about 47
  million heartbeats in one test. A call in a branch of `Code.ite` is still
  reflected.
- `cut_with T (hole := v)` fills a hole by name. An inference tactic named at a
  hole that asks a request runs as a nested `cut_with` at that hole's goal, with
  named arguments of its own, so a tree of holes is written in one call, as in
  `cut_with weightedBind (next := exactBlock)`. A value named at an optional
  hole fills it. A name the goal has no hole for is refused with a table of the
  holes it left open, each with its kind and type, and so are a hole named twice
  and an inference tactic given a positional argument. `cut_with?` prints each
  nested cut under the hole it filled. A named value is never replaced by the
  hole's default, and a hole both named and claimed by a `case` arm is refused.
  A goal whose type mentions another goal of the call waits until that goal is
  filled. Once an arm fills it, the waiting goal is derived; before, it stayed
  open after the arm.
- `cut_with` refuses a hole still open after the named values, the defaults,
  `derive` and any `case` arms. The error gives the hole's type, why `derive`
  did not answer it, and the call that fills it, as in "Fill it:
  `cut_with importanceAgainst (proposal := …)`". `cut_with?` leaves such holes
  open as before, and ends with a `Try this:` suggestion of the call in named
  form: a plain `cut_with` when no hole stays open, and `cut_with?` otherwise.
  An arm's names for its goal's hypotheses, `case tag x`, become `rename_i x`. A
  tactic block named for a hole, `(hole := by …)`, runs at the hole's goal after
  `derive`, as a `case` arm for it would, and a goal the block leaves open is
  refused under the hole's name. At a parameter that other goals depend on, the
  block is a term, filled first. A named optional hole is never taken as `none`:
  a value that leaves it open is refused.
- The trace walk's vocabulary adds five words (passes, pass, does, fix, at), so
  its rules and the copy and pace examples' symbol tensors grow from sixteen to
  twenty-one. A piece outside the vocabulary is still written by copying. The
  copy example names a vector's weight and its attention weight.
- The trace pace and DreamCoder examples import Gamma's density facts, so
  `derive` interprets their Gamma priors and their whole models.
- Trace communication examples add facts read from a mini-shell's outputs, a
  literal speaker over weighted meaning–phrase pairs, an incremental RSA speaker
  and a pragmatic listener over goals, and content over known facts, each with a
  step function and a sampler that its tests check against its score. The trace
  pace example now conditions on whether what the outputs establish meets the
  goal, in place of a flag given per step.
- `derive` closes the interpretability of a call's substitution over the
  constructs it is built from, so a call's readiness no longer leaves it open.
  The Gaussian example's requests, and the tests that derive them again, close
  on the law side, with no derived kernel interpretation.
- `import RePPL` brings the library alone. The examples moved to
  `import RePPL.Examples`, which `lake build RePPL` still builds, and the import
  check refuses an example or a test the library root reaches.
- A closed program spliced beneath two or more binders prints as its name again,
  as it does beneath one, rather than as a `Phrase.rename` term. A renaming that
  is not a weakening still prints as the Lean term.
- `log` of an `ℝ>0` operand is a real value in `ch def` and `ch%`, as `exp`
  where `ℝ>0` is expected is a positive one, so a closed function can write
  `exp (α * log p)`. On `ℝ` it is still the computation a `let r ← log x` binds.
- The Alarm, Alarm derivative, Hospital, inverse graphics and observations
  examples write their programs as `ch def`, with host parameters as section
  variables, and each builds the same tree as before.
- The traces example scores an observed session exactly. The goal and each
  step's type are summed out by a forward algorithm whose cells live in a list,
  the listener moves the goal at each instruction, and each step's text is
  scored by the walk with copy, or by content and the speaker for a report.
- Every module that reaches a library sampler now reaches the modules that
  register its facts, so `derive` cites them at every caller. Gamma draws under
  `vmap` close, and a new boundary check names any module that reaches a sampler
  without its facts.
- The traces speaker weighs the literal listener's belief raised to a
  rationality, `L0^α = exp (α · log L0)`, and the listener, content and the
  session take it. Every check at rationality one is unchanged, and at two the
  speaker's informative `at` sharpens from 3/4 to 9/10. The session's forward
  sums and their enumeration move to `RePPLSlowTests`, a library outside the
  default build, and the default build keeps the listener's reading of the
  prompt.
- `derive` no longer reopens a law-side normalize goal on the old side once the
  law side refuses it. A refused normalize now reports the law-side goal, the
  open side conditions of each candidate, and the summaries at its program.
- A trace shell example runs the trace walk's programs in a mini shell, and a
  trace synthesis example uses the walk and copying as a prior over programs
  that reproduce a task's outputs. Its tests table the exact posterior of two
  small tasks, with and without copying from the prompt.
- The traces example spreads a session's probability over its observed events,
  each event's chance given everything before it, labeled as pace, call
  structure, call pieces or prose, so held-out bits split by what the agent was
  doing. The labels' products multiply to the session's probability exactly.
- The term evaluator tables a `foldM` over a list it evaluates, one element at a
  time, with `Finite.loopTable?`. Rows with equal states merge and rows whose
  weight is zero drop after each element, and a fold refuses when that compacted
  table has more rows than its cap. `loopTable?_sound` proves the table is the
  program's law, as `Finite.sound` does for `table?`. A fold under `superpose`
  or `vmap`, or a `loop` in a step, still refuses.
- With `set_option reppl.derive.production true`, `derive` and `cut_with` refuse
  an answer whose record names a rule, template or proof declared in an example
  or a test, and name the first such declaration; a kept interpretation that
  `derive` tagged and `Tests.Fresh` declares passes. A template is read at the
  head constant of its term. The boundary check adds three rules: no rule the
  library registers names an example or a test, and in the fresh suite no
  declaration with a range of its own states a proposition and no module exports
  a simp entry or an instance whose type has a library class at its head.
- A trace library example adds a Pitman–Yor store of program fragments, with
  holes at words, to the trace synthesis prior. A program's own commands join
  the store as it is written, and a stored fragment makes the programs that
  reuse it likelier.
- Church functions update a Gaussian network's runtime rows by one observation.
  `collapseFn` is Problib's `Network.update` and `evidenceFn` its evidence, at
  rows of any shape: `canonFn` cuts or pads each row to its position, and the
  draw over any rows has the law of that network. `addPaddedFn`, `scaleFn` and
  the one-hot and block coefficients read sums, single entries and blocks of the
  drawn list through `dot`.
- Under `reppl.derive.production`, a `cut_with` template must be an identifier
  naming a global constant, and that constant is the one applied. A wrapped
  term, an `@` form, a local and a projection of a local are refused before they
  are elaborated. The three memo delivery rules that `derive` applies by name
  are now classified as rules, subject to the record's existing filters: a
  pinned request records the one that fired, and a request through a copy
  declared in a test is refused.
- `RePPL.Ag.Elimination.sameFold` tests whether two terms are the same term, and
  `sameFold_sound` proves that a `true` answer is an equality. It answers
  `false` at an atom or interval constant, an atom or index comparison, index
  arithmetic, a tensor reduction, tabulation or indexing, a general literal and
  a thunk. A variable of any type is in its domain.
- A family of eliminable latents gives a statistic, the law it stands for, and
  how it reads a draw or a score as a call of one of its callees. A `Witness` is
  a derivation that a residual program stands for a source program against a
  family: the family's draws integrated out, a weight at each observation, a
  sampler for what reads the latent, case splits kept or resolved, and binds of
  binds, of case splits and of lifted programs taken apart. Given a witness,
  `Witness.sound` states that the residual has the source's law averaged over
  the latent at the statistic, `Witness.sound_initial` that a whole program's
  residual has the program's law, and `Witness.collapsed_law` that a residual
  with no kept code is its weights' product times its sampler. That product is
  positive where the frame holds, and finite for a residual with no kept code.
  No search builds a witness and no family is instantiated yet, so no program is
  classified.
- `RePPL.Ag.Elimination.sameFold` now compares atom and interval constants, atom
  and index comparisons, index arithmetic, and a tensor's reduction, tabulation
  and indexing. It answers `false` only at a general literal, a thunk, and code.
- The laws behind presented samplers, weighted draws, the four `vmap` lane
  rules, replicated draws and picked lanes are now also stated for any
  first-order reading of the programs involved, without asking for a
  kernel-semantics derivation of the delivered program. Each comes with a
  reading of the delivered program built from its inputs' readings, for example
  `sampler_delivers`, `vmap_delivers`, `monte_carlo_delivers` and
  `pick_delivers`, and `FirstOrderInterpretation.vmap` reads a `vmap` from its
  body. No existing statement, rule or search registration changed.
- Compiled evaluation shares a function's tensor argument when its table holds
  at most 1,024 rows and thunks: each entry is computed at most once per shared
  binding, when demanded, where a fold that carried a tensor recomputed it at
  every read. Larger tensors and kernel evaluation are unchanged.
- `derive` proves the `Interpretable` fact of a named callee once in the
  environment that keeps it, and cites it at each call of that constant under
  renamings, weakenings and at most one substitution, when the callee has no
  registered fact and its body reaches one. The traces model's prior takes 25
  steps. A request leaves its facts to later requests where the file elaborates
  in order. Under the default a `theorem` reads the facts the file held and
  leaves none of its own. With `reppl.derive.production` set, a fact is read
  through the declarations its trace names.
- A `Witness` keeps bound code and case splits whose image reads no latent
  (`keepImage`, `branchImage`), not only code over kept variables. Code that
  reads a variable bound by a pure `let`, by an alias or by a resolved case
  payload can then be kept as written. `Witness.sound`, `Witness.sound_initial`
  and `Witness.collapsed_law` cover the two rules with their statements
  unchanged.
- `RePPL.Ag.Elimination.Table` holds the values a reader makes as numbered rows:
  a pure term over earlier rows, or a real sum or product, a one-entry list, a
  scaled list or a padded sum of earlier rows. `intern` returns the number of a
  row it recognises as equal, by `sameFold` on a term, or adds the row; a term
  holding a general literal or a thunk is not recognised and is added again.
  `wrap` writes the rows as a chain of `let`s, and `prune` states a term over
  the rows it mentions alone. `intern_spec`, `wrap_eval`, `wrap_pure` and
  `prune_value` prove that the chain is pure and evaluates to the wrapped term
  at the rows' values.
- `RePPL.Ag.Elimination.Affine.Form` and `Affine.Meaning` give a reader of
  affine reads its values. A form is an offset row and coefficient rows keyed by
  the part of the nodes they multiply; a meaning is a form, a part, a pair, a
  viewed part or a row. `Form.add` and `Form.scale` add rows to the table, and
  `Form.add_spec`, `Form.scale_spec`, `Meaning.row?_spec` and `finish_spec`
  prove each step's result denotes the sum, the scaling, the row or the applied
  function at every reading of the rows the step left.
- `RePPL.Ag.Elimination.Affine.Read` reads supported real terms over a list of
  nodes as affine forms. Unary and binary constructors read their operands
  first; an uninterpreted operation becomes a table row when its operands have
  rows. A list case is accepted when its branch forms agree structurally after
  terms on the empty part are removed. `read_spec` proves the resulting meaning
  denotes the source term's value at every reading of the rows the pass left.
- `RePPL.Ag.Elimination.Affine.Emit` writes a read back as a term. `affine?`
  takes a real over a list of nodes and returns one pair, an offset and a list
  of coefficients, over the rest of the context, or a refusal with a sentence
  for its writer. On success, for a pure source, `affine_eval` proves the real
  equals the offset plus the dot product of the coefficients with the nodes, and
  `affine_pure` proves the pair is admitted.
- Program rewrites are also stated on a program's law, with no carriers, in
  `RePPL.Ch.HigherOrder.Rewrite`: `LawRefines program rewritten` says the
  rewrite is interpretable wherever the program is, with the same law, and
  `LawJoins` says two programs rewrite to one. Bind congruence in the source and
  in the continuation, a returned value inlined, exchanged with a bind or
  replaced by an equal one, and the kernel the rewrite has at first-order
  carriers (`LawRefines.kernel`, `LawJoins.kernel_eq`) are proved for them.
  `Phrase.Refines`, `Phrase.Joins` and their lemmas are unchanged.

## v26.10.3

- Natural-to-real conversion now lowers to `church.nat_to_real` and executes
  with unsigned 64-bit input and nearest-double output.
- `RePPL.Ch.HigherOrder.MemoCollapse` eliminates a finite scored memo block. A
  block draws a memo table over the naturals, scores `n` items at the entries
  for the keys a Church assignment gives them, and returns the assignment with
  the entries (`MemoBlock.source`). When a mass and a posterior make each used
  key's scored law the mass times the posterior (`MemoBlock.Factorizes`), the
  assignment marginal scores the product of the masses at the distinct used keys
  (`memo_block_marginal`), and the block is that score followed by one posterior
  table read at the same keys (`memo_block_reconstruct`). Both hold after an
  allocation drawn before the table (`memo_joint_marginal`,
  `memo_joint_reconstruct`).
- `RePPL.Ag.Memo.Collapse` answers requests through a collapsed memo block.
  Given a mass and a posterior answered for one key's scored law, an answer
  about the collapsed allocation answers the request pulled back along the
  assignment view of the source (`Templates.memCollapse`), or the same request
  when the source returns only the assignment
  (`Templates.memCollapseAssignment`). A weighted sampler of the collapsed
  allocation followed by posterior draws at the drawn keys is a weighted sampler
  of the source (`Templates.memReconstruct`). That the source has the block's
  law is each template's premise. The sampler's law is proved, but its exhibit
  draws a memo table and does not yet run natively.
- `RePPL.Choir.Law.Loop` proves the lowering of programs with guarded loops. At
  an attempt budget, a closed program's module has the law that `WithinLaw`
  gives the program (`lowerWithin_law`): its meaning where it holds no loop
  (`WithinLaw.eq_meaning`), and at a loop the part of
  `Code.retry attempt budget` that accepts (`withinLaw_loop_retry`). The native
  module answers `inl ()` when some loop runs out of attempts, so the law's mass
  is the chance that every loop accepts within the budget.
- Every program the Choir lowering accepts meets the premises of its correctness
  theorems. Every lowered phrase has a meaning
  (`RePPL.Choir.Law.interpretable_of_lowered`), so `lowerModule_law` holds for
  every closed loop-free program the lowering accepts. Every code the lowering
  accepts has a law at each attempt budget (`withinLaw_of_lowerable`), so
  `lowerWithin_law` holds for every closed program it accepts, loops included. A
  code with a budgeted finite table has a law at the same budget
  (`RePPL.Choir.Within.withinLaw`).

## v26.10.2

- `observed` takes a properly weighted population for a target and a pure value
  of each lane's state, and gives a properly weighted population for the target
  followed by that value, with the same count, weights and ledger. `observeMove`
  is the same map as a move, so it composes in a chain given to `smc`, as
  `resample` and `extend` do.
- `RePPL.Choir.Sound.Carried` reads the soundness proof's tables and decision
  trees backward: a value that a finite table carries, or a leaf that a grown
  tree ends in, came from one named step of the computation that built it.
  `zero_supported` through `product_supported` give the converse of the empty
  table, a point mass, scaling, a sum, a bind, the partial binds, the accepted
  part of a retry and the extent and shape products. `integrate_supported`
  places a value that an integral carries among its tree's leaves, and
  `bindM_leaves` and `mapM_leaves` trace a leaf of a grown or mapped tree to a
  leaf of the tree before. No theorem there mentions a weight, so a row of
  weight zero counts as carried.
- `RePPL.Choir.BoundedList.Rows` carries the coverage behind the bound on native
  lists from the deterministic evaluator to a module's measure. `rows_covered`
  and `leaves_covered` show that every store the measure carries, at any weight,
  is the erasure of a store that a finished tagged run ends in. They cover a
  list built after a categorical draw, inside a code case, a `vmap` lane or a
  loop's attempt, and under a uniform draw.
- `buildPlan` and `buildable` in `RePPL.Ch.Semantics.Build` read a list fold
  whose step is two literal abstractions. The plan asks for the step's body, the
  initial value and the list, and the fold is buildable when those three are and
  the element type is first-order. A fold with any other step stays a hole.
  `ValueMeasurable.listFold_lam` supplies the fold's evidence.
- The integrator of `RePPL.Ch.HigherOrder.Integration` accepts a bind whose body
  is the categorical code beneath its weights, and gives that body one
  expectation block. It refused every such program at the decoder's tensor
  nodes. The weights may come from any accepted code. `bodyCode` translates a
  bind's body, `beneath_law` gives that body's law at the weights, and
  `interpret_ret_bind` in `RePPL.Distributions.Categorical.Law` is no longer
  private.
- `RePPL.Choir.BoundedList.Open` defines `Opened`: a block the checker accepted,
  entered from a store whose later levels are unbound. It holds for the arm of a
  code case, a lane of a `vmap`, a loop's attempt and the rest of a block after
  a uniform draw. `module_rows` and `module_rows_at` read every value a module's
  measure carries off a finished tagged run of its entry block. `Returned`
  states what the caller of a returned function is owed, the body of the closure
  the entry block made, and `applied_entered` and `applied_rows` conclude it at
  any argument within the declared bound.
- `toReal` accepts naturals, so a countable superposition can place uniform unit
  blocks along the nonnegative real line.
- The README's How it works section opens with a figure of RePPL's design: the
  model and the request a user writes, the compiler program that builds an
  answer, the program and the proof the answer holds, and the program's lowering
  to native code. The prose beside it says what a user trusts and for which
  programs the lowering is proved correct. A second figure draws an inference
  tactic at a draw as an inference rule. The README's prose uses the paper's
  names: inference tactic, goal, subgoal and proof of correctness.
- The README has a section on the two languages. A figure shows what each
  construct of λCh does to a measure. The prose says what a grade records, that
  a well-typed program has a meaning only when `normalize` sees a finite,
  nonzero mass and recursion meets stated conditions, and how λAg holds λCh
  syntax as an intrinsically typed family. Two more figures draw a recursive
  program's approximations and the reflection of `flip 0.3`.
- The README's Continuations section computes the measure of a bind as an
  integral on one small program, a Gaussian draw followed by a Gaussian at the
  drawn value, and shows both sides of the equation agree at about 0.24.
- The README states what each step of the example does in the present tense, and
  says what `cut_with?` prints for each goal it opens.
- The README shows Lebesgue measure on the nonnegative reals as a λCh program
  that superposes uniform unit blocks over the naturals, with a figure of its
  partial sums and its infinite mass.
- The README's captions for the masses, continuations, requests, session and
  composition figures describe what the figures now show. The masses caption
  attributes the posterior to the returned weight, the continuations caption
  names the three forms in which K's mass enters a draw's weight, and the
  requests caption states the positive particle count.
- The README cites the prior work it relies on at first use, and its References
  list the 22 works, grouped as languages and semantics, inference, and
  verification.
- `RePPL.Examples.PitmanYor.Exchange` proves that the sequential Pitman–Yor seat
  factors of a valid seating multiply to Pitman's partition probability, the
  EPPF, at any admissible parameters (`seating_mass_eq_eppf`). Renumbering
  labels in first-use order (`canon`) or permuting a seating keeps its EPPF
  (`eppf_canon`, `eppf_permute`), and `seatWeights_factor` shows that the seat
  draw's weights are those factors at θ = 1 and d = 1/2.
- The SMC inference tactics read the law of each program they move from the
  answers they are given, so callers prove less and several signatures change.
  Without a refresh, `prefixSMC` asks for no interpretation of the initial
  program or of a step, so a step family with no code to read now filters.
  `rejuvenate` takes no premise about its target, `extend` none about its step,
  and `observed` no longer asks for a proof that its target has a law.
  `resample` and `extend` ask that a bare target has a law, as a
  `RePPL.Ch.HigherOrder.FirstOrderInterpretation`, and a caller that holds an
  interpretation passes `FirstOrderInterpretation.ofInterpretation` of it. A
  refresh comes with the interpretations its kernels ask for, as a
  `PrefixRefreshWith`, which `PrefixRefreshWith.ofSteps` builds from the ones
  `derive` supplies. `moveOf`, `propagate`, `lawPair_holds_of` and `prefixMove`
  take first-order interpretations in place of their former premises,
  `rejuvenate_facts` takes the invariant answer alone and returns the target's
  interpretation with the facts, and `LaneStageFacts`, `stageCode_law`,
  `stageLane_law` and `propagate_facts` state their two targets as measures at
  each parameter. Exhibits and ledgers are unchanged.
- `RePPL.Ch.HigherOrder.FirstOrderInterpretation` reads a first-order program's
  kernel at a bind whose parts have any grades: `kernel_bind_apply` binds the
  source's kernel through the body's at the same environment, and `kernel_bind`
  states it at the interpretation built from the parts. `kernel_ret_apply`,
  `kernel_lift_apply` and `kernel_map_apply` read a return, a lift and a map,
  and `kernel_bind_ret` reads a bind into the return of a pure value as the
  source's kernel pushed forward along that value.
  `RePPL.Ch.HigherOrder.toAtomic_interpret`, which carries a pure value's
  quasi-Borel meaning to its raw evaluation, is public. In
  `RePPL.Ag.Continuous`, `law_view` reads a law answer's request at its own
  source's first-order kernel with no interpretation, `law_meaning` gives the
  evidence that the source has a law, and `law_view_of` builds an answer from a
  request at that kernel.
- `RePPL.Distributions.Prelude.categorical` is a registered call. Printed code
  keeps its spelling, `categorical_law` gives its law at any weights with no
  premise about its support, and `derive` and the ADEV plan read its density and
  score from registered entries (`categoricalSubstCall` and
  `RePPL.Distributions.Categorical.ADEV.categoricalCall`). A derivative still
  asks for positive total weight and stable support. In
  `RePPL.Distributions.Categorical`, `categorical_zero` shows that the
  categorical law gives a lane of zero weight no mass, `code_support` that at
  positive total weight a categorical call is concentrated on its lanes of
  nonzero weight, so a continuation need be given only at those lanes, and
  `lift_support` the same for a lifted call followed by a body, through
  `RePPL.Ch.HigherOrder.concentrated_lift_bind`.
- `RePPL.Examples.PitmanYor.seatDraw_reads` gives the finite evaluator's table
  of the Pitman–Yor seat draw at every lane count and every seating
  (`laneShares`): each lane at its clamped share of the total, lanes of zero
  weight kept, and every lane at the reciprocal count when the total is zero.
  `RePPL.Ch.Finite.foldCert_of_steps` certifies a fold from a certificate at
  each step, and `table?_bind_congr` carries equal tables through a bind.
- Every state the cached Pitman–Yor filter's chain reaches from the empty start
  is a valid seating, with one label per observation and a cache keyed by those
  labels in first-use order (`RePPL.Examples.PitmanYor.chain_reached`, through
  `reached_of` over any memo chain on seatings). `seatWeights_zero` and
  `seatWeights_valid` show that lane zero has nonzero weight at a valid seating
  and that a lane of nonzero weight keeps the seating valid.
  `RePPL.Ch.HigherOrder.chainCode_concentrated` and
  `MemoChain.targetStep_concentrated` prove a property of the states any cached
  memo chain reaches from its start and one step, where a step may assume only
  the choices its choice law is concentrated on.
- A typed native program can take a list argument and answer a list.
  `Written.of` accepts an optional `ListUse`: a `ListPolicy`, which is a list
  capacity and an optional input bound, and optional checker fuel. Under a
  policy it obtains bytes only through `BoundedList.admitLists`, at the fuel
  given or `BoundedList.listFuel`, so they exist only for a module the list
  checker accepted. `admitted_bounded` and `admitted_rows` state, of that
  module's semantics in Lean, that no list in its tagged run at an argument
  within the input bound, and none in any row of its measure when it is closed,
  is longer than the capacity. A call refuses an argument longer than the input
  bound before it stores anything.
- A module whose list policy does not cover it is refused before the native
  compiler, as `Program.Refusal.lists` with a `ListRefusal`: it holds a list and
  declares no capacity, it takes an argument or answers a function and declares
  no input bound, its capacity is at or past 2^63, its input bound is past its
  capacity, or a list's element holds a list, a function or a thunk.
  `Program.Refusal.unchecked` reports that no checked bytes were obtained,
  because the checker refused the module or ran out of fuel or the writer
  refused a literal. A larger fuel helps only the checker. A runtime that
  reports another policy than the written one is refused as
  `Program.Refusal.policy`. The runtime's list outcomes are 43 to 52, named in
  `RePPL.Church.Outcome`.
- Inside a native program, records and tensors can hold lists, and `listView`
  takes a list apart into its head and tail. An answer can hold a list, also
  inside a product or a sum: its record keeps the list's length and live
  elements and zeros every unused word. A program with a guarded loop cannot
  answer a list, and a tensor that holds a list cannot be an argument or an
  answer of a typed program.
- The runtime's capacity reports the limits its list check runs under:
  `listSummaries`, `listBindings`, `listLayouts`, `listPaths`, `listWork` and
  `listValues`, with `listBytes`, the bytes declared for them. The check gives
  back a fold step's bindings when it can rule out that a closure made in the
  step reaches the accumulator. Summary nodes and checking work still count
  against their own limits.
- List support changes some native interfaces. `RePPL.Church.needsHandle`
  returns a `Needs` record of `answerLanes`, `workspaceBytes`, `listCapacity`
  and `listInputBound`, where it returned a pair, and an absent bound differs
  from a bound of zero. `RePPL.Ch.Ty.encode` takes an atom table and an optional
  list policy and returns `Except String Words`, and `decode` takes a list
  policy too. `Ty.toBytes` and `RePPL.Church.Tensor.ofFn` ask for proof that the
  type holds no list, which `decide` supplies by default.
  `RePPL.Choir.Module.admit` takes an optional list policy and reports
  `Admission.bound` or `Admission.lists`.
- `RePPL.Distributions.Prelude.categorical` lowers to one Choir `categorical`
  operation that reads its weights at run time, in place of the call's uniform
  draw and scan. A decoder other than the library's keeps its ordinary lowering.
- `RePPL.Examples.PitmanYor.Seating` identifies the law of the categorical
  seating program `categoricalSeating n r` at every horizon `r` up to its
  capacity `n`: any interpretation's law is the finite table `seatingTable n r`
  (`categoricalSeating_law`). A valid seating of `r` items has its EPPF at θ = 1
  and d = 1/2 as its mass, and every other list has mass zero
  (`seatingTable_mass`, `categoricalSeating_singleton`). The masses sum to one
  (`seatingTable_total`), and renumbering labels in first-use order leaves the
  table unchanged (`seatingTable_canon`).
- `RePPL.Examples.PitmanYor.Deletion` shows that the seating law is consistent:
  deleting any item from a seating of `n + 1` items and renumbering labels in
  first-use order gives the seating law of `n` items, down to one item
  (`seatingTable_delete`, and `partitionLaw_delete` for the measurable partition
  law `partitionLaw`). Reordering the items leaves the law unchanged
  (`seatingTable_shuffle`, `partitionLaw_shuffle`), and dropping the last draw
  gives the law one item shorter (`seatingTable_last`).

Earlier releases are described at https://github.com/a-tiny-project/reppl/releases.
