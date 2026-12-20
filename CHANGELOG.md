# RePPL changelog

## v26.12.1

- The HTML paper now links to the LAFI preprint, source code and notebook
  directly below the authors’ affiliations. The library and runtime are unchanged.
- The README goes directly from the introduction and paper links to
  installation and usage.
- The default native library build now fits the memory budget on GitHub’s
  14 GiB macOS runners. Larger debug test builds keep their own reservation.
- On macOS the release build omits debug symbols from the native library
  so it also fits on a 7 GiB runner. Runtime safety checks remain enabled.
- The Lean documentation now explains how inference scripts construct
  samplers and proofs, when to import `RePPLRun`, and what Lean checks
  before confirming a program. The examples describe their inputs and
  which results they establish.

## v26.12.0

- A tensor's constant entries can be written in brackets at a tensor type:
  `[1/2, 3/4]` at `ℝ^[2]`, and `[[1, 2], [3, 4]]` at `ℕ^[2, 2]`. Each entry
  meets its type's bounds, and the result is the literal a Lean function would
  give.
- A numeral ascribed to a Lean `Fin` that can't hold it, such as `(4 : Fin 3)`,
  is refused in Church code instead of wrapping.
- A Church binder named `exp` now shadows the hoisted computation too: `exp e`
  under that binder applies the variable, in a statement and under `fun` or
  `let`.
- The README states what each step of the example does in the present tense, and
  says what `apply_rule?` prints for each goal it opens.
- `Examples.Studies.PitmanYor.Exchange` proves that the sequential Pitman–Yor
  seat factors of a valid seating multiply to Pitman's partition probability,
  the EPPF, at any admissible parameters (`seating_mass_eq_eppf`). Renumbering
  labels in first-use order (`canon`) or permuting a seating keeps its EPPF
  (`eppf_canon`, `eppf_permute`), and `seatWeights_factor` shows that the seat
  draw's weights are those factors at θ = 1 and d = 1/2.
- `Examples.Studies.PitmanYor.Seating` identifies the law of the categorical
  seating program `categoricalSeating n r` at every horizon `r` up to its
  capacity `n`: any interpretation's law is the finite table `seatingTable n r`
  (`categoricalSeating_law`). A valid seating of `r` items has its EPPF at θ = 1
  and d = 1/2 as its mass, and every other list has mass zero
  (`seatingTable_mass`, `categoricalSeating_singleton`). The masses sum to one
  (`seatingTable_total`), and renumbering labels in first-use order leaves the
  table unchanged (`seatingTable_canon`).
- `Examples.Studies.PitmanYor.Deletion` shows that the seating law is
  consistent: deleting any item from a seating of `n + 1` items and renumbering
  labels in first-use order gives the seating law of `n` items, down to one item
  (`seatingTable_delete`, and `partitionLaw_delete` for the measurable partition
  law `partitionLaw`). Reordering the items leaves the law unchanged
  (`seatingTable_shuffle`, `partitionLaw_shuffle`), and dropping the last draw
  gives the law one item shorter (`seatingTable_last`).
- `apply_rule?` lists the template lines of each goal it opens beneath that
  goal's trace, as `derive?` does at its root: each template the goal left a
  parameter open for, and each goal that determined more than one template, with
  the one applied.
- A template is keyed by the request its answer asks, read through every
  `Request.pullback` and `qualify` around it, so `derive` tries it only at goals
  asking that request. `@[template r]` registers a template at a named rank
  `r : PolicyRank` of its request's category, and the library's templates take
  named ranks at their former priorities. `@[explicit_cut]` keeps a template,
  such as `stayInvariant`, to `apply_rule`.
- `derive` keeps a template only when its premises leave no open goal. A
  template that leaves a proposition is undone and its open premise reported,
  and a lower-ranked template that closes answers instead; `apply_rule` takes a
  template with its premises open.
- `RePPL.Probability.Analysis.PAP.Trace` certifies a
  kernel between Euclidean components as a countable sum of trace pieces: each
  piece has a return map that is PAP jointly in the environment and the trace,
  and a weight that need only be measurable. Certificates are closed under
  return, draw, score, countable sums, substitution, bind, case splits on a
  c-analytic guard, normalization and sums of strata. A sum-valued output is
  certified one component at a time. `RePPL.Probability.Analysis.PAP.Jump` shows that
  a map with upward jumps dense in an interval has no PAP representation.
  `Tests.Ch.Carrier.TraceInvariant` certifies a recursive call at a drawn
  argument, two counted calls, a normalize whose normalizer is not PAP, and a
  bind from a sum-valued source whose payload dimension changes with the tag.
- `derive` answers a call's domain from registered law-side safety evidence for
  the callee, moved through the call's substitution, before reflecting the
  callee's code. A call inside a larger program is reached by splitting the
  program at its nodes and unfolding named programs down to the call.
  `RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian_safe` supplies the
  polar Gaussian's safety. The recorded domain check for `Family.gaussian (0,
  1)` took about 185,000 heartbeats where it took about 46 million, and the
  chain and field head of `Tests.Distributions.GaussianVector.Network` took
  about 490,000 and 310,000 where they took about 121 and 89 million. A program
  that calls no registered block is reflected.
- `apply_rule T (hole := v)` fills a hole by name. An inference tactic named at
  a hole that asks a request runs as a nested `apply_rule` at that hole's goal,
  with named arguments of its own, so a tree of holes is written in one call, as
  in `apply_rule weightedBind (next := exactBlock)`. A value named at an
  optional hole fills it. A name the goal has no hole for is refused with a
  table of the holes it left open, each with its kind and type, and so are a
  hole named twice and an inference tactic given a positional argument.
  `apply_rule?` prints each nested cut under the hole it filled. A named value
  is never replaced by the hole's default, and a hole both named and claimed by
  a `case` arm is refused. A goal whose type mentions another goal of the call
  waits until that goal is filled. Once an arm fills it, the waiting goal is
  derived; before, it stayed open after the arm.
- `apply_rule` refuses a hole still open after the named values, the defaults,
  `derive` and any `case` arms. The error gives the hole's type, why `derive`
  did not answer it, and the call that fills it, as in "Fill it:
  `apply_rule importanceAgainst (proposal := …)`". `apply_rule?` leaves such
  holes open as before, and ends with a `Try this:` suggestion of the call in
  named form: a plain `apply_rule` when no hole stays open, and `apply_rule?`
  otherwise. An arm's names for its goal's hypotheses, `case tag x`, become
  `rename_i x`. A tactic block named for a hole, `(hole := by …)`, runs at the
  hole's goal after `derive`, as a `case` arm for it would, and a goal the block
  leaves open is refused under the hole's name. At a parameter that other goals
  depend on, the block is a term, filled first. A named optional hole is never
  taken as `none`: a value that leaves it open is refused.
- `import RePPL` brings the library alone. Import `Examples` for the examples
  and build them with `lake build RePPLExamples`. The import check refuses an
  example or test reached by the library root.
- With `set_option reppl.derive.production true`, `derive` and `apply_rule`
  refuse an answer whose record names a rule, template or proof declared in an
  example or a test, and name the first such declaration. A kept interpretation
  that `derive` tagged and `Tests.Fresh` declares passes. A template is read at
  the head constant of its term. The import boundary check refuses a library
  rule that names an example or a test.
- Under `reppl.derive.production`, an `apply_rule` template must be an
  identifier naming a global constant, and that constant is the one applied. A
  wrapped term, an `@` form, a local and a projection of a local are refused
  before they are elaborated. The three memo delivery rules that `derive`
  applies by name are now classified as rules, subject to the record's existing
  filters: a pinned request records the one that fired, and a request through a
  copy declared in a test is refused.
- Reverse-mode gradients have their carriers: `Fiber ty value` is the type of a
  tangent and of a covector at a parameter value, with a bilinear `pairing`, a
  Church encoding in `fiberTy ty` and a measurable space. A parameter built from
  reals is its own fiber type, so a covector has the parameter's shape.
- A tensor of reals is a Euclidean parameter, so the directional fold serves it
  lane by lane under its existing premises. Euclidean parameters have
  coordinates: inverse measurable maps to finite vectors, a line's coordinates
  are a line, a ball of valid coordinates gives a directional neighbourhood, and
  the pairing of a covector with a tangent is the sum of their coordinate
  products. A covector over the identity or positive encoding has the
  direction's type and pairs with an encoded direction as its coordinates do.
- A program may pass a Lean argument built by a function with a default argument
  after its explicit ones, such as a literal constructor whose bound an
  `autoParam` proves. `ch def` refused such a call because a rejected callee
  probe left the default's tactic pending over unbound parameters.
- The template simplifier's soundness is stated on laws: `spineWith_lawSound`
  preserves safety and the program's law under substitution, and
  `spineAfter_lawSound` gives the simplified program the source's law. At a
  recursive call the simplifier substitutes, using the substitution theorem.
- The density estimates of binds state their codes' means at first-order
  readings: `jointDensity_kernel_mean`, `collapsedEstimate_kernel_mean` and
  `blockWeight_kernel_mean` hold for `jointDensityCode`,
  `Code.collapsedEstimate` and `Code.blockWeight` and the codes they run. The
  collapsed estimate and block weight build readings through
  `collapsedEstimateFirstOrder` and `blockWeightFirstOrder`.
- The SMC step's rewrites are stated on laws. `bind_assoc_lawRefines` and
  `bind_return_lawRefines` live in `RePPL.Ch.Meaning.Rewrite`.
  `ret_bind_subst_lawRefines`, `smcStepCode_unit_lawRefines`,
  `smcStepCode_value_lawRefines`, `propagate_lawRefines`,
  `importance_lawRefines` and `rejuvenate_lawRefines` live in
  `RePPL.Inference.Estimation.Step`. They ask no first-order carriers of the
  context, so they hold over a sampler that forces a thunk. `id_cons_eq_single`
  identifies the identity extended by a value with the substitution that
  replaces the newest variable.
- The HMC, PMMH and SMCP3 rewrites are also stated on laws:
  `Code.involutiveHMC_lawRefines`, `Code.hmcStep_lawRefines` and
  `Code.hmcStep_lawJoins`, which ask only that the trajectory be interpretable;
  `Code.pmmhPureProduct_lawRefines`, `Code.pmmhHastings_lawRefines` and
  `Code.pmmhHastings_lawJoins`, which inline returned densities through
  `ret_bind_subst_lawRefines`; and `smcp3_lawRefines`. None asks first-order
  carriers of the context.
- `RePPL.Ch.Surface.Numeral` reads numeric spellings at the expected Church
  type, checks their bounds at elaboration, and refuses a value outside its
  domain.
- The Metropolis–Hastings step and the pseudo-marginal pair proposal and step
  are now also stated for any first-order reading of the programs involved,
  without asking for a kernel-semantics derivation of the delivered program.
  `mhStep_delivers`, `pseudoMarginalProposal_delivers` and
  `pseudoMarginalStep_delivers` read them as Probability's `mhKernel`,
  `extendedProposal` and `pseudoMarginalKernel` at the sections of the readings'
  kernels, and `mhStepFirstOrder`, `pseudoMarginalProposalFirstOrder` and
  `pseudoMarginalStepFirstOrder` build the readings from their parts' readings.
- The weighted sampler's pair, weighted bind and map, and exact-block contracts
  are stated at first-order law readings. `weightedProgram_delivers`,
  `weightedBind_delivers` and `weightedMap_delivers` read the delivered
  programs. `weightedBind_properlyWeighted_at` and
  `weightedMap_properlyWeighted_at` carry proper weighting, and
  `weightedProgramFirstOrder`, `weightedBindFirstOrder` and
  `weightedMapFirstOrder` build readings from their parts.
  `weightedSampleLaw_unitWeight_iff` relates unit weighting to the sampling law.
- The exact block's body, the keep-block sampler, the squared-score program, and
  the pseudo-marginal template's estimator, extended draw, weighted draw and
  reference are now also stated for any first-order reading of the programs
  involved, without asking for a kernel-semantics derivation of the delivered
  program. `blockCode_delivers`, `keepBlockSampler_delivers`,
  `momentCode_delivers`, `pmmhEstimator_delivers`, `pmmhExtendedDraw_delivers`,
  `pmmhExtendedModel_delivers` and `pmmhReferenceOf_apply` read them, and
  `blockCodeFirstOrder`, `keepBlockSamplerFirstOrder`, `momentCodeFirstOrder`,
  `pmmhEstimatorFirstOrder`, `pmmhExtendedDrawFirstOrder` and
  `pmmhExtendedModelFirstOrder` build the readings from their parts' readings.
- `ch def` takes indices before its parameters. `over Γ` names an outer context
  the parameters extend, braces take type variables, shape numbers and shapes,
  as in `{n : Nat}`, and brackets take `NeZero` evidence about them. The
  declaration is a Lean family, one program per index value, and the header
  guarantees no weakening, parametricity or uniformity across instances. A
  section variable in a declaration's type is refused as a hidden index. One
  read only in the body is a host literal when its type is a literal carrier or
  a structure of them with no proof field, and each read is a literal's data or
  passed whole to a declaration that reads it the same way.
- A call of a `ch def` family fixes its indices from its arguments' types or by
  name, `f (n := 3)`, and refuses an index that nothing fixes, naming it. A
  family `over Γ` is called in the caller's whole context, with any value as an
  argument, and one instantiated at a literal context is called as a closed
  program with an argument for every entry.
- The marginal and product density estimates state their codes' means at
  first-order readings: `marginalEstimate_kernel_mean` and
  `productEstimate_kernel_mean` hold for `Code.marginalEstimate` and
  `Code.productEstimate` and the codes they run, with readings built by
  `marginalEstimateFirstOrder` and `productEstimateFirstOrder`.
- The particle marginal Metropolis–Hastings proposal and step are now also
  stated for any first-order reading of the programs involved, without asking
  for a kernel-semantics derivation of the delivered program.
  `pmmhProposal_delivers` and `pmmhStep_delivers` read them as Probability's
  `extendedProposal` and `pseudoMarginalKernel` at the sections of the readings'
  kernels, and `pmmhProposalFirstOrder` and `pmmhStepFirstOrder` build the
  readings from their parts' readings.
- Sampler presentations of `lift`, `vmap`, delivered nodes and bind joints are
  stated at first-order readings. `sampleLift_presents_kernel`,
  `sampleVmap_presents_kernel`, `SampleNode.delivered_presents_kernel` and
  `presentation_bind_kernel` read those presentations. `liftToFirstOrder` and
  `laneSamplerFirstOrder` build the lift and tensor readings.
- Pseudo-marginal convergence is stated at first-order readings of the chain's
  programs. `ChurchChain.denoteKernel` denotes a Church chain from readings of
  its initial and step programs, and `pseudoMarginal_converges_kernel` concludes
  presented invariant convergence from `ApproachesTarget` at the readings'
  kernels. `pseudoMarginal_converges_delivers` states it at the step reading
  built by `pseudoMarginalStepFirstOrder`.
- The SMC step, lane program and composed steps state their laws at first-order
  readings: `smcStepCode_kernel_reading`, `smcStepCode_reading_apply` and
  `smcStepCode_reading_mean` hold for `smcStepCode` at the reading built by
  `smcStepCodeFirstOrder`, `lane_marginals_reading` holds for a lane program at
  `laneProgramFirstOrder`, and `then_kernel` holds for `thenProgram` at
  `thenFirstOrder`.
- Gaussian elimination has a Gaussian family: `Gaussian.Family.family` guesses
  normal and network draws and Gaussian scores by head, reads a draw whose mean
  is an affine read of the latent as a row or a block and a score as an
  observation, and says why it refuses the rest. `affineSplit?` splits an affine
  real into an offset and coefficients. A list read whose empty branch is the
  literal `0` is now read, as the inline match is.
- The recording reader `affineRecorded` reads as `affine?` does and names the
  draws a refused step read. It answers `a` exactly when `affine?` does
  (`affineRecorded_read`), names only marks the value reads
  (`affineRecorded_domain`), and a blocked call names some draw
  (`affineRecorded_blocked`). `readDraw_row_law` and `readDraw_block_law` state
  a draw's law through the statistic read by the Gaussian family.
- The recording read meters its work: `affineMetered` returns the answer with a
  `Meter` of support lookups, summary visits, appends, copies, emission
  attempts, table comparisons and type nodes, a stop included.
- Interning a leaf compares row numbers before types. A type built by pairing a
  value with itself has twice the nodes at each pairing, and a scan no longer
  compares it against rows that mention other rows. `Row.same_sound` and
  `intern_spec` are unchanged.
- The Gaussian family reads a scale, variance or value seen that reads the
  latent but has a row as that row: `rowParameter?` keeps a parameter that reads
  no latent, else reads it with the affine reader (`Affine.rowRead?`,
  `rowRead_eval`). The first of a pair whose second reads the latent is read,
  and so is a product of it with zero. The recording read `rowRecorded` answers
  exactly when `rowRead?` does (`rowRecorded_read`), names only marks the value
  reads (`rowRecorded_domain`); with no row it consumes the parameter as the
  affine recording read consumes a refused step. A block's rows still must read
  no latent. The meter charges the types compared inside a leaf's term.
- `rowParameter?_some` states when a Gaussian row parameter is read, and
  `rowParameter?_eval` states the value that read denotes.
- `RePPL.Inference.Elimination.Search` guesses which latents a family can
  eliminate. `attemptWith` walks a program against a family round after round. A
  round that records draws reads again with the kept set grown by their closure
  over the edges. A clean round that eliminates something supplies a `Derived`.
  Where the site equations it guessed hold (`Derived.needs`: each recognised
  draw and score is its callee at the arguments the search read), the residual
  has the program's law, by `Derived.sound` through `Witness.sound_initial`.
  With its default `keptReads := true`, the attempt returns its answer or stop,
  its rounds and the work left. The walk spends one unit of its budget per type
  node when it decides purity and first-order carriers: `totalWithin`,
  `firstOrderWithin`, `admittedWithin` and `allPureWithin` run those decisions
  with the remaining budget as fuel, stop when it runs out, and return the
  verdict of `Ty.total`, `firstOrder?`, `Phrase.admitted` or `allPure` when they
  finish.
- `RePPL.Ch.Described.TypeTable` stores each distinct type node once, with its
  children as earlier ids, and caches `Ty.total`, `Key.infer` and `firstOrder?`
  at each node when the node is interned. In a well-formed table, two references
  denote equal types exactly when their ids are equal (`TyRef.ty_eq_iff`), and
  each cached bit equals the old decision on the decoded type (`TyRef.total_eq`,
  `TyRef.key_eq`, `TyRef.isFirstOrder_eq`). The pair family `τ × τ` nested `h`
  deep takes `h + 1` interns. `intern` takes a type given as a tree, at its
  expanded size, and `importTable` moves another table's references at one
  intern per node. The hash is an instance argument, and the laws hold for every
  hash. No existing statement changed.
- `RePPL.Ch.Described` describes a phrase over a type table: at each node, refs
  for the node's type indices, its binder types among them, and the node's
  `admitted` bit, so a consumer reads a binder's type or a subphrase's bit
  without a walk. The builders compute each bit from the node's refs and
  children in constant time. `Described.ofCert` rebuilds a description from an
  emitted node array, the ids of the phrase's indices and the certificate
  `refs.map (TyNodes.decode nodes) = p.indices`, and `rename`, `weaken`,
  `ofDropHead` and `subst` follow the phrase operations at one step per node. No
  existing statement changed.
- A template's carriers (`⌊τ⌋`, `carrier% τ`, and the carriers the `template`
  command builds) are built once per distinct subterm of the type, so a type
  that repeats a child gets one shared carrier for it. The carrier of `ℝ` paired
  with itself 24 times now elaborates in under a millisecond and the kernel
  checks it in 0.13 ms; before, 14 levels took 10.6 s and 16 ran out of
  heartbeats. No statement changed.
- A return of a pure value, a score of a pure weight and the Uniform primitive
  have first-order readings built from interpretability alone:
  `FirstOrderInterpretation.ret`, `score` and `uniform`. Each leaf of the
  sampler's joint presentation presents itself through that reading
  (`SampleNode.ret_presents_kernel`, `uniform_presents_kernel`,
  `score_presents_kernel`). `KernelRefines` states a rewrite at every
  first-order reading, and `LawRefines.kernelRefines` derives it from a
  refinement on laws.
- `@[described]` on a closed program, such as a `ch def`, adds
  `<name>.described`: the program's description over a table of its own distinct
  types, built by `Described.ofCert` from the node array, the ids of the
  program's type indices and a certificate the kernel checks once, when the
  sidecar is declared. On the pair family to depth 24 the sidecar costs 126 ms
  of kernel time and 96 ms of elaboration, and its kernel time grows with the
  program's distinct size, not its expanded size. A declaration without the
  attribute is built as before.
- `@[described]` on a noncomputable program declares its sidecar noncomputable
  instead of failing in the compiler. The kernel still checks the sidecar.
- Delivered samplers, steps and estimators carry first-order law readings. A
  sampler node presents a program at a reading of its joint
  (`SampleNode.Presents`), `churchEstimatorFamily` realizes its draws through a
  reading, and `ChurchDensityEstimateAnswer.meaning` returns one.
  `smcStepCode_law`, `smcStepLane_law` and `smcStepSampler` use `KernelRefines`,
  and law rewrites supply it through `LawRefines.kernelRefines`.
  `weightedBind_properlyWeighted_at` and `weightedMap_properlyWeighted_at` state
  proper weighting at the readings built from the parts.
- A family states its reads pure: `Family.readDraw_pure`, `readScore_pure` and
  `affine_pure` give a pure draw read, observation, or coefficients and offset
  from a pure statistic and pure arguments or real. The Gaussian family proves
  them (`readDraw_pure`, `readScore_pure`, `affineSplit?_pure`), from the affine
  reader's pure answers and `Affine.rowRead_pure`, a row read at a total type.
  `DrawRead.IsPure` moved from `Classify` to `Family` unchanged. No existing
  statement changed.
- `attemptDescribed` walks a program described over a type table. Each purity
  and first-order decision reads one stored bit, spends no budget and counts as
  a lookup (`Counts.lookups`). By the arms' structure there are at most four
  lookups to a unit of work, as measured on 143 runs; no test pins the bound.
  Where the fuelled decision finishes, the bit is its verdict. A family read
  needs no decision, since the family states its reads pure. The arguments of a
  call the family recognizes are not the program's subterms, so they are decided
  by walking their types as before. `describe` describes a program built without
  a table at its types' expanded size, before the walk and outside its budget.
  `attemptWith` remains available.
- `church_adequacy_reading` states forward adequacy from a first-order reading:
  in `GraphFragment`, including recursive code, the reading's kernel at an input
  is an output of `Eval`. `church_adequacy_reading_unique` and
  `church_adequacy_reading_iff` give uniqueness and the exact outputs.
- `RePPL.Inference.Core.Decompose.Descriptor` reads a request into its formers
  and base request through readings registered with `@[decompose_reading]`.
  `RePPL.Inference.Core.Decompose.Registry` keeps cells keyed by construct and
  request, with registered rules, counterexamples to a named builder, and rules
  waiting for a law-side statement. Mass is the integral request at the constant
  one.
- `exactBlock` and `exactBlock_moment` no longer ask for a separate
  interpretation of the block. They read the block's law from the mass answer
  (`law_meaning`), so a block needs only its mass and its normalized sampler.
  `apply_rule exactBlock` opens no `interpreted` hole, and the contract is still
  `normalized_properlyWeighted` at every parameter.
- The `importance` template, `importanceStep` and `importanceStepAt` no longer
  ask for an interpretation of the model: its law is read from the density
  answer. The proposal's interpretation stays, because the density's reference
  names its kernel. `reciprocalImportance` and `reciprocalImportance_facts` take
  no interpretations and state their support obligation at the two answers'
  targets. `density_support` concludes it at the density's target and the
  proposal's law. `condition_support` takes the likelihood's purity and the two
  answers alone, and reads the scored law at the law side
  (`kernel_condition_apply`).
- A `ch def` writes a categorical draw as `categorical w`, with the lane count
  read from the weights' type `ℝ≥0^[n]`. It elaborates to the library call
  `Distributions.Categorical.Code.code n w`, which draws one uniform, and prints
  back as `categorical w`. The examples, the traces, ExactIndexBlock,
  FiniteBlock and the Pitman–Yor seating now draw through that call, so their
  laws come from `Categorical.Call.call_law`. The SMC ancestor and uniform-lane
  draws, Selection's draw by weight, and PClean's alphabet test still use the
  primitive: the call's size grows with the lane count, and at a variable count
  it does not reduce.
- An absent decomposition cell names the default builder its counterexample
  refutes: `@[decompose_absent c k (builder := b)]`. The cell says that builder
  fails, not that no law exists. Another builder may answer the cell.
- Retry laws are stated on the law side through the attempt's kernel, with no
  syntactic admission requirement. The kernel is the geometric sum over
  rejection counts and the supremum of bounded retries. It equals its one-step
  unrolling, `retryUnfold`, and lies below every kernel that dominates one
  unrolling of itself. Each positive budget conditioned on success carries the
  retry law, and a budget loses exactly its exhaustion mass times the retry
  answer. At positive acceptance,
  `FirstOrderInterpretation.kernel_retry_normalize` gives the attempt's
  normalized accepted law at that environment. The promoted reading carries its
  safety premise separately. Zero acceptance leaves the mathematical retry law
  zero there.
- The symbolic row compiler states its tables as laws at every quasi-Borel
  environment of the block's context, including functions and thunks.
  `RePPL.Inference.Exact.Rows.Table.LawRows` says the source is safe and its law
  is the sum of the rows' weighted point masses. `LawRows.kernel_eq` reads that
  law as the table's measure at first-order inputs. The row certificates in
  `RePPL.Inference.Exact.Rows.Certificate` retain those laws. A bind whose
  intermediate is a function, a context holding a thunk, and a draw choosing
  between two context functions can carry their laws.
- Gamma's standard sampler reads its law on the law side. `standard_kernel`
  gives the Gamma law at rate one, for shapes of at least one, at a reading of
  the unbudgeted Cheng loop. `attempt_safe` and `standard_safe` establish safety
  of the attempt and loop, and `gamma_safe` follows through the sampler's calls.
- `exponential_call_law` takes a first-order law reading of a call `exponential
  argument` in place of an `Interpretation`, and states that reading's kernel:
  the exponential kernel at the argument's rate. `exponentialCallCertificate`
  takes a first-order reading too.
- The `Interpretation` forms of the estimate and RAVI steps are removed:
  `reciprocalStep`, `pairedStep`, `reciprocalOfWeighted`, `raviForward` and
  `raviReverse` with their `_law` theorems, along with the measurability facts
  only they used (`reciprocalDraw_measurable`, `pairedDraw_measurable`,
  `quotientDraw_measurable`, `raviForwardDraw_measurable` and
  `raviEstimateValue_measurable`). The first-order composites, such as
  `reciprocalStepFirstOrder` with `reciprocalStep_delivers`, state the same
  laws. `unitStep_delivers` states the unit step law.
- One bounded attempt has a law-side reading.
  `FirstOrderInterpretation.boundedAttempt` reads `Code.boundedAttempt proposal
  w M` from the proposal's reading and pure `w` and `M`. Its accepted part is
  the proposal weighted by `w / M` clamped at zero
  (`kernel_boundedAttempt_accepted`), which is the conditioned proposal scaled
  by `1 / M` (`kernel_boundedAttempt_accepted_condition`), and it rejects with
  `1 - Z/M` for evidence `Z` (`kernel_boundedAttempt_rejection`). The premises
  are a positive `M` that dominates `w`, with no lower bound on `w`. The
  attempt's source constructors now live in `RePPL.Ch.Surface.Derived.Retry`,
  and `ValueMeasurable.of_pure` in `RePPL.Ch.Meaning.Measurable.Pure`.
- The finite evaluator's tests state their tables and the normalizability of the
  Gaussian and speaker scores at first-order law readings, and prove that a
  reading exists.
- The polar Normal sampler reads its law on the law side. `Polar.proposalLaw` is
  the unit square pushed to the proposal square, and every reading of the polar
  attempt accepts exactly that law restricted to the disk, with mass at least
  `1/16`. The budgeted polar and Normal family sources condition on success to
  the polar limit and the Normal law at every reading (`sample_normalize_limit`,
  `sample_normalLaw`) and lose at most `(15/16)^n` to exhaustion.
  `Family.gaussian_kernel` gives the unbudgeted loop's Normal law at every
  reading. The delivered `sampling` and `samplingAttempt` answers keep their
  statements and no longer read the kernel interpreter.
- A buildable program has a law on first-order readings.
  `FirstOrderInterpretation.ofBuildable e o p` reads any program whose
  `Buildable p` holds, by `rfl` by default, at every first-order result type,
  including a memo table at a parametric key and result. `Safe.discharge`
  inhabits the law builder's premise from the result's carrier. `buildable` and
  `Buildable` now live in `RePPL.Ch.Meaning.FirstOrder.Buildable`, and
  `FirstOrder.of_isSome` and the `first_order` tactic in
  `RePPL.Ch.Syntax.FirstOrderDecision`.
- A `vmap` and its unrolled chain have one kernel on first-order readings.
  `FirstOrderInterpretation.unrolled` reads `unroll values body initial` from
  the argument's first-order evidence, pure values, a reading of the body and a
  pure initial tensor, and `kernel_unrolled` equates any reading of it with any
  reading of `.vmap values body`, at either grade and for every initial tensor.
  The lane syntax now lives in `RePPL.Ch.Surface.Derived.Unroll` and its carrier
  facts in `RePPL.Ch.Meaning.Measurable.Unroll`; the chain folds with `Fold.seq`
  from `Fold.unit`.
- The involutive step is stated at the reading built from its parts.
  `involutiveStep_kernel` gives its kernel from readings of the auxiliary
  program and its two density codes, and `involutiveStepFirstOrder` builds the
  step's reading. `Gibbs.refreshCoreReading_positive` uses the swap spine's
  equation and law readings of the source and sampler.
- Density derivation reads the source and reference through law-side requests.
  The source's mathematical law and the delivered density program remain
  separate parts of the answer.
- Finite density and ratio answers use exact finite tables and law readings.
  Their certificates keep the table's source law and the reference measure, so
  the density and ratio guarantees concern the requested target.
- The polar, Normal family, Normal moment, loop, bounded rejection and affine
  Uniform tests state their guarantees at law readings of the Church source.
  `Polar.Joint.unitPair_kernel` and `Polar.Proposal.proposal_kernel` are public.
  `Tests.Ch.Meaning.Fix.Loop` checks guarded-loop laws, bounded retries and the
  polar loop.
- The product reductions behind the `vmap` sum and variance laws,
  `GradedKernel.lintegral_product_nnreal_sum`,
  `hasRealIntegral_product_real_sum`, `hasRealIntegral_product_coordinate` and
  `hasRealIntegral_product_pair_mul`, live in
  `RePPL.Ch.Carrier.Kernel.Reduction`.
- The order laws of tensor reduction live in `RePPL.Ch.Carrier.Reduce`,
  including `StrictOfTotal`, `real_order` and `realReduce_sum_eq_listSum`.
- Finite mass and integral answers use the source's law and its exact table.
  They retain the same target, integrand and encoded output in their request and
  realization guarantees.
- A first-order reading's kernel, `FirstOrderInterpretation.kernel`, is
  irreducible, so elaboration keeps it folded and no longer unfolds it into the
  program's denotation when it compares two readings. A retry budget written as
  a literal, such as `64`, now elaborates against a theorem stated at `count +
  1`. Before, that comparison grew roughly with the square of the budget and
  passed the heartbeat limit at sixty-four. `kernel_apply` gives a reading's
  kernel at an input as the law there, and `kernel_ret_apply` gives a returned
  value's. A proof that needs the definition still unfolds it explicitly. Every
  statement is unchanged; the kernel checker sees the same definition, and
  nothing new is computed.
- Pointwise outputs now read recursion through the higher-order least law,
  preserving probability mass at each input, almost-everywhere bind definedness,
  and pointwise normalization. Law adequacy includes recursive sources. The
  closed-body, polar-loop, uniform, memo-table and normalization-boundary
  witnesses retain their existing sources and conclusions.
- Exact-real categorical and finite Boolean samplers certify their emitted
  programs through first-order law readings. The certificates retain their
  decoders, emitted programs, positive-mass premises and refusal cases.
- Gaussian network and elimination laws read the polar sampler through
  `gaussian_kernel_at` at first-order readings. The polar family supplies
  `gaussian_safe`, and the direct Normal sampler supplies `gaussianDirect_safe`.
  `kernel_isProbability` gives probability at a reading. `rejectionStep` and
  `rejection_terminates` take a reading of the polar attempt and retain
  almost-sure termination of the mathematical retry kernel.
- Beta's `betaCallCertificate` and `beta_call_law`, Dirichlet's
  `dirichletCallCertificate` and `dirichlet_call_law`, Gamma's
  `gammaCallCertificate` and `gamma_call_law`, Exponential's
  `exponentialCallCertificate`, and GaussianVector Factor's `factor_call_law`
  take first-order law readings. Their kernels satisfy the same density and
  reconstruction equations, at the same sampler programs, parameter encodings,
  density functions and reference measures. Exponential density derivation uses
  the law certificate directly, with the same delivered density code.
- Discrete count, rational, table and weighted certificates read their laws
  through first-order interpretations. Row and exact samplers, finite answers
  and exact blocks use the same law readings for proper weighting, mass and
  normalization. The exact sampler's second-moment certificate accepts every
  first-order decoder reading, including at mass zero. Hospital, inverse
  graphics and contextual selection keep their original programs, tables,
  weights, posteriors and ledgers.
- Gamma's `gamma_safe` supplies the sampler's law-domain premise, with
  `attempt_lawAccepts` for Cheng's acceptance. `attempt_kernel`,
  `attempt_accepted`, `attempt_lawAccepts`, `standard_kernel`,
  `gamma_kernel_raw` and `gamma_law` retain the sampler, acceptance and Gamma
  distribution guarantees. Scalar Gamma, Beta, Dirichlet and Exponential tests
  read the programs on laws.
- `FiniteTable.sound` and `FiniteTable.region`, the three RSA level laws, and
  the finite meaning witnesses read the program's law at first-order readings,
  retaining the source, table, input, weight and region. Concrete reading
  witnesses use `FirstOrderInterpretation.ofBuildable`.
- First-order source kernels now read the program's quasi-Borel law directly.
  Reflection, continuous plans, weighted composition and inference templates use
  those law readings in place of the separate kernel interpreter. Pointwise
  outputs retain their definedness conditions, including at recursion and
  normalization, and finite memo tables agree with their desugaring at arbitrary
  result types. Source-law proofs remain separate from native execution and
  floating-point accuracy.
- Native scalar Uniform draws consume one xoshiro256++ word and return `(word >>
  11) * 2^-53` on the fixed grid in `[0, 1)`. Per-chain seeding and jumps retain
  their four-word ABI. Seeded values change.
- `decompose_absent` requires a closed typed counterexample: real answers to the
  source parts, the named builder applied to their exhibits, and a proof that
  its output fails the source request at the source's denotation. Ordinary
  refutations and certificates with premises cannot mark a cell absent. The
  first supported frame is `lift`; other constructs report a missing frame.
- Minorization answers retain the realized transition and expose its block
  total-variation rate and convergence. Fixed mixtures retain block bounds, and
  composition accepts one-step certificates. Finite variance and iid MSE answers
  retain the delivered weighted sampler and its moment evidence.
- Runtime table certificates supply exact block mass and sampling.
  `runtimeBlock` shares one prepared table and total, with an explicit fallback
  for empty tables and proper weighting at zero mass.
- A `foldM` whose step holds a guarded loop, such as Cheng's Gamma sampler or
  the polar Gaussian sampler, now lowers to one `church.list_iterate`. Its law
  folds the step's law and spends no attempt budget of its own.
- The expectation jet is derived from the finite signed expectation family.
  `directionalLaw_iff` splits the jet law into the signed integral of the
  identity at every valid parameter and `IsDirectionalLimit`, a relation on the
  jet alone: every line through a valid parameter stays valid near zero, and
  along it the value field extended by zero has the jet's derivative.
  `directionalRequest_eq_qualify` states the jet request as `expectationRequest`
  qualified by `directionalLimit` at the jet's own interface.
  `directionalRequest` and its registry entries are unchanged.
- Native folds carry records and tensors containing bounded lists, preserving
  each list's live elements and the caller's checked capacity.
- `RePPL.Inference.SMC.RunSMC.runFamily` answers a population request with a
  runtime row fold, including empty input. A `RowMove` supplies the executable
  step between the target families before and after each row. Collapsed Gaussian
  helpers receive an observation tensor and a runtime active count, and the
  collapsed weight folds keys around one mass body.
- Native arm64 programs can compile functions past 4,096 operations. Each
  program holds its placement tables once, sized to its largest function, and
  each function's tables fall under a separate allowance, by default 2 MiB of
  the 4 MiB engine region. A function that outgrows the allowance is refused
  with its limit, bytes in use and request. The capacity record appends one word
  for this allowance, and every earlier word keeps its position.
- A bind that draws only finitely many lanes needs no integrability envelope.
  `PointMasses` builds laws from point masses by finite scalings and sums, and
  `BindIntegrable.ofPointMasses` builds a bind's five integrability fields from
  such laws. `CategoricalSupport.of_positive` meets the categorical call's
  support premise where every lane is positive at the origin.
  `Sound.bind_point_point_fibers` estimates a bind from its fibers' means.
- Gradient requests ask for a program whose result is a source's value beside a
  covector. Exact delivery puts all of the program's mass on the value and the
  gradient. Unbiased delivery asks only that the value and the covector's
  coordinates have the right means. `GradientAnswer` and
  `UnbiasedGradientAnswer` anchor the derivative as a full derivative of the
  source's expectation, and `LineUnbiasedGradientAnswer` anchors it along lines,
  as the directional request does. Registered routes turn an exact answer into
  the other two and keep its program. A line-unbiased answer becomes a full one
  once its source's expectation is proved regular, which a program with draws
  needs a hand-written proof for.
- `derive` differentiates the conjugate Gaussian ELBO in its guide's mean, and
  every premise it leaves is closed. `logGaussian` writes the Gaussian log
  density as the logarithm of the formula a density answer delivers.
  `quadratic_interchange` closes the Gaussian summary's interchange, and
  `BindIntegrable.ofGaussianReturn` a returning bind's integrability, for an
  integrand that is a quadratic in the standard draw. `elbo_of_densities` reads
  an ELBO's mean as an integral against a density answer about its guide.
- `expose_generated` reads a bind's generated program off `derive`'s record by
  the kernel's reduction, in `RePPL.Inference.ADEV.Expose`. Every node that
  takes a summary is read as that summary, so its plan is never unfolded.
- `derive` differentiates a two-lane Gaussian mixture's ELBO in its categorical
  guide's log odds through the categorical score summary, and both premises it
  leaves are closed.
- `derive` differentiates the conjugate Gaussian ELBO in its guide's mean and
  log variance together, and every premise it leaves is closed.
- A Staged family draws one latent sample per parameter and delivers a primal
  estimate and a covector on it, and its estimates hold in every direction on
  that one law. The transpose route pushes the latent law forward to the primal
  and the covector, and the result is an unbiased gradient delivery whose
  measurability follows from the estimates. A random-sign estimator whose
  tangent is `v ± v²` has no Staged family.
- `Staging` certifies that a generated ADEV program's law at every direction is
  one latent law pushed through a primal readout that ignores the direction and
  a tangent linear in it. `Staging.readout` reads the delivered readouts' joint
  law off that one law. `gaussianStaging` and `categoricalScoreStaging` stage
  the Gaussian draw and the categorical score draw wherever their arguments
  stage, and `Staging.normalize` carries a staging through normalization.
  `Staging.lineEstimates` reads a sound build's line estimates off the latent
  law.
- `RePPL.Ch.Defun` defunctionalizes a program whose closures escape. Each
  escaping lambda or thunk becomes a record of its site's tag and captures, and
  each call becomes a case over the sites of its type. `lawRefines` proves that
  the first-order program has the source's law when the program's context and
  result hold no closure type, and `Answer.ofLawRefines` moves an answer about
  the first-order program to the source with its exhibit. `rematerialize` first
  substitutes small lets that read only the parameters, so a closure that
  captured only such lets becomes a bare tag. The compiler checks a plan of
  records or names why it refuses, as for a closure chain or a memoized
  function. It does not yet emit the first-order program.
- A normalization's mass jet comes from an exact mass answer. The fold asks for
  one obligation, `NormalizeMass`, in place of the mass, the jet, the jet's
  evidence and their relation, and the templates that conclude it are its
  routes, which `derive` tries in priority order. The route
  `NormalizeMass.ofAnswer` takes an exact Church mass answer, the source's
  normalizability and the admissibility of the answer's value.
  `massAnswer_related` relates the dual of such a value to the source's mass
  along every curve the answer's parameters cover. An answer that `derive`
  builds through a route rests on the ledgers of the answers the route consumed.
- `RePPL.Distributions.DiagonalNormal` draws `w ∈ ℝ^D` from `N(μ, diag (exp
  (2ρ)))` at one site, at unconstrained `θ = (μ, ρ)`. Its law is the product of
  the lanes' Normal laws, and the standard vector pushed through `μ + exp ρ ⊙
  ε`. `diagonalNormalCall` is its reparameterization summary, registered at
  `diagonalNormal`. `dominated_interchange` discharges the summary's interchange
  for a loss with a `QuadraticEnvelope`, and
  `BindIntegrable.ofDiagonalNormalReturn` closes a returning bind's
  integrability from the same envelope. Envelopes add, scale and sum over lanes.
  `RePPL.Distributions.BernoulliLogit` bounds softplus's moves by its
  argument's, and reads the logistic log-likelihood as a negated softplus.
  Probability's `IsProduct.hasRealIntegral_coordinate` and
  `IsProduct.hasRealIntegral_listSum` integrate coordinate readings of a product
  law.
- Reverse mode has its linear programs: `Lin` maps fibers over points of a
  recorded tape, every constructor has its transpose as a constructor, and each
  program is adjoint to its transpose and linear in the fiber. A case reads a
  recorded tag with a side fiber, a select reads a recorded boolean, and a fold
  over a recorded list threads a sum-free accumulator and adds up a captured
  cotangent. A cast carries a fiber between the real leaves `ℝ`, `ℝ≥0` and
  `ℝ>0`. Nothing yet builds a `Lin` from a source program.
- A module that imports `RePPL.Inference.Derive` with no `meta` import can set
  `reppl.derive.searchHeartbeats` and run `derive` through template candidates.
  The option is declared in `RePPL.Inference.Core.Tactic.Options`, which
  `RePPL.Inference.Derive` imports as `meta`, so every module that can run
  `derive` registers it. Before, `set_option` refused it there, and a run that
  read it stopped Lean at an assertion of the IR interpreter.
- A Church Staged answer pairs a primal, which takes the parameter alone and
  returns its estimate beside a tape, with a residual linear in the tangent. A
  gradient program whose law is the transpose of a Staged answer's answers the
  source along lines, and exactly when the Staged law is a point mass. A user
  names that route with `apply_rule`, and `derive` answers a Staged goal from
  the registered answers by priority.
- `Examples.Studies.RSA` proves the simplified forms of its level quotients.
  Writing `c` for the utility `exp (3/2 · log (1/2))`, `utility_positive` and
  `utility_square` give `0 < c` and `c · c = 1/8`. `speaker_simplified` gives
  the speaker's `c/(1+c)` and `1/(1+c)` at the state `true`, and
  `pragmatic_simplified` the pragmatic listener's `c/(1+2c)` and `(1+c)/(1+2c)`
  hearing `false`. Each form is an exact term, so an enclosure decides bounds on
  it.
- `ValueStaging.sum` stages the total of staged weights, so the categorical
  score draw stages wherever its weights do. The ELBO guides' draws stage: the
  Gaussian guide `gaussian (θ, τ)` at every fixed variance `τ`, with every
  draw's tangent the direction, and the categorical guide at the weights
  `(1, exp θ)`, whose drawn lane's weight carries the lane's score.
- `Examples.Studies.ELBO.Logistic` states the ELBO of a Bayesian logistic
  regression with a mean-field diagonal Normal guide, at every dimension, point
  count and data set. The program returns the objective with the guide's entropy
  in closed form, and `elbo_value` states that its mean is the ELBO written with
  Probability's Gaussian log densities. `derive` answers its directional
  request, and one envelope closes the two premises it leaves.
  `QuadraticEnvelope` gains `scaleRight`, `constant`, `negate`, `minus`,
  `lipschitz`, `lane` and `logScale`.
- `RePPL.Distributions.DiagonalNormal.Split` stages a `diagonalNormal` call
  wherever its argument stages: the latent is the draw at the primal parameters,
  and lane `d`'s tangent `dμ_d + (w_d − μ_d) dρ_d` is linear in the parameters'
  tangent.
- `RePPL.Inference.Derived.Budget` reads Probability's fixed-budget theorem
  through RePPL's requests about the normalized target: no builder making a
  fixed number of calls satisfies the weighted sampler request, the population
  request, the unbiased density request against counting measure, or the
  directional request whose real family has the normalized mass as its mean.
- A linear program writes itself as pure Church code over its input fiber's code
  and the tape, where a composition binds its intermediate once, and that code
  evaluates to the program's map at every encoded fiber. A zero the program
  builds at a sum takes its tag from a recorded read. The code carries
  `ValueEvidence` on a first-order tape, so the map is measurable in the tape.
- `reppl.derive.candidateHeartbeats` is registered in
  `RePPL.Inference.Core.Tactic.Options` beside the search budget.
  `RePPL.Inference.Derive.Bracket` imports that module as `meta`, so a module
  that imports Bracket without a `meta` import can set the option.
- `pp.church.inline` is declared in `RePPL.Ch.Surface.Print.Options`, which
  `RePPL.Ch.Surface.Print` imports as `meta`, so a module that imports the
  printer with no `meta` import can set it.
- `lake test` checks compile-time constant reads in the import-boundary
  snapshot. A constant initialized at compile time must be read from a module
  that importers load at compile time, so an importer does not encounter an
  uninitialized value.
- `derive` answers the alarm posterior's mean with an estimator of its
  derivative. The phantom rule recognizes a returned comparison of a uniform
  draw, `ret (u < c)`, as the choice of `true` below `c` and `false` above it
  (Boolean η). The row compiler settles a draw compared as a real with a real
  variable of the context, weighing the variable clamped to the unit interval,
  so normalize's route takes an exact mass answer where the prior is a real
  parameter. At every pair of nonzero likelihoods and every prior in the open
  unit interval, moving at unit speed, the estimator's means are the posterior
  probability of a fault and its derivative.
- Every Church Staged exhibit carries its own gradient program, which runs the
  primal and returns the estimate beside the residual's transpose written as
  Church code. Its law is the transpose's at every valid parameter, so
  `gradientOfStaged` answers a source along lines from its Staged answer alone,
  and `derive` takes that route after the exact one. `exactGradientOfStaged`
  answers exactly when the source is `Regular` under an interpretation and the
  primal's law, tape included, is a point mass at every valid parameter.
- `LineUnbiasedGradientAnswer.agrees` reads a reverse-mode answer against a
  forward one for the same program: at each valid parameter the covector's mean,
  paired with a direction, is the forward answer's derivative along it.
  `agrees_coordinate` states it per coordinate along `axis`, and
  `agrees_estimates` gives the covector's coordinate and the forward estimator's
  tangent one mean.
- The ELBO examples state what every reverse-mode answer for them delivers,
  whatever route builds it. For the conjugate Gaussian ELBO, the same at a
  moving variance and the two-lane mixture, every line-unbiased answer's
  covector has the exact gradient for its mean in each coordinate
  (`covector_mean`), checked against the forward answers (`covector_estimates`)
  and against difference quotients (`covector_quotients`,
  `covector_difference`). For the logistic ELBO, each coordinate has the mean of
  the hand-written pathwise derivative (`covector_pathwise`). The mixture's
  covector by the path alone misses the guide's score, and no line answer
  delivers it (`pathwiseOnly_refused`).
- Remove the agent-trace research models and their dedicated fixtures. Move the
  predictive-stream experiments into the separate Peekaboo project; RePPL no
  longer exports these examples or the `reppl-stream` command.
- `RePPL.Inference.Derived.Preserve` reads the invariance request as the exact
  law carried to itself by binding, with no representation premise:
  `invariantRequest_eq_preserve_exact` states `Templates.invariantRequest` as
  the pointwise transport of `exactLawRequest` along `bindAction` at every
  parameter, pulled back to the target's kernels and qualified by
  `markovFamily`, which keeps a family of kernels and requires each to be
  Markov. `sat_preserve_exact_iff` reads transport of the exact law as
  `initial.bind step = final`, `kernelInvariant_iff_preserve_exact` reads
  invariance the same way, and `sat_invariant_iff_preserve_exact` gives the
  request's satisfaction. The zero kernel fixes the zero measure and is not
  Markov, so the qualification is needed
  (`Tests.Inference.Derived.Preserve.zero_kernel_unqualified`).
- One step of sequential importance sampling is an SMC step. For imports from
  v26.10.4, `RePPL.Ag.Templates.Stage` is now `RePPL.Inference.Estimation.Step`.
  Its program is `smcStepCode` in place of `stageCode`, with
  `smcStepCodeFirstOrder`, `smcStepCode_law`, `smcStepCode_kernel_reading`,
  `smcStepCode_reading_apply`, `smcStepCode_reading_mean`,
  `smcStepCode_unit_lawRefines` and `smcStepCode_value_lawRefines`.
  `SMCStepFacts`, `LaneSMCStepFacts`, `smcStepSampler`, `smcStepLane_law` and
  `smcStepSwap` use the same name. `StepBounds` lives in
  `RePPL.Inference.SMC.Consistency`. The witnesses are in
  `Tests.Inference.Estimation.SMCStep`, including `importanceBySMCStep`,
  `propagateBySMCStep`, `rejuvenateBySMCStep`, `smcStepCode_firstOrder` and
  `smcStep_lawOnly`.
- Added `densityBind` and `intBind` composition templates. They ask for the
  continuation's certified answer and an exact prefix integral, preserve free
  parameters and density queries, and deliver the supplied prefix code. Abstract
  bind grades match by the definition of grade composition.
- `derive` now selects registered composition rules for exact bind densities and
  integrals, and for existing vectorized sampling, weighting, mass and
  normalization. Dependent exact-integral and executable-realizer obligations
  remain explicit; incomplete trials roll back and report the missing premise.
- `derive` now proves a closed program safe by `Meaning.Safe.build` when the
  builder reconstructs the program whole, with nothing left to supply. The
  kernel decides `buildable` once, and `Safe.discharge` supplies the premise.
  Before, `derive` reflected such a program through `Safe.build?` and closed its
  premise term by term, which the kernel reduced along the whole program. Traces
  name `Meaning.Safe.build` at these programs, and `derive` takes fewer steps
  there. A program that leaves something to supply, through `promote`, `fix` or
  a memo table, is still reflected.
- The equations `arm_equations` states now take Lean's binder names, which come
  from the arm's patterns, with the numbered names, such as `x_3`, that Lean
  gives what the patterns leave unnamed. Their binder annotations follow Lean's
  too: a parameter before the colon keeps the binder the definition gives it, so
  an implicit or instance parameter stays one, and every variable of a pattern
  is explicit. They keep the type form of Lean's own equations, with any redex
  Lean's substitution leaves. A use of `f.eq_i` that names an argument, as
  `(a := …)` does, now uses Lean's name for it, and a positional use leaves out
  a parameter that the definition binds implicitly. The command replays the
  unification of Lean's split on each arm, so the binders come in Lean's order,
  and an arm whose constructor fixes one index through another, or whose fields
  read an index through a function, is now stated. An arm that Lean solves by
  injection, and an arm whose statement would not be closed, are refused with an
  error that names the arm. `#check_arm_equations` now compares binder names and
  annotations as well.
- `arm_equations` states an arm that leaves the recursive argument a variable,
  or matches it with a nested pattern, when `rfl` proves its equation, which is
  when Lean states that equation without hypotheses. Such an arm is refused,
  with an error that names it, when `rfl` fails or when its body holds a `match`
  that Lean splits. Every arm's `match` is now reduced as Lean's split first
  reduces it, at reducible transparency, and an arm whose `match` does not
  reduce there is refused, with an error that names it. `arm_equations` also
  takes a member of a block of mutually recursive definitions and states it from
  its own arms. A definition sealed with a simp set still needs every arm to be
  one constructor applied to distinct variables. Equations take Lean's form for
  `let`: a `let` that the rest of the body does not depend on appears as `have`,
  and a `let` or `have` at the head of an arm's right side is reduced, as in
  Lean's own equations. An arm whose equation holds a `match` on a constructor,
  which Lean rewrites by that `match`'s equations, is refused, with an error
  that names it.
- `derive` and `apply_rule` refuse what they leave open in the terms a user
  writes. Each open premise is named by its path under the template the call
  applied, such as `next.exactBlock.mass`, with its type as the request a user
  writes, its class, and why it is open: the templates it matched, highest
  priority first, and why the first does not answer, read down through the
  premises that template opened. Every such premise is `unresolved`, since an
  open goal is not a proof that it is false. `apply_rule` ends with the call
  that fills what it leaves, extending a nested template call. A plain `derive`
  refuses in the same terms a request it leaves waiting on an answer, where it
  left Lean's unsolved goals before, or on a density no rule covers. An
  obligation, such as normalize's mass, and a proposition, such as a bind's
  integrability, still stay goals for the tactics after `derive`. A refusal
  leaves the goals as they were. `derive?` and `apply_rule?` give the same
  reasons in their template reports, and the refusal no longer lists the static
  templates a plain run does not apply.
- Choir exposes literal readback and quiet-emission proofs in
  `RePPL.Choir.Lower.Quiet`, threshold-tree proofs in
  `RePPL.Choir.Semantics.Draw.Step`, and table provenance in
  `RePPL.Choir.Semantics.Draw.Carried`. Binary64 proofs live in
  `RePPL.Choir.Binary64` and `RePPL.Choir.Binary64.Polar`, with the subtraction
  model named `Binary64.Subtraction`. Lowerability lemmas live in
  `RePPL.Choir.Law.Lowerable`.
- The examples have their own library, `RePPLExamples`, and an index,
  `Examples/README.md`, that names each surface construct's canonical example.
  Composition tests of the finite companions live in `Tests/Examples/Main.lean`.
- Under `reppl.derive.production`, an example may read an interpretation that a
  request in its own module kept, as a fresh module may, so a nested
  `apply_rule` step reads what its outer step kept.
- DreamCoder's grammar draws a leaf with probability 2/3 and a binary token
  otherwise, and its production weights choose only within each class, so every
  weight vector gives a program that is finite almost surely. `expression` takes
  leaf and binary weights, the production weights' prior is Dirichlet(1) within
  each class, and recognition and fantasy promote the grammar without
  `normalizeOk`.
- Numeric spellings in Church code now denote their exact rational value at the
  expected type. Decimals, scientific notation and fractions work directly in
  comparisons and scores, and real division by a positive constant needs no
  classifier. Refusals name the exact value and the expected domain.
- Church binders now shadow named forms in value and computation applications,
  including names such as `log`, `foldr`, `pure` and `retry`.
- `#deliver` records the term it was given in `RePPL.Ch.Registry.Provenance`.
- The hospital example moved to `Examples/Hospital.lean`, written in the surface
  language: `ch def`s and one `apply_rule` claim, with no host helpers, a
  hand-built branch family or properly-weighted lemmas. Its numbers moved to
  `Tests/Examples/Hospital.lean`. `likelihood`, `table`, `exactTable`,
  `sampler`, `output` and the weighted reads left the example. The proof closure
  now roots in `Examples` as it does in `Tests`.
- The DreamCoder example moved to `Examples/DreamCoder.lean`, written in the
  surface language. Its programs keep their names, and its `pure` theorems are
  gone. `RePPL.Ch.Surface.Program.Admitted` now loads from the package root.
- `apply_rule weightedBind` accepts a scored measure prefix as well as a
  probability prefix. It uses the same weighted bind builder and law, with
  uniform continuation answers and the same first-order restrictions.
- The Choir writer emits bytecode container 13 and declares the builtin and
  church operation namespaces. One formatVersion constant controls its header
  and version witness.
- Native round trips refuse resource-bearing input because this runtime has no
  resource binding or rewrite policy. Accepted container layouts normalize to
  the writer form.
- `RePPL.Inference.Derived.Preserve` adds `Request.preserve`, the transport
  former: a mover whose action carries every witness of one request to a witness
  of another, with identity, composition, pullback and qualification laws. A
  move is the pointwise transport of invariant populations along binding, and
  under an existing properly weighted representation a Markov kernel is
  invariant exactly when it carries proper weighting to proper weighting. For an
  s-finite target on an inhabited space the representation is proved to exist,
  so there the equivalence assumes none.
- `RePPL.Inference.Derived.Factor` states the weighted population request and
  the sampling request as the weighted sampling request qualified through a
  named decoder, `Guarantee.graph`: a uniformly picked lane for a population,
  and drawing at weight one for a sampler. `Request.sections` asks a request
  where a guard holds, and the normalized sampling request is the exact law
  asked at the points whose normalizer is the target's mass. Each is also stated
  as an equality of requests with that program. No request is redefined.
- Bytecode readers reject duplicate dialect declarations, dotted dialect names,
  and reserved dialect flags before constructing semantic tables.
- Reject invalid dialect names during bytecode encoding.
- Custom contexts reserve resource-schema storage only when selected.
- Native Church images admit a code section and up to one data section per
  allowed relocation. Constant-rich regions fit this explicit allowance, rather
  than the general execution preset's 16-section limit.
- `Tests.Examples.DreamCoder.expression_promoted` proves that DreamCoder's
  grammar has mass one at every weight, through `derive`'s generator closer and
  three `safe` rules for the programs the grammar calls.
- Negative evidence records check proofs against the exact request and exclude
  reduction through runtime evaluators. Empty transport chains check that their
  input proves a negation.
- Empty refutation transport preserves checked contextual negations as well as
  closed proofs. Invalid or runtime-dependent evidence still refuses.
- The Alarm example moves to `Examples/Alarm.lean` in the surface language:
  `RePPL/Examples/Alarm.lean`, its `Requests` and `Walkthrough` are gone. The
  parameterized family, its hand-proved tables and its remaining requests move
  to `Examples/Studies/Alarm.lean`, and the walkthrough's pins to
  `Tests/Examples/Alarm.lean`. The derivative lives in
  `Examples/Studies/Alarm/Derivative.lean`.
- Categorical, Observations and Finite chain move to `Examples/` in the surface
  language, with their requests and laws in
  `Tests/Examples/Categorical/Requests.lean`,
  `Tests/Examples/Observations/Laws.lean` and
  `Tests/Examples/FiniteChain/Laws.lean`. Teaching, which holds no program,
  moves to `Tests/Examples/Teaching.lean`.
- Successful Ground tables from the Choir reference agree with their module
  laws, for closed modules and related open arguments. The reference refuses
  undecided floors, comparisons, classifiers and reductions instead of reading
  their symbolic defaults.
- The lowering laws relate source programs to the independent module law.
  `RePPL.Choir.Law.Table.runModule_law` and `runModuleAt_law` relate that law to
  successful symbolic execution, for closed modules and related open arguments.
  Source acceptance alone does not claim that a run succeeds.
- Weight sums and products over a row no longer branch on which operand is
  larger or whether a total carries. Mispredicted branches fell by 89 to 98% and
  cycles by 3 to 22% on the Church weight loop, with identical answers, in
  interleaved profiling runs on a loaded machine.
- Inverse graphics moves to `Examples/InverseGraphics.lean` in the surface
  language, with its numbers in `Tests/Examples/InverseGraphics/Main.lean`. The
  Lean family and its external certificate move to
  `Tests/Examples/InverseGraphics/Family.lean` and
  `Tests/Examples/InverseGraphics/External.lean`.
- A map entry written to memory is no longer tested again when its producer has
  just tested it. A weighted Church loop retired about 5% fewer instructions and
  took 6 to 10% fewer cycles, with identical answers, in interleaved profiling
  runs on a loaded machine.
- A weight sum, product or quotient now tests its exponent against both bounds
  with one comparison on its common path. A weighted Church loop retired 6 to 8%
  fewer instructions and took 5 to 12% fewer cycles, with identical answers, in
  interleaved profiling runs on a loaded machine.
- The examples spell their numbers as exact literals,
  `ch def prior : 𝕀 := 1/100`, and DreamCoder's tables as bracketed tensors. One
  `Numeral.interval` stays in DreamCoder, where `derive`'s generator closer
  reads only that shape. Linkage's `half`, `keep` and `slip` are `ch def`s with
  the same names.
- `Tests.Fresh.WeightDefect` states a weight's repair as a fresh claim, and
  `Tests.Audit.WeightDefectVerdict` pins that the same call refuses the
  likelihood alone as refuted. Neither is about a released implementation.
- The measure-theoretic probability library is now part of RePPL. Import
  `RePPL.Probability` or build it alone with `lake build RePPL.Probability`.
  Finite laws and nonnegative rationals live under
  `RePPL.Probability.Discrete`. A separate probability package is no longer
  needed.
- [Open the Kalman notebook in Chic](https://a-tiny-project.github.io/chic/?route=/notebook)
  to change the observation noise and compare simulated paths with camera
  traces. Chic provides the editor and runs Lean in the browser. Download
  `reppl-site.tar.gz` for this release's API reference and
  `reppl-lafi-preprint.pdf` for the paper.
- On x86_64 Linux, the source archive builds the Lean library and Church
  runtime, audits axiom dependencies, and runs a native smoke test. The
  mathematical proofs concern the specified inference algorithms. They do
  not establish that native or WebAssembly execution implements the semantics.
- Native qualification now checks tensor draws against the Philox address model
  and public-chain key consumption, keeps scalar shadow checks in their
  supported modes, and exercises current data-arena and storage-budget
  contracts. Broadcast lowering follows computed producers when their planned
  buffers are absent from a kernel's inputs. The collapsed filter runs with a
  measured 371,241-byte scratch peak and a 1 MiB allowance.
- Finite outer choices can compose with certified Gaussian elimination through
  weighted-bind and exact-block requests, retaining each branch's evidence in
  the returned weights.
- `RePPL.Inference.SMC.TableFilter` filters a complete local table two ways from
  one `Emits` witness: the exact frontier with its certified mass, integral and
  sampler, and the fully adapted particle step. Rows are never merged, and the
  certified answers compile and run natively.
- `RePPL.Functions.KeyedStore` gives Church programs bounded persistent stores
  keyed by natural numbers, written as ordinary `ch def` source. `create`
  validates a depth from 1 through 63, `lookup` separates a refused key from an
  absent one, and `insert` keeps earlier stores by copying the selected path.
- `RePPL.Distributions.Conjugate.DirichletCategorical` computes collapsed
  categorical rows from runtime positive concentrations and natural counts:
  predictive probabilities, count updates and checked removals, ordered-sequence
  log mass, count-only log-gamma mass, and predictive sampling. It states no
  conjugacy theorem.
- `RePPL.Inference.Diagnostics.SDOS` estimates a simulation divergence in Church
  from fresh latent-observation pairs and independent proposal draws.
  `RePPL.Inference.Diagnostics.FiniteSDOS` validates a finite runtime table and
  returns a refusal or a diagnostic in nats, with a deterministic expectation
  for debugging. No general expectation theorem is stated.
- Native scalar execution computes positive `lgamma` with Zig's
  `std.math.lgamma` in binary64, the implementation its SIMD code already used.
  It is separate from the correctly rounded CORE-MATH functions and has no
  proved equality to the exact source reading. Inputs must be positive and
  finite, and a nonfinite result is refused.
- The native runtime no longer limits the number of Church operations in a
  program; v26.10.4 refused a program of more than 2,048. Conversion's tables
  grow in the compile context's memory, and a program whose expansion outgrows
  that memory is refused at the convert stage with the context's exhaustion
  record. `ChurchRuntime.capacity` reports the archive's limits.
- `ch%` reads a Lean function whose parameters include `Val`, `Code` or `Var`
  with named Church arguments, and keeps the function in the tree so its simp
  lemmas still apply. Its other parameters stay host data. An input may live in
  an outer part of the result's context, and a parenthesized `fun` reads as a
  bare one.
- `ch%` can write binds, `return`, `thunk` and `match` at a grade known only as
  a variable, and a program that reads with the syntactic join keeps exactly
  that tree. It also reads `reduce op t`, `mem evidence fun k => body`,
  `normalizeTotal`, `toUnitInterval?` and value-position `let (x, y) := p; b`.
- `ch%` keeps an expected lambda or fold result and a positive annotation
  through statement hoisting. Explicit context names use the same written names
  as ordinary lookups, and `.positive` or `(e := ...)` no longer read as host
  captures.
- `RePPL.Ch.Surface.Core` holds the parser and scope machinery, and
  `RePPL.Ch.Surface.Derived` holds the forms that emit library programs, so a
  provider can write its builders in `ch%`. `RePPL.Ch.Surface` imports both.
  Library, example and fixture programs now use named `ch def` and `ch%` source.
- The source package configures build steps for the files it contains.
- Each declaration lives in the namespace of the module that declares it, so
  a name says which file defines it: `RePPL.Ch.Syntax.Core.Code` comes from
  `RePPL/Ch/Syntax/Core.lean`, and `Examples.Studies.ELBO.Gaussian.model` from
  `Examples/Studies/ELBO/Gaussian.lean`. Functions that extend a type keep the
  type's namespace, so dot notation still reaches them. Code written against
  the old names opens the new namespaces or qualifies the names. Modules keep
  their paths.
- `open RePPL` after `import RePPL` brings 43 short names into scope: the λCh
  syntax (`Ty`, `Grade`, `Ctx`, `Code`, `Val`, `Phrase`, `Var`, `Pure`, `Env`),
  its first-order meaning (`Safe`, `FirstOrder`, `FirstOrderContext`,
  `FirstOrderInterpretation`), requests and their forms such as `Request`,
  `ExactSampler`, `WeightedSampler`, `Density` and `Integral`, the block
  builders, and `bernoulli`, `uniform`, `normal` and `categorical`.
  `RePPL.Exports` declares them, and `Examples/OneImport.lean` uses only that
  scope.
- `Beta.Code.beta` draws the Beta on its support, `Prob 𝕀`, so a draw can feed
  `bernoulli`. It is the Gamma-ratio draw on `ℝ>0`, renamed
  `Beta.Code.gammaRatio`, followed by `Beta.Code.unitOf`. Its kernel is the
  Beta law on the unit interval (`Beta.Law.beta_kernel_raw`,
  `Beta.Law.beta_kernel`). `derive` reads its density against Lebesgue measure
  on the unit interval from `Beta.Density.betaCallCertificate` and runs it as
  Church code through `Beta.Realizer.betaCallRealizer`. The `ℝ>0` draw keeps
  its laws and registrations under `gammaRatio` names: `gammaRatio_eq`,
  `gammaRatio_kernel_raw`, `gammaRatio_safe`, `gammaRatio_law`,
  `gammaRatio_kernel`, `gammaRatio_call_law`, `gammaRatioCallDensity`,
  `gammaRatioCallCertificate` and `gammaRatioCallRealizer`. A caller of the old
  `beta` that wants `ℝ>0` calls `gammaRatio`.
- The weighted bind and map, and reweighting under a bind, state their laws at
  the reading built from the parts: `reweightCode_delivers`,
  `weightedBind_delivers` and `weightedMap_delivers`.
  `weightedBind_properlyWeighted_at` and `weightedMap_properlyWeighted_at` use
  that reading without a separate `delivered` argument.
- The weighted rule at `vmap` is stated at the law, as
  `Lanewise.Weighted.vmapAt`: a weighted sampler of the body at every tensor
  entry gives one of the `vmap`, for any body and any encoding. `vmapWeighted`
  is read from it. `vmap_properlyWeighted`, `vmap_weighted_delivers`,
  `splitValue_measurable`, `splitValue_values`, `splitValue_weight` and
  `Lanewise.Product.product_properlyWeighted_at` are removed.
- Composed first-order laws use the reading built from their parts.
  `reciprocalOfWeighted_delivers`, `raviForward_delivers`,
  `replicate_step_delivers` and `pmmhExtendedModel_delivers` state their
  composites directly. `population_bind_kernel` and
  `population_weighted_bind_kernel` state the law at `population.bind
  stepMeaning`. `unitStep_reading_barycenter`, `sharedBlockCode_kernel`,
  `involutiveStep_kernel`, `pmmhEstimator_reads_kernel`, `Witness.weighted_law`
  and `liftTo_kernel` use the built reading too. `liftToFirstOrder` supplies the
  lifted program's reading.
- `FirstOrderInterpretation` holds only a safety proof, so it is a proposition.
  A reading built from a form's parts is definitionally every reading of that
  program. Composite laws use their `_delivers` names, including
  `momentCode_delivers`, `pairedStep_delivers`, `reciprocalStep_delivers`,
  `unitStep_delivers`, `raviReverse_delivers`, `blockCode_delivers`,
  `sampler_delivers`, `weighted_delivers`, `weightedProgram_delivers`,
  `mhStep_delivers`, `pseudoMarginalProposal_delivers`,
  `pseudoMarginalStep_delivers`, `keepBlockSampler_delivers`,
  `pmmhEstimator_delivers`, `pmmhExtendedDraw_delivers`, `pmmhProposal_delivers`
  and `pmmhStep_delivers`. Population composition has `monte_carlo_delivers`,
  `lanewise_delivers`, `pick_delivers`, `replicate_delivers` and
  `replicate_populationWeighted_delivers`.
- `observeMove` is removed: nothing called it. `observed` gives the same map on
  a population, and `TargetMove.returns` gives it as a move.
- The API reference replaces the multi-part manual and its
  tutorial drivers. The README shows how to check `Examples/Linkage.lean`
  and run `runtime/church/RunSampler.lean`. The latter reports the mass,
  evidence and posterior of a scored coin from 4,096 weighted samples.
- The inference library's namespace `RePPL.Ag` is now `RePPL.Inference`. Update
  imports and qualified names to the modules under `RePPL/Inference/`: request
  infrastructure is under `Core`, request contracts under `Requests`, and
  inference families under `Exact`, `ADEV`, `MCMC`, `SMC` and the other method
  directories. Tests live under `Tests/Inference/` and native controls under
  `runtime/church/ChurchTests/Inference/`.
- Imports from v26.10.4's `RePPL.Ch.Semantics` are split by their purpose.
  Concrete carriers and kernels live under `RePPL.Ch.Carrier`, including
  `RePPL.Ch.Carrier.Base`, `RePPL.Ch.Carrier.Space` and
  `RePPL.Ch.Carrier.Kernel`. First-order syntax evidence lives in
  `RePPL.Ch.Syntax.FirstOrder` and `RePPL.Ch.Syntax.FirstOrderDecision`. Update
  imports to the module owning the declarations used. The old umbrella is no
  longer an import path.
- Imports from v26.10.4's `RePPL.Ch.HigherOrder` move to the law interpretation
  under `RePPL.Ch.Meaning`. Its safety rules are under `RePPL.Ch.Meaning.Safe`,
  rewrites under `RePPL.Ch.Meaning.Rewrite`, and first-order readings in
  `RePPL.Ch.Meaning.Safe.FirstOrder`. Estimation and integration are under
  `RePPL.Ch.Estimation` and `RePPL.Ch.Integration`. The old umbrella is no
  longer an import path.
- Church syntax helpers are grouped under `RePPL.Ch.Syntax`: the phrase types
  and constructors are in `RePPL.Ch.Syntax.Core`, type syntax in
  `RePPL.Ch.Syntax.Type`, and renaming and substitution under
  `RePPL.Ch.Syntax.Binding`. Derived surface programs live under
  `RePPL.Ch.Surface.Derived`, exact tables under `RePPL.Ch.Exact`, and
  provenance under `RePPL.Ch.Registry`. Imports of the old flat helper modules
  must use their current owners.
- The Church Lake package moves from `choir/` to `runtime/church/`. Its native
  runtime sources are under `runtime/native/`. The package includes Pluck's
  certificate producer with its Apache 2.0 license and notice. The certificate
  is checked separately from its construction.
- The source archive contains the library, examples and native runtime.
  References to `Tests` and `ChurchTests` in these notes identify development
  checks. The full test suites are omitted from the download.
- `RePPL.Graphics` splits its names by module. The grammar is in
  `RePPL.Graphics.Grammar`, scales in `RePPL.Graphics.Scale` and the renderer in
  `RePPL.Graphics.SVG`, where v26.10.4 had all of them in `RePPL.Graphics`. Open
  `RePPL.Graphics.Grammar` to write a figure. `Figure.svg`, `Plot.train` and the
  mark, layer and axis constructors keep their names under it.
- A figure can answer its reader. `Family` is a figure for every setting of
  some named controls, built by `Figure.sweep` and `Family.over`, and
  `Family.svg` writes one SVG that holds every frame and shows the initial one,
  so the file opened alone is still a figure. At most four controls and 1,024
  frames are accepted.
  `Family.overM` and `Figure.sweepM` make each frame with an effect, in any
  monad.
- `#show figure` and `#show (name := "name") figure` write a figure or a family as an
  SVG beside the file that runs them. With `set_option reppl.show.write false`
  the figure is still rendered, so one that cannot be drawn is still an error,
  and nothing is written. The term may be an `IO` action that returns a figure
  or a family, which `#show` runs.
- `Plot.exact program input`, in `RePPL.Graphics.Exact`, draws the exact law of
  a delivered program at a closed input: one bar for each value the reference
  interpreter says it can return, labelled with the exact rational. `chance`
  makes a probability an input and `names` renames and orders the values;
  unnamed values come in the order of the result type, numbers ascending.
  `Plot.closed program` is the same for a program that takes no input.
  `exactMasses` and `closedMasses` give the law as rows, `arranged` puts rows
  under shown names, and `Plot.sampled law seen` draws counted draws beside the
  law, showing a drawn value the law lacks at mass zero. `Plot.exact` is
  built from `masses` and `Plot.masses` in `RePPL.Graphics.Law`, which take any
  exact table, with `fractions`, `ratio` and `displayNumber`. `draws` and
  `Plot.draws` compare seeded draws from such a table with its masses. These
  two modules come with `import RePPL`; `import RePPL.Graphics` still depends on
  nothing in the language.
- `RePPL.Graphics.Stat` has `bins` and `Plot.histogram` for an array of numbers.
- A plot may carry a `problem`, the reason it could not be made. Rendering a
  figure that holds one fails with that reason. A plot coerces to the figure
  that holds it, and a figure to the family with no controls.
- `Mark.rect` takes a gap, `.rect (gap := 0)`, the pixels of surface left
  between neighbouring rectangles. A pattern on `.rect` must now bind or ignore
  it, as `.rect _`. A negative or non-finite gap is refused. `Mark.bar`'s
  default width is 24 pixels, down from 36.
- Numeric axes are ticked at round values, steps of 1, 2, 2.5 or 5 times a
  power of ten, where at least three fit; `roundTicks` computes them. An axis
  shows at most nine numeric ticks, up from five. A legend's key is drawn as its
  layer's mark. Colours are written as `var(--figure-…, fallback)`, so a page
  can theme a figure and the file alone keeps the built-in palette. Each plot
  group carries its title and axis labels as `data-` attributes, and each mark
  its values and label, which is what a page's tooltip and table view read.
- The renderer's helpers are public and some changed: `textAt` takes an anchor,
  `line` and `rect` take a paint string, and `panel`, `canvas` and `content` are
  the steps `Figure.svg` and `Family.svg` share.
- `Program.tally program argument count` in `Church.Sampler` reseeds the
  generator, draws `count` answers and counts them by reading, in the order the
  readings first came up. `Ty.reading?` is that reading: a Boolean and a number
  by their digits, an atom by its name, a pair as `(first, second)`, the names
  `exactMasses` gives the same values, so a tally goes to `Plot.sampled` beside
  the exact law. A type without a reading, such as a real, makes `tally` fail.
- `RePPL.Graphics.Exact` reads the law of a delivered weighted program.
  `weightedMasses program input` gives each value the sum, over the ways the
  program returns it, of the way's probability times its weight, and
  `closedWeightedMasses program` does so for a program that takes no input.
  `normalized` divides masses by their sum and refuses masses that sum to
  zero, so `normalized (closedWeightedMasses program)` is the law a
  `WeightedSampler`'s model conditions to. `Plot.law rows` draws any such rows
  as bars under shown names and carries the reason when there are none;
  `Plot.exact` is `Plot.law` of `exactMasses`.
- A bar of `Plot.masses` is labelled by `massLabel`: the exact ratio where it is
  at most twelve characters, and otherwise `decimal`, the rational rounded half
  up to four places, after `≈`. Longer ratios used to be written out in full.
- Church tensor expressions accept Lean `Array` and `Vector` data with
  supported tensor element types and check the declared tensor length.
- Counted weighted sampler requests admit higher-order results, including
  functions, through the population laws.
- In a list match, `head :: tail` and `[]` can appear in either order.
  Matches and folds use the same constructor patterns, including `_` for
  an unused field or a remaining case.
- `apply_rule` can fill a premise registered with `@[obligation]` by
  calling `derive`. A named argument still supplies that premise directly.
- A transformed call now keeps its callee and its arguments in the same
  form as a call written in the model. After `plain_exhibit`, frame rules
  can read those arguments without a separate conversion.
- A weighted sampler can follow a renaming of the model's inputs. A script
  can supply the sampler for the original inputs and reuse its code with
  the corresponding variables renamed.
- In a `Measure` bind, a rule can ask for `Measure` where the model has
  `Prob` on either side. Both `apply_rule` and `derive` show which side
  they lifted. `derive` tries direct matches first. For a draw before a
  scored loop, `derive using [populationBind]` can select the lift and
  carry a population through the loop.
- `answer.refineProgram proof` transfers an inference answer along a
  `LawRefines` proof. The answer supplies the original program's safety
  proof and keeps its sampler. With `keepBlock_inline`, a tracker
  written as a `for` loop can use a block move on its newest position.
  `answer.ofLawJoins` now takes a safety proof just for the program
  receiving the answer.
- A population request can step through consecutive `let` bindings before
  a loop. This lets a collapsed topic model use the population rule for
  its loop without expanding the two tables bound outside it.
- `derive` checks a registered safety theorem at the arguments of a call.
  It can prove that `geometric (1 / 2)` defines a probability distribution
  and leaves the positivity condition open at zero.
- A named call to a collapsed Gaussian model supports `Mass` and
  `NormalizedSampler` requests directly. Both use the same model call,
  including its parameters and observations.
- Categorical draws and densities compare nonnegative weights directly.
  They retain the relative weights when a common scale puts the individual
  weights outside the range of ordinary double precision.
- `Program.callCarriedBuffers` and `Program.callChainCarriedBuffers` reuse
  encoded inputs, answer buffers and workspace for both scalar and declared
  data. Read a declared result before reusing its workspace.
- Lean's interpreter can inspect a compiled Church artifact and read a
  declared result through the same runtime library as a linked executable.
- Explicit random streams now survive a stop after execution starts.
  Use `(program.callChain arg chain).toBaseIO` to inspect the result.
  On `.error (.stopped stop)`, resume from `stop.chain` and reuse
  `stop.answer` and `stop.workspace`. A call refused before entry returns
  `.error (.refused reason)`. Calling from `IO` still throws on failure.
- The collapsed Pitman–Yor filter accepts a resampling policy. With
  `RePPL.Inference.SMC.Population` open, `filter 4` resamples when the
  effective sample size falls below two. `filter 4 (Resample.stepAt 4)`
  resamples before every row. `filter 4 Step.stay` skips resampling.
  All three use the same compiled readback for the table means.
- `#deliver` can take a program from an answer returned by a function
  argument without trying to compile the probability law stored beside it.
- On chains of independent draws, `derive` can skip repeated checks for
  scores that depend on the draws. The result can still use the draws.
  A supplied exact table still takes precedence.
- When deriving a weighted sampler, `derive` follows a local name for a
  probability model to its registered law. This lets it use a Gaussian
  sampler directly without expanding its rejection loop.
- `FiniteSDOS.expected` divides row weights by the total before converting
  the resulting probabilities to ordinary double precision. It can report
  the expected divergence even when a row sum exceeds that range.
- Figures and summary statistics preserve relative particle weights even
  when their sum exceeds the range of double precision.
- Browser samplers report numerical failures and model domain failures
  with the same error codes as native samplers.
- A Gaussian observation can depend on a draw that `marginalize` keeps
  in the program. For example, the observed mean can be the square of
  a latent variable. Use `marginalize!` to require elimination.
- The Kalman notebook distinguishes exact evidence from estimates
  based on conditional draws. It shows how many particle runs gave
  a positive evidence estimate and how to inspect a nonlinear edit.
- You can name a partially collapsed model and ask `derive` for a
  sampler of its residual, including nonlinear Gaussian loops.
  `#outline` still shows the original calls to the model's families.
- Opening an edited session preserves the inputs of each saved result
  and error. Removing a definition marks the results that used it as
  out of date. Restoring the same program makes them current again.
- Use `#program` on a delivered sampler to see the code it runs. On an
  inference answer that used `marginalize`, the command shows the saved
  collapse. The notebook describes the choices made by that script.
- In the camera model, `marginalize! x, y, z, vx, vy, vz` builds the same
  joint Gaussian filter as `marginalize!`. A mutable state's name covers
  its initial draw and its updates. If the plan handles them differently,
  the display names them separately.
- Write `marginalize using c` to reuse a checked collapse. Given a sampler
  for the residual, `c.weightedBatch n` shares one residual draw across
  `n` readbacks. Given a population, `c.population` runs the readback at
  each particle's own state. See `Examples/GaussianFilter.lean` for an
  evidence calculation and a sampler built from the same collapse.
- Weighted and population rules now accept a map into the model's input
  environment. The residual can carry a function. Callers that supplied
  `inputs` and `encoding` explicitly to these collapse rules can pass
  the map as `encode`. Remove the `residualType` argument from calls to
  `c.population` and `c.populationWith`.
- `apply_rule weightedBind` can now reach a bind under a named program
  or a match on a computed grade. The public name and the registered
  rule refer to the same declaration.
- When substituting a `let` would copy a large value into a loop,
  `populationLetAt` can keep the binding and derive a population for
  the body with the value in scope.
- Import `RePPL.Inference.Exact.Enumerate.Walk` for finite tables of
  programs that compare a uniform draw with one or more thresholds.
  The structural walk is available separately in `Walk.Basic`.
- `mem rec` checks calls against the rank supplied for a constructor.
  A missing proof written directly in a public decrease clause is now
  rejected, as it is in a private declaration.
- `Examples/MemoPlans.lean` compares three ways to realize one memo table.
  A list or tensor can store entries as they are read. A third script
  draws the complete table in advance. The file also shows how to choose
  the order of random draws and memo reads in a map.
- Printed Church calls retain family indices and Lean arguments. The
  printer records the element type of an empty list in a fold when the
  surrounding expression leaves it open.
- A printed match on a `ch data` value uses its constructor names when
  the declaration is available. If computation has erased those names,
  `match unroll x with` exposes one layer of the value as sums and
  products. Use `roll` at a declared result type to build a value from
  one layer.
- A Boolean `match` on a Church value can skip the unused branch on the
  CPU. The lane backend evaluates both branches under masks. Use `if`
  for a simple selection.
- Sequential `unroll values body initial` uses one indexed loop.
  It preserves the law, but a seed can produce different samples. To
  replay an earlier run, keep the package version and execution mode
  with the seed.
- `range n` enumerates the positions of a fixed shape even for a literal
  bound. Proofs that unfolded a list of constructors may need the
  evaluation lemmas in `phrase_eval`.
- Check the lowered result type when calling native code directly. A
  counted loop over a range can now return its result without an
  exhaustion case. The standalone categorical decoder now returns an
  error or an index. A complete categorical draw still returns an index.
- Run the scored-coin example in `runtime/church/RunSampler.lean` to
  compare the exact masses and posterior with estimates from the same
  sampler. Change `prior` to change both calculations.
- The exact reference interpreter can carry a uniform draw through
  deterministic bindings to the comparisons that use it. For a refusal
  reason, use `RePPL.Choir.Exact.checkedTable` or `checkedReference`.
  The existing `table?` and `reference?` return `none` on refusal.
  A plot now explains when a bounded run returned no outcomes. The
  interpreter still returns the empty measure in that case.
- Exact enumeration handles a unary function of a threshold choice,
  such as `exp (if draw < 1/2 then 1 else 2)`. You can name the choice
  and transform it in several pure steps. Reusing a value preserves
  the original draw. A program that returns the raw uniform draw
  still has no finite table.
- A collapse script can now `pass` a loop of categorical draws and
  score the labels in a later loop. The residual supports `Mass` and
  `NormalizedSampler` even if a named helper takes the delayed table
  as an unused argument. Reading the table still blocks `pass`.
- In the Pitman–Yor example, write `marginalize means` followed by
  `apply_rule foldMPopulation (between := policy)` to choose when
  to resample. The model and the inference rule now use the same
  Gaussian weight. Both previous names for `itemWeight` resolve to
  `RePPL.Distributions.Normal.VarianceLikelihood.itemWeight`.
- `Inference.Memo.compile` can now compile two memo tables when a
  Dirichlet draw in the second table has a symbolic number of lanes.
  One proof can serve several vector sizes. To teach the compiler how
  to substitute into a new operation with one phrase argument, mark
  its substitution theorem with `@[phrase_subst]`. A local registration
  lasts for the enclosing section.
- A script can now use `marginalize! proportions, words` to draw a
  topic from one Dirichlet table and score a word at that topic in
  another. Repeated keys reuse the updated counts. Inspect the same
  choices with `#plan_program! model with delay proportions, delay words`
  even when the dimensions are parameters.
- `likelihood_weighting` builds a weighted sampler from safe probability
  draws and scores. In `Examples.TopicModel`, the same tactic builds a
  sampler for the whole loop or the step of a particle filter with a
  choice of resampling policy.
- `#program` now accepts models and answers with parameters. In
  `Examples.TopicModel`, inspect the saved proof with `#program collapsed`
  or the weighted code with `#program filter` before choosing the sizes
  or the resampling policy. Reusing a parameterized collapse with
  `marginalize using` keeps the notebook's explanation of the plan.
- `RePPL.Inference.Core.Request.via` and `Answer.through` compose a model
  approximation relation with an inference request, keeping the downstream
  sampler and realization proof intact. `RePPL.Probability.Measure.TestBound`
  propagates paired integral error bounds through binds, lists, scores and
  normalization, and `RePPL.Inference.Exact.Forms.MonteCarlo.Approximation`
  with `RePPL.Probability.Measure.Convergence.Ratio` bounds Monte Carlo and
  self-normalized ratio error against a changing reference model.
- `Examples.OrnsteinUhlenbeck`, its guide `Examples/OrnsteinUhlenbeck.md`,
  and the native runner `runtime/church/RunOrnsteinUhlenbeck.lean` certify
  scored Euler inference for a terminal Ornstein–Uhlenbeck diffusion model:
  proving the single-step evidence bias, grid-refinement error bounds, and
  convergence of the self-normalized estimate, and comparing empirical draws
  against the grid predictions.
- The measure-theoretic probability library now lives in the standalone
  `Probability` package (`lib/verification/probability`), replacing
  `RePPL.Probability.*` imports with top-level `Probability.*` modules.
- RePPL is now available under the MIT license. The distribution lists
  third-party code and its licenses in `THIRD_PARTY_NOTICES.md`.
- A standalone checkout builds the library and examples with `lake build`.
  Run `lake exe churchSmoke` in `runtime/church` to check the native
  implementation of a derived Boolean density. On macOS, Lake uses
  `SDKROOT` or asks `xcrun` for the SDK to build and link the native runtime.
- The project page walks through a record linkage model and its verified
  sampler. The downloadable site includes the examples, interactive figures
  and fonts for offline reading, replacing the standalone API manual.
- The HTML paper includes the full manuscript in preparation, with proofs,
  references and all six appendices. The PDF is the earlier LAFI 2027 preprint.
- Exact enumeration now handles runtime categorical choices inside `collect`
  and pattern matches on user-defined data. Delivering a result from a loop
  keeps compiled projections intact. With `valueAt?`, an exact query can read
  its inputs from a supplied environment.
- Marginalization can accumulate evidence about a category shared across
  observations of the same key. `CellFamily.contramap` adapts the observation
  type of an existing conjugate family. `ReadbackPlan.answer` lets an exact
  integral reuse a plan for reconstructing the original model's result.
- The README describes how to program a model, an inference algorithm, and
  the inference prover. It includes installation, build, and test commands
  and links to the inference library and examples.
- `#deliver` can extract a program from a record or pair even when an
  unused field contains a noncomputable choice.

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
