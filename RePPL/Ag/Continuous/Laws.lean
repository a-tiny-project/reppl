import RePPL.Ag.Continuous.Registry
import RePPL.Ag.Continuous.LawAttr
import RePPL.Ch.Semantics.Conditioning
import RePPL.Ch.Semantics.Superpose
import RePPL.Ch.Semantics.Memo
import RePPL.Ch.Semantics.CountableMemo
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! One simp set for the continuous fragment's semantic equations.

A registered summary is proved once. Everything after it cuts to the summary
instead of re-deriving the measure, so the proof of the summary itself is the
only place a rule author meets raw semantics. That proof has the same shape
every time: replay the program's structure, then replace each semantic
combinator by the measure it denotes. `church_semantics` collects the equations
that do the replacing, so the author writes `simp [church_semantics]` rather
than naming eight lemmas from three modules.

`derive` uses the same set as its last resort on a residual equation. A goal it
cannot cut to a summary and cannot fill from a plan is left to the equations
themselves, which closes the goals that are true by unfolding alone.

Two clauses stay out of the set. `build?_bind` and `build?_sumCases` read a
carrier off an intermediate type that their left-hand side does not mention, so
simp has no way to choose one. A concrete program needs neither: its
intermediate types are closed terms, the carrier lookup reduces, and the
surrounding `build?` equations fire as they stand. A program with an abstract
intermediate type is rewritten with the two named theorems, which take the
carrier as an argument.

A superposition and a memoizer each have two readings in the set. A
superposition over the naturals is a countable sum of its branches, and one over
the booleans is the sum of two, which is the finite `table?_superpose_bool` arm
term for term. The general `superpose_apply` forms stay out: their right side
matches on the enumeration's answer at each position, so they overlap the two
specialized forms and close nothing at an unknown index. `superpose_nat_mass`
is a statement about a measured region rather than a kernel, and `le_superpose`
is an inequality.

A memoizer at a countable key denotes a table law, read through
`Interpretation.mem_coordinate` one key at a time and, at a Boolean result,
through `Interpretation.mem_lazy` one sparse query at a time. A memoizer written with
`FiniteKey.memo` is the finite-key desugaring instead: the whole table is drawn
up front and read by a value. That reading stays a rewrite, because a tensor
table lowers natively and enumerates exactly, and the set carries its
unfolding: `memo_expands`, the lookup `FiniteKey.read`, and `read_shared`.
`FiniteKey.read_bool_recovers` stays out. It states the table's type as a
product where `read` expects `FiniteKey.table`, which agree only past the
transparency simp matches at, so the rule cannot fire on any goal, its own
statement included. Unfolding `read` reaches the same conclusion.
-/

set_option autoImplicit false

namespace RePPL.Ch

attribute [church_semantics] Phrase.eval Var.get

attribute [church_semantics] Uniform FiniteKey.memo_expands FiniteKey.read FiniteKey.read_shared

end RePPL.Ch

namespace RePPL.Ch.Semantics

/-! Two semantic equations the fold's module does not state. A memoizer
descends into its body at its table's result carrier, and grade inclusion
leaves the source kernel unchanged. Both hold by definition. -/

@[trust_claim] theorem build?_mem {context : Ctx} {ty result : Ty} {environment : FirstOrderContext context}
    {resultType : FirstOrder (ty% ty → result)} (key : Key ty)
    (body : (context, ty) ⊢ Prob result) :
    Interpretation.build? environment resultType (.mem key body) =
      (Interpretation.build? (FirstOrderContext.cons key.countable.firstOrder environment)
        resultType.memo_result body).map (Interpretation.mem key) := rfl

@[trust_claim] theorem Meaning.lift_apply {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} (source : Meaning environment result .prob)
    (input : Env base context) : source.lift.kernel input = source.kernel input := rfl

@[trust_claim] theorem Interpretation.lift_apply {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {source : context ⊢ Prob ty} (interpretation : Interpretation environment result source)
    (input : Env base context) : ⟦interpretation.lift⟧ input = ⟦interpretation⟧ input := rfl

/-- Normalization at one input is measure normalization there. The law names
normalizability at that input, which readiness already gives. -/
@[trust_claim] theorem Interpretation.normalize_apply {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {source : context ⊢ Measure ty} (interpretation : Interpretation environment result source)
    (ready : interpretation.meaning.NormalizeReady) (input : Env base context)
    (defined : Problib.Measure.Measure.IsNormalizable (⟦interpretation⟧ input)) :
    ⟦interpretation.normalize ready⟧ input =
      Problib.Measure.Measure.normalize (⟦interpretation⟧ input) defined :=
  Meaning.normalize_apply interpretation.meaning ready input

/-- The empty context has its carrier. Stated as a theorem so its type reads
`FirstOrderContext []` at every transparency, which `True.intro` does not. -/
@[trust_claim] theorem FirstOrderContext.nil : FirstOrderContext [] := True.intro

/-- Normalizability is a fact about the kernel, so it moves between any two
derivations of one program. The fold's replay uses it to restate a `normalize`
node's premise against the interpretation it replays to. -/
@[trust_claim] theorem normalizable_transport {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {source : context ⊢ Measure ty} (known target : Interpretation environment result source)
    (defined : ∀ input, Problib.Measure.Measure.IsNormalizable (known.meaning.kernel input)) :
    ∀ input, Problib.Measure.Measure.IsNormalizable (target.meaning.kernel input) :=
  fun input => Interpretation.unique known target ▸ defined input

/-- Readiness is a fact about the kernel too. The replay restates a
`normalize` node's readiness against the interpretation it replays to. -/
@[trust_claim] theorem ready_transport {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {source : context ⊢ Measure ty} (known target : Interpretation environment result source)
    (ready : known.meaning.NormalizeReady) : target.meaning.NormalizeReady :=
  normalizable_transport known target ready

/-- A lifted probability source has mass one, so a `normalize` over it is
defined. This is the registry's normalizability rule for `lift`. -/
@[church, trust_claim]
theorem lift_normalizable {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {source : context ⊢ Prob ty}
    (premise : (Interpretation.build? environment result source.lift).Premise)
    (input : Env base context) :
    Problib.Measure.Measure.IsNormalizable
      (⟦Interpretation.built environment result source.lift premise⟧ input) :=
  ((Interpretation.built environment result source premise).probability input).to_normalizable

attribute [church_semantics]
  Meaning.bind_apply
  Meaning.sumCases_apply
  Meaning.score_apply
  Interpretation.normalize_apply
  Meaning.uniform_apply
  Interpretation.uniform_apply
  denote_unit
  denote_bool
  denote_atom
  denote_nat
  denote_real
  denote_nnreal
  denote_unitInterval
  denote_index
  nnrealLiteral_finite
  FirstOrder.unit_space
  FirstOrder.bool_space
  FirstOrder.atom_space
  FirstOrder.nat_space
  FirstOrder.real_space
  FirstOrder.nnreal_space
  FirstOrder.unitInterval_space
  FirstOrder.index_space
  Interpretation.bind_ret_apply
  Interpretation.bind_realFn_apply
  Interpretation.realFn_bind_apply
  Interpretation.score_ret_apply
  Interpretation.condition_apply
  Interpretation.uniformReal_law
  uniform_threshold
  build?_ret
  build?_realFn
  build?_uniform
  build?_lift
  build?_score
  build?_normalize
  build?_superpose
  build?_mem
  Meaning.lift_apply
  Interpretation.lift_apply
  Meaning.superpose_nat
  Meaning.superpose_bool
  Interpretation.superpose_nat_apply
  Interpretation.superpose_bool_apply
  Interpretation.mem_coordinate
  Interpretation.mem_lazy

end RePPL.Ch.Semantics

/-! The law side's readings, in their own set: each reads a first-order
interpretation's kernel at one constructor, and every argument it takes that is
not a proposition is named by its left side. -/

attribute [church_law]
  RePPL.Ch.HigherOrder.FirstOrderInterpretation.kernel_ret_apply
  RePPL.Ch.HigherOrder.FirstOrderInterpretation.kernel_bind_apply
  RePPL.Ch.HigherOrder.FirstOrderInterpretation.kernel_lift_apply
  RePPL.Ch.HigherOrder.FirstOrderInterpretation.kernel_score_apply
  RePPL.Ch.HigherOrder.FirstOrderInterpretation.kernel_uniform_apply
  RePPL.Ch.HigherOrder.FirstOrderInterpretation.kernel_realFn_apply

/-! A library normal form the Church equations land on: a constant density is a
scalar multiple of the measure it weighs. -/

attribute [church_semantics] Problib.Measure.Measure.withDensity_const
