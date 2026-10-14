import RePPL.Ag.Templates.ExactBlock
import RePPL.Ag.Templates.Registry
import RePPL.Ag.Finite.Rows
import Trust.Claim

/-! Exact blocks over a finite context, answered from the evaluator's tables.

`exactBlock` asks two things of a block open in its context: the block's mass,
as a Church value in the context, and draws from the normalized block, open in
that mass. When the block is finite and its context has finitely many values,
the term evaluator computes the block's table at every value of the context
while compiling. The mass premise is then one Church value that selects each
table's total by the context, and the sampler premise is one program that
selects each table's normalized row decoder. Both producers are registered, so
`derive` answers the two holes `exactBlock` opens.

`FiniteContext` lists a context's values and builds the two selections. Its
instances cover every context of Booleans: the empty context, and a Boolean
bound over a finite context.

A context with an interval parameter has no such list. There the row compiler
states the block once as weighted point masses over the context, and
`rowsMass` and `rowsSampler` answer the same two holes from those rows, at a
lower priority, so a Boolean context still takes the evaluator's tables. -/

set_option autoImplicit false

namespace RePPL.Ag.Templates

open RePPL.Ch RePPL.Ch.Semantics RePPL.Ag.Continuous
open Problib.Measure Problib.Probability Problib.Real

/-! ### Results -/

/-- A result type whose values Church code can name: the data a row decoder
quotes them by, and the value it draws where a table has no mass. -/
class FiniteData (ty : Ty) where
  data : Data ty
  fallback : ty.denote Finite.base

instance : FiniteData .unit := ⟨.unit, ()⟩
instance : FiniteData .bool := ⟨.bool, false⟩
instance : FiniteData .atom := ⟨.atom, ""⟩
instance : FiniteData .nat := ⟨.nat, (0 : Nat)⟩
instance {left right : Ty} [FiniteData left] [FiniteData right] :
    FiniteData (.product left right) :=
  ⟨.product FiniteData.data FiniteData.data, (FiniteData.fallback, FiniteData.fallback)⟩

/-! ### Selecting by a Boolean -/

/-- The Boolean at the head of the context, as a sum to case on. -/
def boolSelector {context : Ctx} : (context, 𝔹) ⊢ 𝔹 ⊕ 𝔹 :=
  .ite (.var .head) (.inl (.bool true)) (.inr (.bool false))

theorem boolSelector_pure {context : Ctx} : Pure (boolSelector (context := context)) := rfl

theorem boolSelector_measurable {context : Ctx} (environment : FirstOrderContext context) :
    ValueMeasurable (FirstOrderContext.cons .bool environment) (.sum .bool .bool) boolSelector
      boolSelector_pure :=
  ValueMeasurable.ite (ValueMeasurable.var _ .head)
    (ValueMeasurable.inl .bool (ValueMeasurable.bool _ true))
    (ValueMeasurable.inr .bool (ValueMeasurable.bool _ false))

/-- One of two programs, by the Boolean at the head of the context. -/
def selectBool {context : Ctx} {grade : Grade} {ty : Ty}
    (onTrue onFalse : Code context grade ty) : Code (.bool :: context) grade ty :=
  .sumCases boolSelector ((onTrue.weaken .bool).weaken .bool)
    ((onFalse.weaken .bool).weaken .bool)

/-- The selection's interpretation, from the two programs'. -/
noncomputable def selectBoolInterpretation {context : Ctx}
    {environment : FirstOrderContext context} {grade : Grade} {ty : Ty}
    {result : FirstOrder ty} {onTrue onFalse : Code context grade ty}
    (trueMeaning : Interpretation environment result onTrue)
    (falseMeaning : Interpretation environment result onFalse) :
    Interpretation (FirstOrderContext.cons .bool environment) result
      (selectBool onTrue onFalse) :=
  Interpretation.sumCases .bool .bool boolSelector (boolSelector_measurable environment)
    ((trueMeaning.rename (FirstOrderContext.cons .bool environment) (Renaming.weaken .bool)).rename
      (FirstOrderContext.cons .bool (FirstOrderContext.cons .bool environment))
      (Renaming.weaken .bool))
    ((falseMeaning.rename (FirstOrderContext.cons .bool environment) (Renaming.weaken .bool)).rename
      (FirstOrderContext.cons .bool (FirstOrderContext.cons .bool environment))
      (Renaming.weaken .bool))

/-- At each Boolean the selection is the program it selects. -/
theorem selectBool_apply {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} {result : FirstOrder ty} {onTrue onFalse : Code context grade ty}
    (trueMeaning : Interpretation environment result onTrue)
    (falseMeaning : Interpretation environment result onFalse)
    (value : Bool) (input : Env base context) :
    ⟦selectBoolInterpretation trueMeaning falseMeaning⟧ (value, input) =
      if value then ⟦trueMeaning⟧ input else ⟦falseMeaning⟧ input := by
  cases value
  · change ((falseMeaning.rename (FirstOrderContext.cons .bool environment)
        (Renaming.weaken .bool)).rename
          (FirstOrderContext.cons .bool (FirstOrderContext.cons .bool environment))
          (Renaming.weaken .bool)).meaning.kernel (false, (false, input)) =
      falseMeaning.meaning.kernel input
    rw [Interpretation.rename_apply, Renaming.eval_weaken, Interpretation.rename_apply,
      Renaming.eval_weaken]
  · change ((trueMeaning.rename (FirstOrderContext.cons .bool environment)
        (Renaming.weaken .bool)).rename
          (FirstOrderContext.cons .bool (FirstOrderContext.cons .bool environment))
          (Renaming.weaken .bool)).meaning.kernel (true, (true, input)) =
      trueMeaning.meaning.kernel input
    rw [Interpretation.rename_apply, Renaming.eval_weaken, Interpretation.rename_apply,
      Renaming.eval_weaken]

/-! ### Finite contexts -/

/-- A context with finitely many values: their list, a Church value that names
a rational at each value, and a program that runs a closed program at each
value. -/
class FiniteContext (context : Ctx) where
  /-- Every environment of the term evaluator. -/
  values : List (Env Finite.base context)
  complete : ∀ input, input ∈ values
  /-- Every environment of the semantics is one of them, embedded. -/
  cover : ∀ (environment : FirstOrderContext context) (input : Env base context),
    ∃ exact : Env Finite.base context, Finite.embedEnv environment exact = input
  /-- A rational at each value, as one Church value. -/
  massValue : (Env Finite.base context → NNRat) → (context ⊢ ℝ≥0)
  massPure : ∀ weights, Pure (massValue weights)
  massMeasurable : ∀ (environment : FirstOrderContext context) weights,
    ValueMeasurable environment .nnreal (massValue weights) (massPure weights)
  massEval : ∀ (environment : FirstOrderContext context) weights exact,
    (massValue weights).eval base (massPure weights) (Finite.embedEnv environment exact) =
      base.nnrealLiteral (weights exact)
  /-- A closed program at each value, as one program. -/
  select : {grade : Grade} → {ty : Ty} →
    (Env Finite.base context → Code [] grade ty) → Code context grade ty
  /-- The selection has an interpretation that is, at each value, the selected
  program's. The field is a proposition, so the instances stay computable. -/
  selectSound : ∀ {grade : Grade} {ty : Ty} (environment : FirstOrderContext context)
    (result : FirstOrder ty) (program : Env Finite.base context → Code [] grade ty)
    (meaning : (input : Env Finite.base context) →
      Interpretation FirstOrderContext.nil result (program input)),
    ∃ selected : Interpretation environment result (select program),
      ∀ exact : Env Finite.base context,
        ⟦selected⟧ (Finite.embedEnv environment exact) = ⟦meaning exact⟧ ()

/-- The empty context has one value. -/
instance : FiniteContext [] where
  values := [()]
  complete := fun () => List.mem_singleton.mpr rfl
  cover := fun _ () => ⟨(), rfl⟩
  massValue weights := .nnrat (weights ())
  massPure _ := rfl
  massMeasurable _ weights := ValueMeasurable.nnrat _ (weights ())
  massEval _ _ _ := rfl
  select program := program ()
  selectSound _ _ _ meaning := ⟨meaning (), fun () => rfl⟩

/-- A Boolean over a finite context: each Boolean, with each value below it. -/
instance {rest : Ctx} [FiniteContext rest] : FiniteContext (.bool :: rest) where
  values := [true, false].flatMap fun value =>
    (FiniteContext.values (context := rest)).map fun input => (value, input)
  complete := by
    intro ⟨value, input⟩
    refine List.mem_flatMap.mpr ⟨value, ?_, List.mem_map.mpr
      ⟨input, FiniteContext.complete input, rfl⟩⟩
    cases value <;> simp
  cover environment := by
    intro ⟨value, input⟩
    obtain ⟨exact, law⟩ := FiniteContext.cover environment.2 input
    exact ⟨(value, exact), by rw [← law]; rfl⟩
  massValue weights := .ite (.var .head)
    ((FiniteContext.massValue fun input => weights (true, input)).weaken .bool)
    ((FiniteContext.massValue fun input => weights (false, input)).weaken .bool)
  massPure weights := Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr
    ⟨(Phrase.admitted_rename _ _).trans (FiniteContext.massPure _),
      (Phrase.admitted_rename _ _).trans (FiniteContext.massPure _)⟩⟩
  massMeasurable environment weights := ValueMeasurable.ite
    (ValueMeasurable.var _ .head)
    (ValueMeasurable.rename (FiniteContext.massMeasurable environment.2 _)
      environment (Renaming.weaken .bool))
    (ValueMeasurable.rename (FiniteContext.massMeasurable environment.2 _)
      environment (Renaming.weaken .bool))
  massEval environment weights := by
    intro ⟨value, exact⟩
    cases value
    · change ((FiniteContext.massValue fun input => weights (false, input)).rename
          (Renaming.weaken .bool)).eval base _ (false, Finite.embedEnv environment.2 exact) = _
      rw [Phrase.eval_rename]
      change (FiniteContext.massValue fun input => weights (false, input)).eval base _
        (Renaming.eval base (Renaming.weaken .bool) (false, Finite.embedEnv environment.2 exact)) = _
      rw [Renaming.eval_weaken]
      exact FiniteContext.massEval environment.2 _ exact
    · change ((FiniteContext.massValue fun input => weights (true, input)).rename
          (Renaming.weaken .bool)).eval base _ (true, Finite.embedEnv environment.2 exact) = _
      rw [Phrase.eval_rename]
      change (FiniteContext.massValue fun input => weights (true, input)).eval base _
        (Renaming.eval base (Renaming.weaken .bool) (true, Finite.embedEnv environment.2 exact)) = _
      rw [Renaming.eval_weaken]
      exact FiniteContext.massEval environment.2 _ exact
  select program := selectBool
    (FiniteContext.select fun input => program (true, input))
    (FiniteContext.select fun input => program (false, input))
  selectSound environment result program meaning := by
    obtain ⟨onTrue, trueLaw⟩ := FiniteContext.selectSound environment.2 result _
      fun input => meaning (true, input)
    obtain ⟨onFalse, falseLaw⟩ := FiniteContext.selectSound environment.2 result _
      fun input => meaning (false, input)
    refine ⟨selectBoolInterpretation onTrue onFalse, ?_⟩
    intro ⟨value, exact⟩
    change ⟦selectBoolInterpretation onTrue onFalse⟧
      (value, Finite.embedEnv environment.2 exact) = _
    rw [selectBool_apply]
    cases value
    · exact falseLaw exact
    · exact trueLaw exact

/-- A Boolean test that holds at every listed value holds at each value. -/
theorem FiniteContext.checked {context : Ctx} [FiniteContext context]
    (test : Env Finite.base context → Bool)
    (checked : (FiniteContext.values (context := context)).all test = true)
    (input : Env Finite.base context) : test input = true :=
  List.all_eq_true.mp checked input (FiniteContext.complete input)

/-! ### The tables -/

variable {α : Type} {parameters : Space α} {context : Ctx}
  {environment : FirstOrderContext context} {encoding : Encoding parameters environment}

/-- The block's rational table at one value of its context. -/
def fiberTable {grade : Grade} {ty : Ty} (block : Code context grade ty)
    (input : Env Finite.base context)
    (computed : (Finite.rationalTable? block input).isSome = true) :
    FiniteMeasure (ty.denote Finite.base) :=
  (Finite.rationalTable? block input).get computed

private theorem fiberTable_out {grade : Grade} {ty : Ty} (block : Code context grade ty)
    (input : Env Finite.base context)
    (computed : (Finite.rationalTable? block input).isSome = true) :
    Finite.RationalOut block input (fiberTable block input computed) :=
  Finite.RationalOut.of_rationalTable? (Option.eq_some_of_isSome computed)

private theorem fiberTable_total {grade : Grade} {ty : Ty} {result : FirstOrder ty}
    (block : Code context grade ty) (interpretation : Interpretation environment result block)
    (input : Env Finite.base context)
    (computed : (Finite.rationalTable? block input).isSome = true) :
    ⟦interpretation⟧ (Finite.embedEnv environment input) Set.univ =
      ENNReal.finite (base.nnrealLiteral (fiberTable block input computed).total) := by
  rw [Finite.rationalSound interpretation (fiberTable_out block input computed),
    Finite.embedMeasure, FiniteMeasure.toMeasure_univ, FiniteMeasure.total_map]
  rfl

/-! ### The mass -/

/-- Each table's total, selected by the context. -/
def fiberMass [FiniteContext context] {grade : Grade} {ty : Ty} (block : Code context grade ty)
    (computed : ∀ input, (Finite.rationalTable? block input).isSome = true) :
    context ⊢ ℝ≥0 :=
  FiniteContext.massValue fun input => (fiberTable block input (computed input)).total

/-- At every environment, the selected total is the block's mass. -/
private theorem fiberMass_eval [FiniteContext context] {grade : Grade} {ty : Ty}
    {result : FirstOrder ty} (block : Code context grade ty)
    (computed : ∀ input, (Finite.rationalTable? block input).isSome = true)
    (interpretation : Interpretation environment result block)
    (pure : Pure (fiberMass block computed)) (source : Env base context) :
    ENNReal.finite ((fiberMass block computed).eval base pure source) =
      ⟦interpretation⟧ source Set.univ := by
  obtain ⟨exact, inputLaw⟩ := FiniteContext.cover environment source
  subst inputLaw
  rw [fiberTable_total block interpretation exact (computed exact)]
  exact congrArg ENNReal.finite (FiniteContext.massEval environment
    (fun input => (fiberTable block input (computed input)).total) exact)

/-- The `mass` premise of `exactBlock` for a finite block over a finite context:
the block's total at each value of the context, read from the evaluator's
tables. -/
@[macro_inline, template Rank.exactComputed, trust_claim] def finiteMass [FiniteContext context] {grade : Grade} {ty : Ty}
    {result : FirstOrder ty} {block : Code context grade ty}
    (computed : ∀ input, (Finite.rationalTable? block input).isSome = true := by
      exact FiniteContext.checked _ (by decide +kernel))
    (interpreted : Nonempty (Interpretation environment result block) := by
      exact ⟨Interpretation.ofBuildable _ _ _⟩) :
    Encoded.ChurchIntegralAnswer parameters environment result grade block
      (fun _ => ENNReal.one) encoding where
  exhibit := ⟨fiberMass block computed,
    ⟨FiniteContext.massPure _, FiniteContext.massMeasurable environment _⟩⟩
  ledger := .nil
  holds := by
    obtain ⟨interpretation⟩ := interpreted
    refine law_holds_of interpretation
      ⟨fun parameter => lintegral (⟦interpretation⟧ (encoding.encode parameter))
        (fun _ => ENNReal.one), fun _ => rfl, fun parameter => ?_⟩
    refine (fiberMass_eval block computed interpretation _ (encoding.encode parameter)).trans ?_
    exact ((lintegral_const _ ENNReal.one).trans (ENNReal.one_mul _)).symm

/-! ### The sampler -/

/-- The row decoder of the normalized table at one value of the context. -/
def fiberRow {ty : Ty} [FiniteData ty] {grade : Grade} (block : Code context grade ty)
    (computed : ∀ input, (Finite.rationalTable? block input).isSome = true)
    (input : Env Finite.base context) :
    Except String (Weighted.RowSampler (Table.ofRows (fiberTable block input
      (computed input)).weights)) :=
  Weighted.compileRows FiniteData.data
    (Table.ofRows (fiberTable block input (computed input)).weights) FiniteData.fallback

/-- The decoder at one value, given that it compiles. -/
def fiberSampler {ty : Ty} [FiniteData ty] {grade : Grade} (block : Code context grade ty)
    (computed : ∀ input, (Finite.rationalTable? block input).isSome = true)
    (compiled : ∀ input, (fiberRow block computed input).toOption.isSome = true)
    (input : Env Finite.base context) :
    Weighted.RowSampler (Table.ofRows (fiberTable block input (computed input)).weights) :=
  ((fiberRow block computed input).toOption).get (compiled input)

/-- Each value's decoder, selected by the context. -/
def fiberSelected [FiniteContext context] {ty : Ty} [FiniteData ty] {grade : Grade}
    (block : Code context grade ty)
    (computed : ∀ input, (Finite.rationalTable? block input).isSome = true)
    (compiled : ∀ input, (fiberRow block computed input).toOption.isSome = true) :
    Code context .prob ty :=
  FiniteContext.select fun input => (fiberSampler block computed compiled input).code

/-- A decoder draws from the normalized table it was compiled from. -/
private theorem row_normalized {ty : Ty} (result : FirstOrder ty)
    (raw : FiniteMeasure (ty.denote Finite.base))
    (sampler : Weighted.RowSampler (Table.ofRows raw.weights))
    (decoder : Interpretation FirstOrderContext.nil result sampler.code)
    (nonzero : raw.total ≠ 0)
    (defined : Measure.IsNormalizable (Finite.embedMeasure result raw)) :
    ⟦decoder⟧ () = Measure.normalize (Finite.embedMeasure result raw) defined := by
  let table := Table.ofRows raw.weights
  have tableLaw : table.toMeasure = raw := Table.toMeasure_ofRows _
  have massNonzero : table.toMeasure.total ≠ 0 := by
    rw [tableLaw]
    exact nonzero
  have measures := FiniteMeasure.toMeasure_eq_of_equivalent result.space
    ((sampler.normalized massNonzero).map (Finite.embed result))
  change Finite.embedMeasure result sampler.measure =
    Finite.embedMeasure result (FinitePMF.normalize table.toMeasure massNonzero).measure at measures
  have decoderLaw : ⟦decoder⟧ () = Finite.embedMeasure result sampler.measure :=
    Finite.rationalSound decoder sampler.evaluation
  rw [decoderLaw, measures]
  exact (Finite.embedMeasure_normalize result table.toMeasure massNonzero).trans
    (Measure.normalize_congr (congrArg (Finite.embedMeasure result) tableLaw) _ defined)

/-- At every environment where the block normalizes, a selection that is each
value's decoder draws from the normalized block. -/
private theorem selected_normalized [FiniteContext context] {ty : Ty} [FiniteData ty]
    {grade : Grade} {result : FirstOrder ty} (block : Code context grade ty)
    (computed : ∀ input, (Finite.rationalTable? block input).isSome = true)
    (compiled : ∀ input, (fiberRow block computed input).toOption.isSome = true)
    (decoder : (input : Env Finite.base context) →
      Interpretation FirstOrderContext.nil result (fiberSampler block computed compiled input).code)
    (interpretation : Interpretation environment result block)
    {selection : Code context .prob ty} (selected : Interpretation environment result selection)
    (selectedLaw : ∀ exact : Env Finite.base context,
      ⟦selected⟧ (Finite.embedEnv environment exact) = ⟦decoder exact⟧ ())
    (source : Env base context) (defined : Measure.IsNormalizable (⟦interpretation⟧ source)) :
    ⟦selected⟧ source = Measure.normalize (⟦interpretation⟧ source) defined := by
  obtain ⟨exact, inputLaw⟩ := FiniteContext.cover environment source
  subst inputLaw
  have sourceLaw : ⟦interpretation⟧ (Finite.embedEnv environment exact) =
      Finite.embedMeasure result (fiberTable block exact (computed exact)) :=
    Finite.rationalSound interpretation (fiberTable_out block exact (computed exact))
  have rawDefined : Measure.IsNormalizable
      (Finite.embedMeasure result (fiberTable block exact (computed exact))) :=
    sourceLaw ▸ defined
  have nonzero : (fiberTable block exact (computed exact)).total ≠ 0 := by
    intro zero
    apply rawDefined.nonzero
    rw [Finite.embedMeasure, FiniteMeasure.toMeasure_univ, FiniteMeasure.total_map, zero,
      NNRat.toENNReal_zero]
  rw [selectedLaw exact, Measure.normalize_congr sourceLaw defined rawDefined]
  exact row_normalized result _ (fiberSampler block computed compiled exact) (decoder exact)
    nonzero rawDefined

/-- The `sampler` premise of `exactBlock` for a finite block over a finite
context: at each value of the context, the decoder of the normalized table. -/
@[macro_inline, template Rank.samplerFinite, trust_claim] def finiteSampler [FiniteContext context] {grade : Grade} {ty : Ty}
    [FiniteData ty] {result : FirstOrder ty} {block : Code context grade ty}
    (computed : ∀ input, (Finite.rationalTable? block input).isSome = true := by
      exact FiniteContext.checked _ (by decide +kernel))
    (compiled : ∀ input, (fiberRow block computed input).toOption.isSome = true := by
      exact FiniteContext.checked _ (by decide +kernel))
    (built : ∀ input, Buildable (fiberSampler block computed compiled input).code := by
      exact FiniteContext.checked _ (by decide +kernel))
    (interpreted : Nonempty (Interpretation environment result block) := by
      exact ⟨Interpretation.ofBuildable _ _ _⟩) :
    Answer (churchLawSubject (.nnreal :: context) grade ty)
      ((normalizedRequest (Encoded.churchFamily (Space.product parameters FirstOrder.nnreal.space)
        (FirstOrderContext.cons .nnreal environment) result .prob
          (Encoding.extend .nnreal (inner := encoding)))).pullback
        (familyView (Space.product parameters FirstOrder.nnreal.space)
          (FirstOrderContext.cons .nnreal environment) result
          (Encoding.extend .nnreal (inner := encoding)).encode
          (Encoding.extend .nnreal (inner := encoding)).measurable))
      (block.weaken .nnreal) where
  exhibit := (fiberSelected block computed compiled).weaken .nnreal
  ledger := .nil
  holds := by
    obtain ⟨interpretation⟩ := interpreted
    let decoder := fun input =>
      Interpretation.ofBuildable FirstOrderContext.nil result _ (built input)
    obtain ⟨selected, selectedLaw⟩ : ∃ selected : Interpretation environment result
        (fiberSelected block computed compiled), ∀ exact : Env Finite.base context,
          ⟦selected⟧ (Finite.embedEnv environment exact) = ⟦decoder exact⟧ () :=
      FiniteContext.selectSound environment result _ decoder
    let outer := FirstOrderContext.cons .nnreal environment
    let weakened := interpretation.rename outer (Renaming.weaken .nnreal)
    let delivered := selected.rename outer (Renaming.weaken .nnreal)
    refine law_holds_of weakened ⟨⟦delivered⟧.precomp
        (Encoding.extend .nnreal (inner := encoding)).encode
        (Encoding.extend .nnreal (inner := encoding)).measurable,
      fun point _ defined => ?_, delivered, rfl⟩
    obtain ⟨parameter, mass⟩ := point
    let source := encoding.encode parameter
    have reads : ⟦weakened⟧ (mass, source) = ⟦interpretation⟧ source := by
      change ⟦interpretation⟧ (Renaming.eval base (Renaming.weaken .nnreal) (mass, source)) = _
      rw [Renaming.eval_weaken]
    have draws : ⟦delivered⟧ (mass, source) = ⟦selected⟧ source := by
      change ⟦selected⟧ (Renaming.eval base (Renaming.weaken .nnreal) (mass, source)) = _
      rw [Renaming.eval_weaken]
    change ⟦delivered⟧ (mass, source) = Measure.normalize (⟦weakened⟧ (mass, source)) defined
    rw [draws, Measure.normalize_congr reads defined (reads ▸ defined)]
    exact selected_normalized block computed compiled decoder interpretation selected selectedLaw
      source (reads ▸ defined)

/-- The code `exactBlock` delivers from the two premises: bind the mass once,
then draw from the decoder its context selects. -/
def finiteBlockCode [FiniteContext context] {ty : Ty} [FiniteData ty] {grade : Grade}
    (block : Code context grade ty)
    (computed : ∀ input, (Finite.rationalTable? block input).isSome = true)
    (compiled : ∀ input, (fiberRow block computed input).toOption.isSome = true) :
    Code context .prob (.product ty .nnreal) :=
  blockCode (fiberMass block computed) ((fiberSelected block computed compiled).weaken .nnreal)

/-! ### Symbolic rows over any context

The producers above read one rational table per context value, so their
context must be Booleans. A block over an interval parameter has no such
enumeration. The row compiler states such a block once, as weighted point
masses whose weights and outcomes are Church values over the context, and
`Rows.table_sound` gives their law at every input. `rowsMass` and `rowsSampler`
answer the same two requests from those rows, below the finite-context
producers' priority, so a Boolean context still takes those. -/

section Rows

open RePPL.Ag.Rows (Row RowsFor)

/-! #### Delivery admission

The row compiler bounds the table it builds. The producers below then build
more syntax from that table: the mass sums every weight, the sampler selects a
weight and an outcome per lane with a fallback that repeats the first row, and
`exactBlock` wraps both. `deliveryNodes` is that delivered syntax's node count,
read from the rows' sizes before any of it is built, and `rowsBlockCode_size`
proves it equal to the delivered code's `Phrase.size`. It is a separate metric
from the table's figures. -/

/-- The nodes of the code `exactBlock` delivers from a table's rows. -/
def deliveryNodes {ty : Ty} (table : Rows.Table context ty) : Nat :=
  let first := table.rows.head table.nonempty
  -- The mass: one sum node per row, and the closing zero.
  ((table.rows.map fun row => row.weight.size + 1).sum + 1) +
  -- The categorical over the lane weights: per lane a comparison of the lane
  -- with its index and a choice (four nodes), the fallback, the tabulation,
  -- and the primitive's three nodes.
  ((table.rows.map fun row => row.weight.size + 4).sum + first.weight.size + 4) +
  -- The outcome at the drawn lane, selected the same way.
  ((table.rows.map fun row => row.outcome.size + 4).sum + first.outcome.size) +
  -- The sampler's bind and return, and `exactBlock`'s seven nodes around both.
  2 + 7

/-- Admit a table for delivery: its delivered code must fit the node budget. -/
def admitDelivery {ty : Ty} (limits : Rows.Limits) (table : Rows.Table context ty) :
    Except Rows.Refusal (Rows.Table context ty) :=
  if deliveryNodes table ≤ limits.nodes then .ok table
  else .error (.nodes (deliveryNodes table) limits.nodes)

/-- Compile a block's rows and admit their delivery, within one set of
budgets. -/
def rowsAdmit? {grade : Grade} {ty : Ty} (limits : Rows.Limits) (block : Code context grade ty) :
    Except Rows.Refusal (Rows.Table context ty) :=
  match Rows.compile? limits block with
  | .error refusal => .error refusal
  | .ok table => admitDelivery limits table

theorem rowsAdmit?_compiled {grade : Grade} {ty : Ty} {limits : Rows.Limits}
    {block : Code context grade ty} {table : Rows.Table context ty}
    (admitted : rowsAdmit? limits block = .ok table) : Rows.compile? limits block = .ok table := by
  unfold rowsAdmit? admitDelivery at admitted
  split at admitted
  · cases admitted
  · rename_i built compiled
    split at admitted
    · cases admitted
      exact compiled
    · cases admitted

private theorem ok_get {ε α : Type} : {outcome : Except ε α} →
    (answered : outcome.toOption.isSome = true) → outcome = .ok (outcome.toOption.get answered)
  | .ok _, _ => rfl
  | .error _, answered => by cases answered

/-- The block's rows at the compiler's default budgets, admitted for
delivery. -/
abbrev rowsOf {grade : Grade} {ty : Ty} (block : Code context grade ty)
    (admitted : (rowsAdmit? {} block).toOption.isSome = true) : Rows.Table context ty :=
  (rowsAdmit? {} block).toOption.get admitted

/-- The admitted rows' law at every outer input. -/
theorem rowsOf_sound {grade : Grade} {ty : Ty} (block : Code context grade ty)
    (admitted : (rowsAdmit? {} block).toOption.isSome = true)
    (environment : FirstOrderContext context) (result : FirstOrder ty) :
    RowsFor environment result block (rowsOf block admitted) :=
  Rows.compile?_sound (rowsAdmit?_compiled (ok_get admitted)) environment result

/-! #### The mass -/

/-- The Church sum of the rows' weights. -/
def rowsTotal {ty : Ty} : List (Row context ty) → (context ⊢ ℝ≥0)
  | [] => .nnrat 0
  | row :: rest => .nnrealAdd row.weight (rowsTotal rest)

theorem rowsTotal_pure {ty : Ty} : (rows : List (Row context ty)) → Pure (rowsTotal rows)
  | [] => rfl
  | row :: rest => Bool.and_eq_true_iff.mpr ⟨row.weightPure, rowsTotal_pure rest⟩

/-- The Church sum is the rows' total mass. -/
theorem rowsTotal_eval {ty : Ty} (result : FirstOrder ty) (input : Env base context) :
    (rows : List (Row context ty)) →
    ENNReal.finite ((rowsTotal rows).eval base (rowsTotal_pure rows) input) =
      Measure.listSum (rows.map fun row => row.measure result input) Set.univ
  | [] => by
      change ENNReal.finite (base.nnrealLiteral 0) = Measure.zero _ Set.univ
      rw [Measure.zero_apply]
      exact congrArg ENNReal.finite NNReal.ofRat_zero
  | row :: rest => by
      change ENNReal.finite (base.nnrealAdd _ _) =
        Measure.add (row.measure result input) _ Set.univ
      rw [Measure.add_apply_measurable _ _ (Space.univ _), ← rowsTotal_eval result input rest]
      unfold Row.measure
      rw [Measure.smul_apply_measurable _ _ (Space.univ _), Measure.dirac_apply_univ,
        ENNReal.mul_one]
      rfl

private theorem rowsMass_eval {grade : Grade} {ty : Ty} {result : FirstOrder ty}
    (block : Code context grade ty)
    (admitted : (rowsAdmit? {} block).toOption.isSome = true)
    (interpretation : Interpretation environment result block) (input : Env base context) :
    ENNReal.finite ((rowsTotal (rowsOf block admitted).rows).eval base (rowsTotal_pure _) input) =
      ⟦interpretation⟧ input Set.univ := by
  rw [rowsTotal_eval result input]
  change Rows.Table.measure result (rowsOf block admitted) input Set.univ =
    interpretation.meaning.kernel input Set.univ
  rw [rowsOf_sound block admitted environment result interpretation.meaning
    interpretation.derivation input]

private theorem rowsTotal_measurable {grade : Grade} {ty : Ty} {result : FirstOrder ty}
    (block : Code context grade ty)
    (admitted : (rowsAdmit? {} block).toOption.isSome = true)
    (interpretation : Interpretation environment result block) :
    ValueMeasurable environment .nnreal (rowsTotal (rowsOf block admitted).rows)
      (rowsTotal_pure _) := by
  apply Problib.Inference.weight_measurable_of_finite
  rw [show (fun input => ENNReal.finite ((rowsTotal (rowsOf block admitted).rows).eval base
      (rowsTotal_pure _) input)) = fun input => ⟦interpretation⟧ input Set.univ from
    funext (rowsMass_eval block admitted interpretation)]
  exact interpretation.meaning.kernel.measurable (Space.univ _)

/-- The `mass` premise of `exactBlock` for any block the row compiler answers:
the Church sum of its row weights, one value over the whole context. -/
@[macro_inline, template Rank.exactRows, trust_claim] def rowsMass {grade : Grade} {ty : Ty}
    {result : FirstOrder ty} {block : Code context grade ty}
    (admitted : (rowsAdmit? {} block).toOption.isSome = true := by decide +kernel)
    (interpreted : Nonempty (Interpretation environment result block) := by
      exact ⟨Interpretation.ofBuildable _ _ _⟩) :
    Encoded.ChurchIntegralAnswer parameters environment result grade block
      (fun _ => ENNReal.one) encoding where
  exhibit := ⟨rowsTotal (rowsOf block admitted).rows,
    ⟨rowsTotal_pure _, interpreted.elim fun interpretation =>
      rowsTotal_measurable block admitted interpretation⟩⟩
  ledger := .nil
  holds := by
    obtain ⟨interpretation⟩ := interpreted
    refine law_holds_of interpretation
      ⟨fun parameter => lintegral (⟦interpretation⟧ (encoding.encode parameter))
        (fun _ => ENNReal.one), fun _ => rfl, fun parameter => ?_⟩
    refine (rowsMass_eval block admitted interpretation (encoding.encode parameter)).trans ?_
    exact ((lintegral_const _ ENNReal.one).trans (ENNReal.one_mul _)).symm

/-! #### The sampler -/

/-- The value each lane of `[count]` reads: the picked value of the row at the
lane's position, counting from `offset`. -/
def laneSelect {ty τ : Ty} (count : Nat) (pick : Row context ty → (context ⊢ τ))
    (fallback : context ⊢ τ) :
    (rows : List (Row context ty)) → (offset : Nat) → offset + rows.length = count →
      Phrase (.index [count] :: context) (.val τ)
  | [], _, _ => fallback.rename (Renaming.weaken _)
  | row :: rest, offset, fits =>
      .ite (.indexEq (.var .head)
          (.literal (.index [count]) (⟨offset, by simp at fits; omega⟩, ())))
        ((pick row).rename (Renaming.weaken _))
        (laneSelect count pick fallback rest (offset + 1) (by simp at fits; omega))

theorem laneSelect_pure {ty τ : Ty} (count : Nat) (pick : Row context ty → (context ⊢ τ))
    (picked : ∀ row, Pure (pick row)) (fallback : context ⊢ τ) (fallbackPure : Pure fallback) :
    (rows : List (Row context ty)) → (offset : Nat) → (fits : offset + rows.length = count) →
      Pure (laneSelect count pick fallback rows offset fits)
  | [], _, _ => (fallback.admitted_rename _).trans fallbackPure
  | row :: rest, offset, _ =>
      Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr
        ⟨((pick row).admitted_rename _).trans (picked row),
          laneSelect_pure count pick picked fallback fallbackPure rest (offset + 1) _⟩⟩

private theorem rename_weaken_eval {τ bound : Ty} (value : context ⊢ τ)
    (pure : Pure (value.rename (Renaming.weaken bound))) (extra : bound.denote base)
    (input : Env base context) :
    (value.rename (Renaming.weaken bound)).eval base pure (extra, input) =
      value.eval base ((value.admitted_rename _).symm.trans pure) input := by
  rw [Phrase.eval_rename]
  simp only [JDen.comap, Renaming.eval_weaken]

/-- A lane reads the row at its position. -/
theorem laneSelect_eval {ty τ : Ty} (count : Nat) (pick : Row context ty → (context ⊢ τ))
    (picked : ∀ row, Pure (pick row)) (fallback : context ⊢ τ) (fallbackPure : Pure fallback)
    (input : Env base context) (lane : Fin count) :
    (rows : List (Row context ty)) → (offset : Nat) → (fits : offset + rows.length = count) →
      (above : offset ≤ lane.val) →
      (laneSelect count pick fallback rows offset fits).eval base
          (laneSelect_pure count pick picked fallback fallbackPure rows offset fits)
          ((lane, ()), input) =
        (pick (rows[lane.val - offset]'(by have := lane.isLt; omega))).eval base (picked _) input
  | [], offset, fits, above => absurd lane.isLt (by simp at fits; omega)
  | row :: rest, offset, fits, above => by
      simp only [laneSelect, Phrase.eval]
      split
      · rename_i selected
        have here : lane.val = offset := by
          have equal := Shape.indexEqual_iff.mp selected
          exact congrArg (fun index : Shape.Index [count] => index.1.val) equal
        have chosen : (row :: rest)[lane.val - offset]'(by have := lane.isLt; omega) = row := by
          simp [here]
        rw [chosen, rename_weaken_eval]
      · rename_i skipped
        have later : lane.val ≠ offset := by
          intro here
          have equal : ((lane, ()) : Shape.Index [count]) = (⟨offset, by omega⟩, ()) :=
            Prod.ext (Fin.ext here) rfl
          rw [Shape.indexEqual_iff.mpr equal] at skipped
          cases skipped
        have chosen : (row :: rest)[lane.val - offset]'(by have := lane.isLt; omega) =
            rest[lane.val - (offset + 1)]'(by have := lane.isLt; simp at fits; omega) := by
          have shift : lane.val - offset = lane.val - (offset + 1) + 1 := by omega
          simp only [shift, List.getElem_cons_succ]
        rw [chosen]
        exact laneSelect_eval count pick picked fallback fallbackPure input lane rest (offset + 1)
          _ (by omega)

/-- A table's rows are a nonzero count of lanes. -/
instance rows_nonzero {ty : Ty} (table : Rows.Table context ty) : NeZero table.rows.length :=
  ⟨fun zero => table.nonempty (List.eq_nil_of_length_eq_zero zero)⟩

/-- The row weights, one lane each. -/
def laneWeights {ty : Ty} (table : Rows.Table context ty) :
    Phrase context (.val (.tensor [table.rows.length] .nnreal)) :=
  .tabulate (laneSelect table.rows.length (·.weight) (table.rows.head table.nonempty).weight
    table.rows 0 (Nat.zero_add _))

/-- The outcome of the row at the drawn lane. -/
def laneOutcome {ty : Ty} (table : Rows.Table context ty) :
    Phrase (.index [table.rows.length] :: context) (.val ty) :=
  laneSelect table.rows.length (·.outcome) (table.rows.head table.nonempty).outcome
    table.rows 0 (Nat.zero_add _)

/-- Draw a row by its weight, uniformly at total weight zero, and return its
outcome. The draw is not marked positive: at zero total it answers. -/
def rowsSamplerCode {ty : Ty} (table : Rows.Table context ty) : Code context .prob ty :=
  .bind (@Code.categorical _ _ (rows_nonzero table) (laneWeights table) false)
    (.ret (laneOutcome table))

private theorem flatMap_single {α β : Type} (function : α → β) :
    (items : List α) → items.flatMap (fun item => [function item]) = items.map function
  | [] => rfl
  | item :: rest => by
      rw [List.flatMap_cons, flatMap_single function rest]
      rfl

/-- The lanes of `[n]` list the rows in order. -/
private theorem enumerate_rows {β : Type} {ty : Ty} (rows : List (Row context ty))
    (laneValue : Shape.Index [rows.length] → β) (rowValue : Row context ty → β)
    (reads : ∀ lane : Fin rows.length, laneValue (lane, ()) = rowValue rows[lane.val]) :
    (Shape.enumerate [rows.length]).map laneValue = rows.map rowValue := by
  have flat : Shape.enumerate [rows.length] =
      (List.finRange rows.length).map fun lane => (lane, ()) :=
    flatMap_single (fun lane => (lane, ())) _
  rw [flat, List.map_map]
  apply List.ext_getElem (by simp)
  intro position first second
  simp only [List.getElem_map, List.getElem_finRange, Function.comp]
  exact reads _

/-- The rows' total weight, as one nonnegative real. -/
noncomputable def weightTotal {ty : Ty} (rows : List (Row context ty)) (input : Env base context) :
    NNReal :=
  NNReal.additiveLaws.listSum (rows.map fun row => row.weight.eval base row.weightPure input)

private theorem weightTotal_mass {ty : Ty} (result : FirstOrder ty) (input : Env base context) :
    (rows : List (Row context ty)) →
    Measure.listSum (rows.map fun row => row.measure result input) Set.univ =
      ENNReal.finite (weightTotal rows input)
  | [] => by
      change Measure.zero _ Set.univ = _
      rw [Measure.zero_apply]
      rfl
  | row :: rest => by
      change Measure.add (row.measure result input) _ Set.univ = _
      rw [Measure.add_apply_measurable _ _ (Space.univ _), weightTotal_mass result input rest]
      unfold Row.measure
      rw [Measure.smul_apply_measurable _ _ (Space.univ _), Measure.dirac_apply_univ,
        ENNReal.mul_one]
      rfl

/-- At a positive row total, the sampler draws from the normalized rows. At
zero total the normalized request asks nothing, and the draw is uniform over
the rows. -/
theorem rowsSampler_law {ty : Ty} (result : FirstOrder ty) (table : Rows.Table context ty)
    (sampler : Interpretation environment result (rowsSamplerCode table))
    (input : Env base context) (defined : Measure.IsNormalizable (table.measure result input)) :
    ⟦sampler⟧ input = Measure.normalize (table.measure result input) defined := by
  have total := weightTotal_mass result input table.rows
  have positive : weightTotal table.rows input ≠ NNReal.zero := by
    intro zero
    apply defined.nonzero
    change Measure.listSum _ Set.univ = _
    rw [total, zero]
    rfl
  obtain ⟨_, sourceMeaning, continuationMeaning, sourceDerivation, continuationDerivation,
    equal⟩ := sampler.derivation
  obtain ⟨weightsPure, weightsMeasurable, sourceKernel⟩ := sourceDerivation
  obtain ⟨outcomePure, outcomeMeasurable, continuationKernel⟩ := continuationDerivation
  have weightReads : ∀ lane : Fin table.rows.length,
      (laneWeights table).eval base weightsPure input (lane, ()) =
        table.rows[lane.val].weight.eval base table.rows[lane.val].weightPure input :=
    fun lane => laneSelect_eval table.rows.length (·.weight) (·.weightPure) _
      (table.rows.head table.nonempty).weightPure input lane table.rows 0 (Nat.zero_add _)
      (Nat.zero_le _)
  have outcomeReads : ∀ lane : Fin table.rows.length,
      (laneOutcome table).eval base outcomePure ((lane, ()), input) =
        table.rows[lane.val].outcome.eval base table.rows[lane.val].outcomePure input :=
    fun lane => laneSelect_eval table.rows.length (·.outcome) (·.outcomePure) _
      (table.rows.head table.nonempty).outcomePure input lane table.rows 0 (Nat.zero_add _)
      (Nat.zero_le _)
  have lanesTotal : NNReal.additiveLaws.listSum ((Shape.enumerate [table.rows.length]).map
      ((laneWeights table).eval base weightsPure input)) = weightTotal table.rows input :=
    congrArg NNReal.additiveLaws.listSum
      (enumerate_rows table.rows _ (fun row => row.weight.eval base row.weightPure input)
        weightReads)
  have lanesPositive : laneTotal table.rows.length ((laneWeights table).eval base weightsPure input)
      ≠ NNReal.zero := by
    unfold laneTotal
    rw [show (indexLanes table.rows.length).list = Shape.enumerate [table.rows.length] from rfl,
      lanesTotal]
    exact positive
  symm
  apply Measure.normalize_eq_of_smul_eq
  change Measure.smul (Measure.listSum _ Set.univ) (sampler.meaning.kernel input) = _
  rw [total, equal, Meaning.bind_apply, sourceKernel, Meaning.categorical_apply,
    laneDraw_positive _ _ lanesPositive]
  unfold Problib.Analysis.categorical
  rw [show (indexLanes table.rows.length).list = Shape.enumerate [table.rows.length] from rfl,
    Rows.listSum_bind, List.map_map,
    enumerate_rows table.rows _ (fun row => Measure.smul
      (ENNReal.finite (NNReal.div (row.weight.eval base row.weightPure input)
        (weightTotal table.rows input)))
      (Measure.dirac result.space (row.outcome.eval base row.outcomePure input))) ?reads]
  · rw [Rows.smul_listSum, List.map_map]
    unfold Rows.Table.measure
    congr 1
    apply List.map_congr_left
    intro row _
    simp only [Function.comp]
    rw [Measure.smul_smul, ENNReal.finite_mul_finite, NNReal.mul_div_cancel _ positive]
    rfl
  case reads =>
    intro lane
    simp only [Function.comp, Measure.smul_bind]
    rw [continuationKernel]
    erw [Measure.dirac_bind]
    rw [Kernel.precomp_apply]
    change Measure.smul _ (Measure.dirac result.space
      ((laneOutcome table).eval base outcomePure ((lane, ()), input))) = _
    rw [outcomeReads lane]
    unfold Problib.Analysis.categoricalShare
    rw [weightReads lane, lanesTotal]

/-- The `sampler` premise of `exactBlock` for any block the row compiler
answers: a categorical draw over the row weights, then the drawn row's
outcome. -/
@[macro_inline, template Rank.samplerRows, trust_claim] def rowsSampler {grade : Grade} {ty : Ty}
    {result : FirstOrder ty} {block : Code context grade ty}
    (admitted : (rowsAdmit? {} block).toOption.isSome = true := by decide +kernel)
    (built : Buildable (rowsSamplerCode (rowsOf block admitted)) := by decide +kernel)
    (interpreted : Nonempty (Interpretation environment result block) := by
      exact ⟨Interpretation.ofBuildable _ _ _⟩) :
    Answer (churchLawSubject (.nnreal :: context) grade ty)
      ((normalizedRequest (Encoded.churchFamily (Space.product parameters FirstOrder.nnreal.space)
        (FirstOrderContext.cons .nnreal environment) result .prob
          (Encoding.extend .nnreal (inner := encoding)))).pullback
        (familyView (Space.product parameters FirstOrder.nnreal.space)
          (FirstOrderContext.cons .nnreal environment) result
          (Encoding.extend .nnreal (inner := encoding)).encode
          (Encoding.extend .nnreal (inner := encoding)).measurable))
      (block.weaken .nnreal) where
  exhibit := (rowsSamplerCode (rowsOf block admitted)).weaken .nnreal
  ledger := .nil
  holds := by
    obtain ⟨interpretation⟩ := interpreted
    let selected := Interpretation.ofBuildable environment result _ built
    let outer := FirstOrderContext.cons .nnreal environment
    let weakened := interpretation.rename outer (Renaming.weaken .nnreal)
    let delivered := selected.rename outer (Renaming.weaken .nnreal)
    refine law_holds_of weakened ⟨⟦delivered⟧.precomp
        (Encoding.extend .nnreal (inner := encoding)).encode
        (Encoding.extend .nnreal (inner := encoding)).measurable,
      fun point _ defined => ?_, delivered, rfl⟩
    obtain ⟨parameter, mass⟩ := point
    let source := encoding.encode parameter
    have reads : ⟦weakened⟧ (mass, source) = ⟦interpretation⟧ source := by
      change ⟦interpretation⟧ (Renaming.eval base (Renaming.weaken .nnreal) (mass, source)) = _
      rw [Renaming.eval_weaken]
    have draws : ⟦delivered⟧ (mass, source) = ⟦selected⟧ source := by
      change ⟦selected⟧ (Renaming.eval base (Renaming.weaken .nnreal) (mass, source)) = _
      rw [Renaming.eval_weaken]
    have law : ⟦interpretation⟧ source = (rowsOf block admitted).measure result source :=
      rowsOf_sound block admitted environment result interpretation.meaning
        interpretation.derivation source
    change ⟦delivered⟧ (mass, source) = Measure.normalize (⟦weakened⟧ (mass, source)) defined
    rw [draws, Measure.normalize_congr reads defined (reads ▸ defined),
      Measure.normalize_congr law (reads ▸ defined) (law ▸ reads ▸ defined)]
    exact rowsSampler_law result _ selected source _

/-- The code `exactBlock` delivers from the row premises. -/
def rowsBlockCode {grade : Grade} {ty : Ty} (block : Code context grade ty)
    (admitted : (rowsAdmit? {} block).toOption.isSome = true) :
    Code context .prob (.product ty .nnreal) :=
  blockCode (rowsTotal (rowsOf block admitted).rows)
    ((rowsSamplerCode (rowsOf block admitted)).weaken .nnreal)

/-! #### The delivered size -/

theorem rowsTotal_size {ty : Ty} : (rows : List (Row context ty)) →
    (rowsTotal rows).size = (rows.map fun row => row.weight.size + 1).sum + 1
  | [] => rfl
  | row :: rest => by
      simp only [rowsTotal, Phrase.size, rowsTotal_size rest, List.map_cons, List.sum_cons]
      omega

theorem laneSelect_size {ty τ : Ty} (count : Nat) (pick : Row context ty → (context ⊢ τ))
    (fallback : context ⊢ τ) : (rows : List (Row context ty)) → (offset : Nat) →
      (fits : offset + rows.length = count) →
      (laneSelect count pick fallback rows offset fits).size =
        (rows.map fun row => (pick row).size + 4).sum + fallback.size
  | [], _, _ => by
      simp only [laneSelect, Phrase.size_rename, List.map_nil, List.sum_nil, Nat.zero_add]
  | row :: rest, offset, fits => by
      simp only [laneSelect, Phrase.size, Phrase.size_rename,
        laneSelect_size count pick fallback rest, List.map_cons, List.sum_cons]
      omega

/-- The delivery metric is the delivered code's size. -/
theorem rowsBlockCode_size {grade : Grade} {ty : Ty} (block : Code context grade ty)
    (admitted : (rowsAdmit? {} block).toOption.isSome = true) :
    (rowsBlockCode block admitted).size = deliveryNodes (rowsOf block admitted) := by
  simp only [rowsBlockCode, blockCode, rowsSamplerCode, laneWeights, laneOutcome,
    Code.categorical, Phrase.weaken, Phrase.size, Phrase.size_rename, rowsTotal_size,
    laneSelect_size, deliveryNodes]
  omega

end Rows

end RePPL.Ag.Templates
