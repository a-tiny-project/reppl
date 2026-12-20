module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Meaning.Measurable.List

public import RePPL.Ch.Meaning.Measurable.Substitution

public import RePPL.Inference.ADEV.Dual
public import RePPL.Ch.Meaning.Measurable.ValueEvidence
public import RePPL.Ch.Meaning.FirstOrder.Values
public import RePPL.Ch.Syntax.Core
meta import Trust.Claim

@[expose] public section

/-! The generated program of the continuous ADEV fold, with its interpretation.

For source code `c : Code Γ g τ` the fold generates one direct-style program
`dualCtx Γ ⊢ Prob (dualTy τ × Jet)`. It draws the dual of the result
together with the jet of the weight the source accumulated on the way, so the
program is a probability program whatever the grade of its source. A `score`
contributes the jet of its weight, a `bind` multiplies the two weight jets
with the product rule, and a normalization divides the weight jet by a supplied
jet of the source's mass. The generated code does not depend on the
continuation of its source, so each code index has one generated program, as
the appendix's `AdevCode(i)` asks.

`Generated` packages the program with an `FirstOrderInterpretation` of it, built
together: each combinator below takes the generated children and returns the
parent with its derivation. No combinator states what the program estimates.
That is the fold's relation, and its rules state their premises against it.

The generated values are dual values. A source value's purity gives its dual's
(`Dual.Core.dualValue_pure`), and purity is all a site asks of a value: the
meaning of a pure value is a morphism, so its measurability on first-order
carriers follows (`Evidence.valueMeasurable`).
-/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Code

open Probability.Measure Probability.Measure.Real Probability.Real
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Meaning.Space.ValueMeasurable RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Space RePPL.Ch.Syntax.FirstOrderDecision
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

/-! ### Purity of dual values -/

/-- The carrier of a jet. -/
abbrev jetFirstOrder : FirstOrder Dual.Core.Jet := .product (.real .all) (.real .all)

/-- A beta redex is pure when its body and its argument are, at total types. -/
theorem unary_pure {context : Ctx} {argument result : Ty} {body : (context, argument) ⊢ result}
    {value : context ⊢ argument} (argumentTotal : argument.total = true)
    (resultTotal : result.total = true) (bodyPure : Pure body) (valuePure : Pure value) :
    Pure (Dual.Core.unary body value) :=
  Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr
        ⟨argumentTotal, Bool.and_eq_true_iff.mpr ⟨resultTotal, bodyPure⟩⟩,
      valuePure⟩

/-- A binary jet site is pure when its body and both operands are, at total
types. -/
theorem binary_pure {context : Ctx} {left right result : Ty}
    {body : (context, left × right) ⊢ result} {leftValue : context ⊢ left}
    {rightValue : context ⊢ right} (leftTotal : left.total = true)
    (rightTotal : right.total = true) (resultTotal : result.total = true)
    (bodyPure : Pure body) (leftPure : Pure leftValue) (rightPure : Pure rightValue) :
    Pure (Dual.Core.binary body leftValue rightValue) :=
  unary_pure (argument := ty% left × right) (Bool.and_eq_true_iff.mpr ⟨leftTotal, rightTotal⟩)
    resultTotal bodyPure (both leftPure rightPure)

/-- The first projection of a pure pair of total types is pure. -/
theorem projectFirst_pure {context : Ctx} {left right : Ty} {pair : context ⊢ left × right}
    (leftTotal : left.total = true) (rightTotal : right.total = true) (pure : Pure pair) :
    Pure (Phrase.projectFirst pair) :=
  Bool.and_eq_true_iff.mpr ⟨leftTotal, Bool.and_eq_true_iff.mpr ⟨rightTotal, pure⟩⟩

/-- The second projection of a pure pair of total types is pure. -/
theorem projectSecond_pure {context : Ctx} {left right : Ty} {pair : context ⊢ left × right}
    (leftTotal : left.total = true) (rightTotal : right.total = true) (pure : Pure pair) :
    Pure (Phrase.projectSecond pair) :=
  Bool.and_eq_true_iff.mpr ⟨leftTotal, Bool.and_eq_true_iff.mpr ⟨rightTotal, pure⟩⟩

/-- A variable of a total type is pure. -/
theorem var_pure {context : Ctx} {ty : Ty} (total : ty.total = true) (boundVar : Var context ty) :
    Pure (Phrase.var boundVar) :=
  total

namespace Body

variable {context : Ctx}

theorem add_pure {d e r : Domain} (row : d.addRow e = some r) :
    Pure (Dual.Core.Body.add (context := context) row) :=
  rfl

theorem mul_pure {d e r : Domain} (row : d.mulRow e = some r) :
    Pure (Dual.Core.Body.mul (context := context) row) := by
  simp [Core.Pure, Dual.Core.Body.mul, Dual.Core.widenValue_admitted, Phrase.admitted, Ty.total]

theorem widen_pure {d e : Domain} (le : d ≤ e) :
    Pure (Dual.Core.Body.widen (context := context) le) :=
  rfl

theorem divClassified_pure : Pure (Dual.Core.Body.divClassified (context := context)) :=
  rfl

end Body

/-! ### The generated program -/

/-- The jet of the unit weight. -/
abbrev unitJet {context : Ctx} : context ⊢ Dual.Core.Jet := ch% ((1 : ℝ), (0 : ℝ))

noncomputable abbrev unitJetValue : Dual.Core.Jet.denote base :=
  (⟨base.rat 1, base.in_all _⟩, ⟨base.rat 0, base.in_all _⟩)

/-! ### Delivery shapes -/

/-- How a generated program delivers its result: one dual result with the jet
of its weight, or a fixed count of such entries whose readings add. -/
inductive ReadoutShape where
  | point
  | terms (count : Nat)
  deriving DecidableEq, Repr

/-- A count of entries of one type: the unit at zero, a pair above it. -/
@[reducible] def entriesTy (entry : Ty) : Nat → Ty
  | 0 => ty% Unit
  | count + 1 => ty% entry × entriesTy entry count

/-- Entries of a first-order type are first-order. -/
theorem entries_firstOrder {entry : Ty} (entryType : FirstOrder entry) :
    (count : Nat) → FirstOrder (entriesTy entry count)
  | 0 => .unit
  | count + 1 => .product entryType (entries_firstOrder entryType count)

/-- One delivered entry for source results of type `ty`: a dual result and
the jet of its weight. -/
@[reducible] def entryTy (ty : Ty) : Ty := ty% Dual.Core.dualTy ty × Dual.Core.Jet

/-- An entry is first-order. -/
abbrev entry_firstOrder {ty : Ty} (result : FirstOrder ty) : FirstOrder (entryTy ty) :=
  .product (Dual.Core.dual_firstOrder result) jetFirstOrder

/-- The result a shape delivers for source results of type `ty`: one entry,
or a count of them. -/
@[reducible] def ReadoutShape.outputTy (ty : Ty) : ReadoutShape → Ty
  | .point => entryTy ty
  | .terms count => entriesTy (entryTy ty) count

/-- A shape's delivered result is first-order. -/
theorem ReadoutShape.output_firstOrder {ty : Ty} (result : FirstOrder ty) :
    (shape : ReadoutShape) → FirstOrder (shape.outputTy ty)
  | .point => entry_firstOrder result
  | .terms count => entries_firstOrder (entry_firstOrder result) count

/-- The count of entries a shape's result occupies once laid out as entries. -/
@[reducible] def ReadoutShape.width : ReadoutShape → Nat
  | .point => 1
  | .terms count => count

/-- The width of a block of entries followed by a rest, counted so that one
more entry in the block is one more pair. -/
@[reducible] def entriesAppendWidth : Nat → Nat → Nat
  | 0, rest => rest
  | width + 1, rest => entriesAppendWidth width rest + 1

/-- The width of a row of blocks of one width. -/
@[reducible] def entriesBlocksWidth (width : Nat) : Nat → Nat
  | 0 => 0
  | count + 1 => entriesAppendWidth width (entriesBlocksWidth width count)

/-- The shape a bind delivers. A point source delivers its continuation's
shape. A source of entries runs the continuation once at each entry and lays
the results out in a row of entries. -/
@[reducible] def ReadoutShape.bind : ReadoutShape → ReadoutShape → ReadoutShape
  | .point, continuation => continuation
  | .terms count, continuation => .terms (entriesBlocksWidth continuation.width count)

/-- A generated program for source code of result type `ty`: a probability
program on the dual context that draws what its shape delivers, together with
its interpretation on the dual environment. At the default point shape it draws
the result's dual and the jet of the source's weight. -/
structure Generated {context : Ctx} {ty : Ty} (environment : FirstOrderContext context)
    (result : FirstOrder ty) (shape : ReadoutShape := .point) : Type where
  program : Dual.Core.dualCtx context ⊢ Prob (shape.outputTy ty)
  interpretation : FirstOrderInterpretation (Dual.Core.dual_firstOrderContext environment)
    (shape.output_firstOrder result) program

/-! ### Entries -/

section Entries

variable {context : Ctx} {ty : Ty}

/-- An entry whose weight jet is multiplied by another weight jet, by the
product rule. -/
def scaleEntry (weight : context ⊢ Dual.Core.Jet) (entry : context ⊢ entryTy ty) :
    context ⊢ entryTy ty :=
  ch% (entry.1, Dual.Core.binary (Dual.Core.Body.mul (d := .all) (e := .all) (r := .all) rfl)
    weight (ch% entry.2))

/-- Every entry of a row scaled by one weight jet. -/
def scaleEntries (weight : context ⊢ Dual.Core.Jet) :
    (count : Nat) →
      (context ⊢ entriesTy (entryTy ty) count) →
      (context ⊢ entriesTy (entryTy ty) count)
  | 0, entries => entries
  | count + 1, entries =>
      ch% (scaleEntry weight (ch% entries.1),
        scaleEntries weight count (ch% entries.2))

/-- What a shape delivers, scaled by one weight jet. -/
def scaleOutput (weight : context ⊢ Dual.Core.Jet) :
    (shape : ReadoutShape) → (context ⊢ shape.outputTy ty) → (context ⊢ shape.outputTy ty)
  | .point, output => scaleEntry weight output
  | .terms count, output => scaleEntries weight count output

/-- What a shape delivers, laid out as entries: a point is a row of one. -/
def asEntries :
    (shape : ReadoutShape) →
      (context ⊢ shape.outputTy ty) →
      (context ⊢ entriesTy (entryTy ty) shape.width)
  | .point, output => ch% (output, ())
  | .terms _, output => output

/-- A block of entries followed by a rest of entries. -/
def appendEntries {rest : Nat} :
    (width : Nat) →
      (context ⊢ entriesTy (entryTy ty) width) →
      (context ⊢ entriesTy (entryTy ty) rest) →
      (context ⊢ entriesTy (entryTy ty) (entriesAppendWidth width rest))
  | 0, _, tail => tail
  | width + 1, block, tail => ch% (block.1, appendEntries width (ch% block.2) tail)

/-- Entries of a total type are total. -/
theorem entriesTy_total {entry : Ty} (total : entry.total = true) :
    (count : Nat) → (entriesTy entry count).total = true
  | 0 => rfl
  | count + 1 => Bool.and_eq_true_iff.mpr ⟨total, entriesTy_total total count⟩

/-- An entry is total when the dual of its result is. -/
theorem entryTy_total (total : (Dual.Core.dualTy ty).total = true) : (entryTy ty).total = true :=
  Bool.and_eq_true_iff.mpr ⟨total, rfl⟩

/-- What a shape delivers is total when the dual of its result is. -/
theorem ReadoutShape.outputTy_total (total : (Dual.Core.dualTy ty).total = true) :
    (shape : ReadoutShape) → (shape.outputTy ty).total = true
  | .point => entryTy_total total
  | .terms count => entriesTy_total (entryTy_total total) count

theorem scaleEntry_pure {weight : context ⊢ Dual.Core.Jet} {entry : context ⊢ entryTy ty}
    (total : (Dual.Core.dualTy ty).total = true) (weightPure : Pure weight)
    (entryPure : Pure entry) : Pure (scaleEntry weight entry) :=
  both (projectFirst_pure total rfl entryPure)
    (binary_pure rfl rfl rfl (Body.mul_pure rfl) weightPure
      (projectSecond_pure total rfl entryPure))

theorem scaleEntries_pure {weight : context ⊢ Dual.Core.Jet}
    (total : (Dual.Core.dualTy ty).total = true) (weightPure : Pure weight) :
    (count : Nat) →
      {entries : context ⊢ entriesTy (entryTy ty) count} →
      Pure entries →
      Pure (scaleEntries weight count entries)
  | 0, _, entriesPure => entriesPure
  | count + 1, _, entriesPure =>
      both
        (scaleEntry_pure total weightPure
          (projectFirst_pure (entryTy_total total) (entriesTy_total (entryTy_total total) count)
            entriesPure))
        (scaleEntries_pure total weightPure count
          (projectSecond_pure (entryTy_total total) (entriesTy_total (entryTy_total total) count)
            entriesPure))

theorem scaleOutput_pure {weight : context ⊢ Dual.Core.Jet}
    (total : (Dual.Core.dualTy ty).total = true) (weightPure : Pure weight) :
    (shape : ReadoutShape) →
      {output : context ⊢ shape.outputTy ty} →
      Pure output →
      Pure (scaleOutput weight shape output)
  | .point, _, outputPure => scaleEntry_pure total weightPure outputPure
  | .terms count, _, outputPure => scaleEntries_pure total weightPure count outputPure

theorem asEntries_pure :
    (shape : ReadoutShape) →
      {output : context ⊢ shape.outputTy ty} →
      Pure output →
      Pure (asEntries shape output)
  | .point, _, outputPure => both outputPure rfl
  | .terms _, _, outputPure => outputPure

theorem appendEntries_pure {rest : Nat} {tail : context ⊢ entriesTy (entryTy ty) rest}
    (total : (Dual.Core.dualTy ty).total = true) (tailPure : Pure tail) :
    (width : Nat) →
      {block : context ⊢ entriesTy (entryTy ty) width} →
      Pure block →
      Pure (appendEntries width block tail)
  | 0, _, _ => tailPure
  | width + 1, _, blockPure =>
      both
        (projectFirst_pure (entryTy_total total) (entriesTy_total (entryTy_total total) width)
          blockPure)
        (appendEntries_pure total tailPure width
          (projectSecond_pure (entryTy_total total) (entriesTy_total (entryTy_total total) width)
            blockPure))

end Entries

/-- The context a row's first entry is laid out in: the rest of the row, the
remaining entries, what the continuation delivered, the entry's dual draw, and
the row's entries. -/
abbrev rowCtx (context : Ctx) (first ty : Ty) (shape : ReadoutShape) (count : Nat) : Ctx :=
  entriesTy (entryTy ty) (entriesBlocksWidth shape.width count) ::
    entriesTy (entryTy first) count ::
    shape.outputTy ty ::
    Dual.Core.dualTy first ::
    entriesTy (entryTy first) (count + 1) ::
    Dual.Core.dualCtx context

/-- The row a source's first entry lays out: what the continuation delivered
there, scaled by the entry's weight jet, ahead of the rest of the row. -/
def rowValue {context : Ctx} {first ty : Ty} (shape : ReadoutShape) (count : Nat) :
    rowCtx context first ty shape count ⊢
      entriesTy (entryTy ty) (entriesBlocksWidth shape.width (count + 1)) :=
  ch% entries, _, output, _, rest ⊢
    appendEntries shape.width (asEntries shape (scaleOutput entries.1.2 shape output)) rest

/-- The environment of a row's first entry. -/
abbrev rowEnvironment {context : Ctx} {first ty : Ty} (environment : FirstOrderContext context)
    (firstType : FirstOrder first) (result : FirstOrder ty) (shape : ReadoutShape) (count : Nat) :
    FirstOrderContext (rowCtx context first ty shape count) :=
  FirstOrderContext.cons
    (entries_firstOrder (entry_firstOrder result) (entriesBlocksWidth shape.width count))
    (FirstOrderContext.cons (entries_firstOrder (entry_firstOrder firstType) count)
      (FirstOrderContext.cons (shape.output_firstOrder result)
        (FirstOrderContext.cons (Dual.Core.dual_firstOrder firstType)
          (FirstOrderContext.cons (entries_firstOrder (entry_firstOrder firstType) (count + 1))
            (Dual.Core.dual_firstOrderContext environment)))))

/-- The row laid out at a source's first entry is pure. -/
theorem rowValue_pure {context : Ctx} {first ty : Ty}
    (firstTotal : (Dual.Core.dualTy first).total = true)
    (total : (Dual.Core.dualTy ty).total = true) (shape : ReadoutShape) (count : Nat) :
    Pure (rowValue (context := context) (first := first) (ty := ty) shape count) :=
  appendEntries_pure total
    (var_pure (entriesTy_total (entryTy_total total) (entriesBlocksWidth shape.width count)) .head)
    shape.width
    (asEntries_pure shape
      (scaleOutput_pure total
        (projectSecond_pure firstTotal rfl
          (projectFirst_pure (entryTy_total firstTotal)
            (entriesTy_total (entryTy_total firstTotal) count)
            (var_pure (entriesTy_total (entryTy_total firstTotal) (count + 1))
              (.tail (.tail (.tail (.tail .head)))))))
        shape (var_pure (ReadoutShape.outputTy_total total shape) (.tail (.tail .head)))))

namespace Generated

variable {context : Ctx}

/-- A return draws its value's dual at the unit weight. -/
noncomputable def ret {ty : Ty} {environment : FirstOrderContext context} {result : FirstOrder ty}
    (value : context ⊢ ty) (pure : Pure value) : Generated environment result where
  program := ch% pure (Dual.Core.dualValue value, unitJet)
  interpretation := FirstOrderInterpretation.ret (both (Dual.Core.dualValue_pure pure) rfl)

/-- A generated return draws its value's dual at the unit weight surely. -/
@[trust_claim] theorem ret_kernel {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} (value : context ⊢ ty) (pure : Pure value)
    (input : Env base (Dual.Core.dualCtx context)) :
    (Generated.ret (environment := environment) (result := result) value
          pure).interpretation.kernel
        input =
      Measure.dirac (FirstOrder.space (.product (Dual.Core.dual_firstOrder result) jetFirstOrder))
        ((Dual.Core.dualValue value).eval base (Dual.Core.dualValue_pure pure) input,
          unitJetValue) := by
  refine (FirstOrderInterpretation.kernel_ret_eval
      (value := .pair (Dual.Core.dualValue value) unitJet)
      (both (Dual.Core.dualValue_pure pure) rfl) _ input).trans
    ?_
  simp only [unitJet, phrase_eval] <;> rfl

/-- A uniform draw has no tangent to carry: the unit interval is not dualized. -/
noncomputable def uniform (environment : FirstOrderContext context) :
    Generated environment (.real .unitInterval) where
  program :=
    ch% do
      let draw ← uniform
      return (draw, unitJet)
  interpretation :=
    (FirstOrderInterpretation.uniform (e := Dual.Core.dual_firstOrderContext environment)
        (o := .real .unitInterval)).bind
      (FirstOrderInterpretation.ret (by rfl))

/-- A generated uniform draw pairs each draw with the constant unit jet. -/
@[trust_claim] theorem uniform_kernel (environment : FirstOrderContext context)
    (input : Env base (Dual.Core.dualCtx context)) :
    (Generated.uniform environment).interpretation.kernel input =
      uniform01.map (fun draw => (draw, unitJetValue))
        (Space.pair_measurable (MeasurableMap.identity _)
          (MeasurableMap.constant _ _ unitJetValue)) := by
  have law :=
    FirstOrderInterpretation.kernel_bind_ret (.real .unitInterval)
      (by rfl) (Generated.uniform environment).interpretation
      (FirstOrderInterpretation.ret (by rfl)) input (by
        simp only [unitJet, phrase_eval, Var.get]
        intro set measurable
        exact Space.pair_measurable (MeasurableMap.identity _)
          (MeasurableMap.constant _ _ unitJetValue) measurable)
  simp only [unitJet, phrase_eval, Var.get] at law
  have sourceLaw := FirstOrderInterpretation.kernel_uniform_apply
    ((Generated.uniform environment).interpretation.source (a := .real .unitInterval)) input
  exact law.trans (congrArg
    (fun measure : Measure (FirstOrder.space (.real .unitInterval)) =>
      measure.map (fun draw => (draw, unitJetValue))
        (Space.pair_measurable (MeasurableMap.identity _)
          (MeasurableMap.constant _ _ unitJetValue)))
    sourceLaw)

noncomputable def unary {argument result : Ty} {environment : FirstOrderContext context}
    (op : UnaryOp argument result) (value : context ⊢ argument) (pure : Pure value) :
    Generated environment op.result_firstOrder :=
  Generated.ret (.unary op value) pure

noncomputable def nullary {result : Ty} (environment : FirstOrderContext context)
    (op : NullaryOp result) : Generated environment op.firstOrder :=
  Generated.ret (.nullary op) rfl

/-- The jet of a pure weight, widened to the reals, is pure. -/
theorem weightJet_pure {weight : context ⊢ ℝ≥0} (pure : Pure weight) :
    Pure (Dual.Core.unary (Dual.Core.Body.widen (Domain.le_all .nonneg))
      (Dual.Core.dualValue weight)) :=
  unary_pure rfl rfl (Body.widen_pure _) (Dual.Core.dualValue_pure pure)

/-- A score returns the unit with its weight's jet as the weight. -/
noncomputable def score {environment : FirstOrderContext context} (weight : context ⊢ ℝ≥0)
    (pure : Pure weight) : Generated environment .unit where
  program :=
    ch% pure ((), Dual.Core.unary (Dual.Core.Body.widen (Domain.le_all .nonneg)) (Dual.Core.dualValue weight))
  interpretation := FirstOrderInterpretation.ret (both rfl (weightJet_pure pure))

@[trust_claim] theorem score_kernel {environment : FirstOrderContext context}
    (weight : context ⊢ ℝ≥0) (weightPure : Pure weight)
    (input : Env base (Dual.Core.dualCtx context)) :
    (Generated.score (environment := environment) weight weightPure).interpretation.kernel input =
      Measure.dirac (FirstOrder.space (.product .unit jetFirstOrder))
        ((),
          Dual.embedJet
            (Dual.projectJet ((Dual.Core.dualValue weight).eval base
              (Dual.Core.dualValue_pure weightPure) input))) := by
  have pure := weightJet_pure weightPure
  refine (FirstOrderInterpretation.kernel_ret_eval
      (value := .pair .unit
        (Dual.Core.unary (Dual.Core.Body.widen (Domain.le_all .nonneg))
          (Dual.Core.dualValue weight)))
      (both rfl pure) _ input).trans
    ?_
  simp only [Dual.Core.unary, Dual.Core.Body.widen, phrase_eval, Var.get, UnaryOp.eval, Ty.share,
    Dual.embedJet, Dual.projectJet]
  rfl

/-- A case split selects the generated branch by the scrutinee's dual, whose
branch is the source's. -/
@[trust_claim] noncomputable def sumCases {left right ty : Ty}
    {environment : FirstOrderContext context} (leftType : FirstOrder left)
    (rightType : FirstOrder right) {result : FirstOrder ty} (scrutinee : context ⊢ left ⊕ right)
    (pure : Pure scrutinee) {shape : ReadoutShape}
    (first : Generated (FirstOrderContext.cons leftType environment) result shape)
    (second : Generated (FirstOrderContext.cons rightType environment) result shape) :
    Generated environment result shape where
  program :=
    ch% match Dual.Core.dualValue scrutinee with
      | inl left => first.program
      | inr right => second.program
  interpretation := FirstOrderInterpretation.sumCases (Dual.Core.dual_firstOrder leftType)
    (Dual.Core.dual_firstOrder rightType) (scrutinee := (Dual.Core.dualValue scrutinee))
    (Dual.Core.dualValue_pure pure) first.interpretation second.interpretation

/-- The renaming that moves a continuation's program beneath the pair its
source drew, which stays bound for its weight. -/
def skipPair {first : Ty} (pair : Ty) :
    Renaming (first :: Dual.Core.dualCtx context) (first :: pair :: Dual.Core.dualCtx context) :=
  Renaming.lift (Renaming.weaken pair)

/-- A program run at one input bound beneath the dual context, with its
interpretation. A bind whose source delivers entries runs one at the entries
its source drew. -/
structure Fiber {context : Ctx} (environment : FirstOrderContext context) {input output : Ty}
    (inputType : FirstOrder input) (outputType : FirstOrder output) : Type where
  program : (Dual.Core.dualCtx context, input) ⊢ Prob output
  interpretation : FirstOrderInterpretation
    (FirstOrderContext.cons inputType (Dual.Core.dual_firstOrderContext environment)) outputType program

/-- The renaming that moves the rest of a row's program beneath the entry the
row has just run: its result, its dual draw, and the row's entries. -/
def skipEntry {output drawn entries rest : Ty} :
    Renaming (rest :: Dual.Core.dualCtx context)
      (rest :: output :: drawn :: entries :: Dual.Core.dualCtx context) :=
  Renaming.lift (Renaming.skip output (Renaming.skip drawn (Renaming.weaken entries)))

/-- The environment an entry's run reads: the entry's dual draw beneath the
row's entries. -/
abbrev rowDrawn {first : Ty} (environment : FirstOrderContext context)
    (firstType : FirstOrder first) (count : Nat) :
    FirstOrderContext (Dual.Core.dualTy first ::
      entriesTy (entryTy first) (count + 1) ::
      Dual.Core.dualCtx context) :=
  FirstOrderContext.cons (Dual.Core.dual_firstOrder firstType)
    (FirstOrderContext.cons (entries_firstOrder (entry_firstOrder firstType) (count + 1))
      (Dual.Core.dual_firstOrderContext environment))

/-- The dual of a row's first entry. -/
theorem rowDual_pure {first : Ty} (firstTotal : (Dual.Core.dualTy first).total = true)
    (count : Nat) :
    Pure (context := entriesTy (entryTy first) (count + 1) :: Dual.Core.dualCtx context)
      (.projectFirst (.projectFirst (.var .head))) :=
  projectFirst_pure firstTotal rfl
    (projectFirst_pure (entryTy_total firstTotal)
      (entriesTy_total (entryTy_total firstTotal) count)
      (var_pure (entriesTy_total (entryTy_total firstTotal) (count + 1)) .head))

/-- The entries a row has left after its first entry's run. -/
theorem rowRemaining_pure {first ty : Ty} (firstTotal : (Dual.Core.dualTy first).total = true)
    (_total : (Dual.Core.dualTy ty).total = true) (shape : ReadoutShape) (count : Nat) :
    Pure (context := shape.outputTy ty :: Dual.Core.dualTy first ::
        entriesTy (entryTy first) (count + 1) :: Dual.Core.dualCtx context)
      (.projectSecond (.var (.tail (.tail .head)))) :=
  projectSecond_pure (entryTy_total firstTotal)
    (entriesTy_total (entryTy_total firstTotal) count)
    (var_pure (entriesTy_total (entryTy_total firstTotal) (count + 1)) (.tail (.tail .head)))

/-- The rest of a row after its first entry's run: the remaining entries, the
rest's runs at them, and the row laid out. -/
@[trust_claim] theorem Fiber.rowRest {first ty : Ty} {environment : FirstOrderContext context}
    {firstType : FirstOrder first} {result : FirstOrder ty} {shape : ReadoutShape} {count : Nat}
    (rest : Fiber environment (entries_firstOrder (entry_firstOrder firstType) count)
      (entries_firstOrder (entry_firstOrder result) (entriesBlocksWidth shape.width count))) :
    FirstOrderInterpretation
      (FirstOrderContext.cons (shape.output_firstOrder result)
        (rowDrawn environment firstType count))
      (entries_firstOrder (entry_firstOrder result) (entriesBlocksWidth shape.width (count + 1)))
      (.bind (.ret (.projectSecond (.var (.tail (.tail .head)))))
        (.bind (rest.program.rename skipEntry) (.ret (rowValue shape count)))) :=
  FirstOrderInterpretation.bind (a := entries_firstOrder (entry_firstOrder firstType) count)
    (FirstOrderInterpretation.ret (o := entries_firstOrder (entry_firstOrder firstType) count)
      (rowRemaining_pure (Dual.Core.dual_firstOrder firstType).total
        (Dual.Core.dual_firstOrder result).total shape count))
    (FirstOrderInterpretation.bind
      (a := entries_firstOrder (entry_firstOrder result) (entriesBlocksWidth shape.width count))
      (rest.interpretation.rename skipEntry
        (FirstOrderContext.cons (entries_firstOrder (entry_firstOrder firstType) count)
          (FirstOrderContext.cons (shape.output_firstOrder result)
            (rowDrawn environment firstType count))))
      (FirstOrderInterpretation.ret (e := rowEnvironment environment firstType result shape count)
        (rowValue_pure (Dual.Core.dual_firstOrder firstType).total
          (Dual.Core.dual_firstOrder result).total shape count)))

/-- An entry's run beneath its dual draw, then the rest of the row. -/
@[trust_claim] theorem Fiber.rowRun {first ty : Ty} {environment : FirstOrderContext context}
    {firstType : FirstOrder first} {result : FirstOrder ty} {shape : ReadoutShape} {count : Nat}
    (rest : Fiber environment (entries_firstOrder (entry_firstOrder firstType) count)
      (entries_firstOrder (entry_firstOrder result) (entriesBlocksWidth shape.width count)))
    (continuation : Generated (FirstOrderContext.cons firstType environment) result shape) :
    FirstOrderInterpretation (rowDrawn environment firstType count)
      (entries_firstOrder (entry_firstOrder result) (entriesBlocksWidth shape.width (count + 1)))
      (.bind (continuation.program.rename (skipPair _))
        (.bind (.ret (.projectSecond (.var (.tail (.tail .head)))))
          (.bind (rest.program.rename skipEntry) (.ret (rowValue shape count))))) :=
  FirstOrderInterpretation.bind (a := shape.output_firstOrder result)
    (continuation.interpretation.rename (skipPair _) (rowDrawn environment firstType count))
    (Fiber.rowRest (firstType := firstType) (result := result) rest)

/-- Run a continuation once at each entry a source drew. At the first entry
it binds the entry's dual, runs the continuation there, scales what the
continuation delivers by the entry's weight jet, and lays it out ahead of the
rest of the row, which runs at the remaining entries with fresh draws. -/
@[trust_claim] noncomputable def runEntries {first ty : Ty}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty} {shape : ReadoutShape}
    (continuation : Generated (FirstOrderContext.cons firstType environment) result shape) :
    (count : Nat) →
      Fiber environment (entries_firstOrder (entry_firstOrder firstType) count)
        (entries_firstOrder (entry_firstOrder result) (entriesBlocksWidth shape.width count))
  | 0 => ⟨ch% pure (), FirstOrderInterpretation.ret rfl⟩
  | count + 1 =>
      let rest :=
        runEntries (environment := environment) (firstType := firstType) continuation count
      { program :=
          ch% entries ⊢ do
              let drawn ← pure entries.1.1
              let output ← continuation.program.rename (skipPair _)
              let remaining ← pure entries.2
              let row ← rest.program.rename skipEntry
              return rowValue shape count
        interpretation := FirstOrderInterpretation.bind (a := Dual.Core.dual_firstOrder firstType)
          (FirstOrderInterpretation.ret (o := Dual.Core.dual_firstOrder firstType)
            (rowDual_pure (Dual.Core.dual_firstOrder firstType).total count))
          (Fiber.rowRun (firstType := firstType) (result := result) rest continuation) }

/-- Running an empty row returns the empty row surely. -/
@[trust_claim] theorem runEntries_zero_kernel {first ty : Ty}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty} {shape : ReadoutShape}
    (continuation : Generated (FirstOrderContext.cons firstType environment) result shape)
    (entries : (entriesTy (entryTy first) 0).denote base)
    (input : Env base (Dual.Core.dualCtx context)) :
    (runEntries (environment := environment) (firstType := firstType) continuation
          0).interpretation.kernel
        (entries, input) = Measure.dirac FirstOrder.unit.space () :=
  FirstOrderInterpretation.kernel_ret_eval (o := FirstOrder.unit) (value := .unit) rfl
    (runEntries (environment := environment) (firstType := firstType) continuation 0).interpretation
    (entries, input)

/-- The environment beneath a source's entry: the entry's dual draw beneath
the entry. -/
abbrev entryDrawn {first : Ty} (environment : FirstOrderContext context)
    (firstType : FirstOrder first) :
    FirstOrderContext (Dual.Core.dualTy first :: entryTy first :: Dual.Core.dualCtx context) :=
  FirstOrderContext.cons (Dual.Core.dual_firstOrder firstType)
    (FirstOrderContext.cons (entry_firstOrder firstType)
      (Dual.Core.dual_firstOrderContext environment))

/-- The dual of the entry a source delivered. -/
theorem entryDual_pure {first : Ty} (firstTotal : (Dual.Core.dualTy first).total = true) :
    Pure (context := entryTy first :: Dual.Core.dualCtx context) (.projectFirst (.var .head)) :=
  projectFirst_pure firstTotal rfl (var_pure (entryTy_total firstTotal) .head)

/-- A continuation's entry, with the product of its weight jet and the
source's, beneath the source's entry. -/
theorem productEntry_pure {first ty : Ty}
    (firstTotal : (Dual.Core.dualTy first).total = true)
    (total : (Dual.Core.dualTy ty).total = true) :
    Pure (context := entryTy ty :: Dual.Core.dualTy first :: entryTy first ::
        Dual.Core.dualCtx context)
      (.pair (.projectFirst (.var .head))
        (Dual.Core.binary (Dual.Core.Body.mul rfl) (.projectSecond (.var (.tail (.tail .head))))
          (.projectSecond (.var .head)))) :=
  both (projectFirst_pure total rfl (var_pure (entryTy_total total) .head))
    (binary_pure rfl rfl rfl (Body.mul_pure rfl)
      (projectSecond_pure firstTotal rfl (var_pure (entryTy_total firstTotal) (.tail (.tail .head))))
      (projectSecond_pure total rfl (var_pure (entryTy_total total) .head)))

/-- A continuation's entries, scaled by the source's weight jet, beneath the
source's entry. -/
theorem scaledEntries_pure {first ty : Ty}
    (firstTotal : (Dual.Core.dualTy first).total = true)
    (total : (Dual.Core.dualTy ty).total = true) (count : Nat) :
    Pure (context := entriesTy (entryTy ty) count :: Dual.Core.dualTy first :: entryTy first ::
        Dual.Core.dualCtx context)
      (scaleEntries (.projectSecond (.var (.tail (.tail .head)))) count (.var .head)) :=
  scaleEntries_pure total
    (projectSecond_pure firstTotal rfl (var_pure (entryTy_total firstTotal) (.tail (.tail .head))))
    count (var_pure (entriesTy_total (entryTy_total total) count) .head)

/-- A point continuation's run beneath its source's entry: its entry, with the
weight jets multiplied. -/
@[trust_claim] theorem pointRun {first ty : Ty} {environment : FirstOrderContext context}
    {firstType : FirstOrder first} {result : FirstOrder ty}
    (continuation : Generated (FirstOrderContext.cons firstType environment) result .point) :
    FirstOrderInterpretation (entryDrawn environment firstType) (entry_firstOrder result)
      (.bind (continuation.program.rename (skipPair _))
        (.ret (.pair (.projectFirst (.var .head))
          (Dual.Core.binary (Dual.Core.Body.mul rfl) (.projectSecond (.var (.tail (.tail .head))))
            (.projectSecond (.var .head)))))) :=
  FirstOrderInterpretation.bind (a := entry_firstOrder result)
    (continuation.interpretation.rename (skipPair _) (entryDrawn environment firstType))
    (FirstOrderInterpretation.ret
      (e := FirstOrderContext.cons (entry_firstOrder result) (entryDrawn environment firstType))
      (productEntry_pure (Dual.Core.dual_firstOrder firstType).total
        (Dual.Core.dual_firstOrder result).total))

/-- A continuation's run at entries beneath its source's entry: its entries,
scaled by the source's weight jet. -/
@[trust_claim] theorem termsRun {first ty : Ty} {environment : FirstOrderContext context}
    {firstType : FirstOrder first} {result : FirstOrder ty} {count : Nat}
    (continuation : Generated (FirstOrderContext.cons firstType environment) result
      (.terms count)) :
    FirstOrderInterpretation (entryDrawn environment firstType)
      (entries_firstOrder (entry_firstOrder result) count)
      (.bind (continuation.program.rename (skipPair _))
        (.ret (scaleEntries (.projectSecond (.var (.tail (.tail .head)))) count (.var .head)))) :=
  FirstOrderInterpretation.bind (a := entries_firstOrder (entry_firstOrder result) count)
    (continuation.interpretation.rename (skipPair _) (entryDrawn environment firstType))
    (FirstOrderInterpretation.ret
      (e := FirstOrderContext.cons (entries_firstOrder (entry_firstOrder result) count)
        (entryDrawn environment firstType))
      (scaledEntries_pure (Dual.Core.dual_firstOrder firstType).total
        (Dual.Core.dual_firstOrder result).total count))

/-- A bind draws what its source delivers and runs the continuation's program
at it. At a point it binds the dual result for the continuation's program and
multiplies the continuation's weight jets by the source's, by the product rule.
At entries it runs the continuation once at each entry. -/
@[trust_claim] noncomputable def bind {first ty : Ty} {environment : FirstOrderContext context}
    {firstType : FirstOrder first} {result : FirstOrder ty}
    {sourceShape continuationShape : ReadoutShape}
    (source : Generated environment firstType sourceShape)
    (continuation : Generated (FirstOrderContext.cons firstType environment) result
      continuationShape) : Generated environment result (sourceShape.bind continuationShape) :=
  match sourceShape, continuationShape, source, continuation with
  | .point, .point, source, continuation =>
      { program :=
          ch% do
              let entry ← source.program
              let drawn ← pure entry.1
              let output ← continuation.program.rename (skipPair _)
              return (output.1, Dual.Core.binary (fun _jets => Dual.Core.Body.mul (d := .all) (e := .all) (r := .all) rfl)
                entry.2 output.2)
        interpretation := FirstOrderInterpretation.bind source.interpretation
          (FirstOrderInterpretation.bind (a := Dual.Core.dual_firstOrder firstType)
            (FirstOrderInterpretation.ret (o := Dual.Core.dual_firstOrder firstType)
              (entryDual_pure (Dual.Core.dual_firstOrder firstType).total))
            (pointRun (environment := environment) (firstType := firstType) continuation)) }
  | .point, .terms count, source, continuation =>
      { program :=
          ch% do
              let entry ← source.program
              let drawn ← pure entry.1
              let output ← continuation.program.rename (skipPair _)
              return scaleEntries entry.2 count output
        interpretation := FirstOrderInterpretation.bind source.interpretation
          (FirstOrderInterpretation.bind (a := Dual.Core.dual_firstOrder firstType)
            (FirstOrderInterpretation.ret (o := Dual.Core.dual_firstOrder firstType)
              (entryDual_pure (Dual.Core.dual_firstOrder firstType).total))
            (termsRun (environment := environment) (firstType := firstType) continuation)) }
  | .terms count, _, source, continuation =>
      { program :=
          ch% do
              let entries ← source.program
              (runEntries (environment := environment) (firstType := firstType) continuation count).program
        interpretation := FirstOrderInterpretation.bind source.interpretation
          (runEntries (environment := environment) (firstType := firstType) continuation
            count).interpretation }

/-- The normalized output keeps the dual draw and divides its weight jet by
the mass jet at the unchanged input, through the nonzero classifier. -/
theorem normalizeOutput_pure {ty : Ty} (total : (Dual.Core.dualTy ty).total = true)
    {mass : Dual.Core.dualCtx context ⊢ Dual.Core.Jet} (massPure : Pure mass) :
    Pure (context := entryTy ty :: Dual.Core.dualCtx context)
      (.pair (.projectFirst (.var .head))
        (Dual.Core.binary Dual.Core.Body.divClassified (.projectSecond (.var .head))
          (mass.weaken _))) :=
  both (projectFirst_pure total rfl (var_pure (entryTy_total total) .head))
    (binary_pure rfl rfl rfl Body.divClassified_pure
      (projectSecond_pure total rfl (var_pure (entryTy_total total) .head))
      ((Phrase.admitted_rename mass _).trans massPure))

/-- A normalization draws the source's pair and divides its weight jet by the
supplied jet of the source's mass, by the quotient rule. What the mass jet must
be is the normalization rule's premise. -/
@[trust_claim] noncomputable def normalize {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} (source : Generated environment result)
    (mass : Dual.Core.dualCtx context ⊢ Dual.Core.Jet)
    (massPure : Pure mass) : Generated environment result where
  program :=
    ch% do
      let entry ← source.program
      return (entry.1, Dual.Core.binary (fun _jets => Dual.Core.Body.divClassified) entry.2 (mass.weaken _))
  interpretation := source.interpretation.bind
    (FirstOrderInterpretation.ret
      (normalizeOutput_pure (Dual.Core.dual_firstOrder result).total massPure))

end Generated

end RePPL.Inference.ADEV.Code
