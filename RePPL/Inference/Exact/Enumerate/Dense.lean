module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Exact.Enumerate.Form
public import RePPL.Inference.Exact.Enumerate.Universe
public import RePPL.Inference.Exact.RuntimeTable
public import RePPL.Ch.Meaning.Measurable.Evidence
public import RePPL.Distributions.Categorical.Law
import Probability.Measure.Kernel.Composition.Bind.ListSum
meta import Trust.Claim

@[expose] public section

/-! # Dense tables as a table form

A dense table over a finite universe holds one weight per inhabitant. It stands
for the weighted sum of point masses at the inhabitants, in the order of
`elements`. Its integral tabulates weight times test and sums the table, so the
code is linear in the test. Its work is the universe's size at a key with no
product. A product's `total` reads its table once per left inhabitant, and the
integral hands it a `tabulate`, so at `m × n` an eager evaluator does `m²n` cell
work. A row with a product key binds the table outside the loop and tests that
key. Its draw descends the universe: a lane at an index, a lane of two at a bool
or a sum, and at a product a row by its total and then a column within the row. -/

set_option autoImplicit false

namespace RePPL.Inference.Enumerate

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Lanes Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Probability.Measure Probability.Real Probability.Algebra Probability.Analysis
open RePPL.Ch.Syntax.Type.Domain hiding nonzero
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

namespace Universe

theorem _root_.RePPL.Inference.Exact.Enumerate.Universe.nnreal_total : (Ty.real .nonneg).total = true :=
  rfl

/-- A universe's type is first-order. -/
theorem _root_.RePPL.Inference.Exact.Enumerate.Universe.firstOrder :
    {ty : Ty} → Exact.Enumerate.Universe ty → FirstOrder ty
  | _, .unit => .unit
  | _, .bool => .bool
  | _, .index extent => .index [extent]
  | _, .product left right => .product left.firstOrder right.firstOrder
  | _, .sum left right => .sum left.firstOrder right.firstOrder

/-- A dense table of first-order entries is first-order. -/
theorem _root_.RePPL.Inference.Exact.Enumerate.Universe.dense_firstOrder {entry : Ty}
    (element : FirstOrder entry) :
    {ty : Ty} → (space : Exact.Enumerate.Universe ty) → FirstOrder (space.Dense entry)
  | _, .unit => element
  | _, .bool => .tensor [2] element
  | _, .index extent => .tensor [extent] element
  | _, .product left right => left.dense_firstOrder (right.dense_firstOrder element)
  | _, .sum left right => .product (left.dense_firstOrder element) (right.dense_firstOrder element)

/-- Each inhabitant with its weight, in the order of `elements`. -/
noncomputable def _root_.RePPL.Inference.Exact.Enumerate.Universe.rows {ty : Ty}
    (space : Exact.Enumerate.Universe ty) (table : (space.Dense (.real .nonneg)).denote base) :
    List (ty.denote base × NNReal) :=
  (space.elements base).map fun outcome => (outcome, space.read base table outcome)

/-- The measure a dense table stands for. -/
noncomputable def _root_.RePPL.Inference.Exact.Enumerate.Universe.measure {ty : Ty}
    (result : FirstOrder ty) (space : Exact.Enumerate.Universe ty)
    (table : (space.Dense (.real .nonneg)).denote base) : Measure result.space :=
  Exact.RuntimeTable.measure result.space (space.rows table)

/-- The integral of `test` against the table bound at the head: the table of
weight times test, summed. Its work is the module header's: `m²n` at a product
key under an eager evaluator. -/
def _root_.RePPL.Inference.Exact.Enumerate.Universe.expectCode {ty : Ty}
    (space : Exact.Enumerate.Universe ty) {context : Ctx}
    (test : Val (ty :: context) (.real .nonneg)) :
    Val (space.Dense (.real .nonneg) :: context) (.real .nonneg) :=
  ch% table ⊢ space.total (space.tabulate fun point =>
    space.lookup table point * test.rename (Renaming.lift (Renaming.weaken (space.Dense (.real .nonneg)))))

theorem _root_.RePPL.Inference.Exact.Enumerate.Universe.expectCode_pure {ty : Ty}
    (space : Exact.Enumerate.Universe ty) {context : Ctx}
    {test : Val (ty :: context) (.real .nonneg)} (testPure : Core.Pure test) :
    Core.Pure (space.expectCode test) := by
  have table : Core.Pure (.var (.tail .head) : Val (ty :: space.Dense (.real .nonneg) :: context)
    (space.Dense (.real .nonneg))) := space.dense_total Exact.Enumerate.Universe.nnreal_total
  have point : Core.Pure (.var .head : Val (ty :: space.Dense (.real .nonneg) :: context) ty) :=
    space.ty_total
  have weight := space.lookup_pure Exact.Enumerate.Universe.nnreal_total table point
  have lifted : Core.Pure
      (test.rename (Renaming.lift (Renaming.weaken (space.Dense (.real .nonneg))))) :=
    (Phrase.admitted_rename _ _).trans testPure
  have body : Core.Pure (Val.mul rfl (space.lookup (.var (.tail .head)) (.var .head))
    (test.rename (Renaming.lift (Renaming.weaken (space.Dense (.real .nonneg)))))) := by
    simp only [Core.Pure] at weight lifted
    simp [Core.Pure, Phrase.admitted, weight, lifted]
  exact space.total_pure (space.tabulate_pure Exact.Enumerate.Universe.nnreal_total body)

/-- The nonnegative reals' addition and zero are the base's. -/
theorem _root_.RePPL.Inference.Exact.Enumerate.Universe.additive_zero :
    NNReal.additiveLaws.zero =
      LiteralForm.denote base (place := .top) (.real .nonneg) (⟨0, rfl⟩ : RatIn .nonneg) :=
  NNReal.ofRat_zero.symm

/-- The integral code computes the integral against the table's measure. -/
theorem _root_.RePPL.Inference.Exact.Enumerate.Universe.expectCode_eval {ty : Ty} (result : FirstOrder ty)
    (space : Exact.Enumerate.Universe ty) {context : Ctx} (environment : FirstOrderContext context)
    {test : Val (ty :: context) (.real .nonneg)} (testPure : Core.Pure test)
    (table : (space.Dense (.real .nonneg)).denote base) (input : Env base context) :
    ENNReal.finite
        ((space.expectCode test).eval base (space.expectCode_pure testPure) (table, input)) =
      lintegral (space.measure result table) fun outcome =>
        ENNReal.finite (test.eval base testPure (outcome, input)) := by
  have tablePure : Core.Pure (.var (.tail .head) : Val
    (ty :: space.Dense (.real .nonneg) :: context) (space.Dense (.real .nonneg))) :=
    space.dense_total Exact.Enumerate.Universe.nnreal_total
  have pointPure : Core.Pure (.var .head : Val (ty :: space.Dense (.real .nonneg) :: context) ty) :=
    space.ty_total
  have liftedPure : Core.Pure
      (test.rename (Renaming.lift (Renaming.weaken (space.Dense (.real .nonneg))))) :=
    (Phrase.admitted_rename _ _).trans testPure
  have bodyPure : Core.Pure (Val.mul rfl (space.lookup (.var (.tail .head)) (.var .head))
    (test.rename (Renaming.lift (Renaming.weaken (space.Dense (.real .nonneg)))))) := by
    have weight := space.lookup_pure Exact.Enumerate.Universe.nnreal_total tablePure pointPure
    simp only [Core.Pure] at weight liftedPure
    simp [Core.Pure, Phrase.admitted, weight, liftedPure]
  have measurable : ENNRealMeasurable result.space fun outcome =>
    ENNReal.finite (test.eval base testPure (outcome, input)) :=
    ennreal_of_nnreal_measurable ((MeasurableMap.comp
      (Meaning.Measurable.Evidence.valueMeasurable (FirstOrderContext.cons result environment)
        (.real .nonneg) test testPure)
      (Space.pair_measurable (MeasurableMap.identity result.space)
        (MeasurableMap.constant result.space environment.space input))))
  rw [Exact.Enumerate.Universe.measure, Exact.RuntimeTable.integral _ _ _ measurable]
  erw [space.eval_total base NNReal.additiveLaws rfl Exact.Enumerate.Universe.additive_zero
    (space.tabulate_pure Exact.Enumerate.Universe.nnreal_total bodyPure)]
  rw [NNReal.additiveLaws.listSum_map_hom ENNReal.additiveLaws ENNReal.finite rfl (fun _ _ => rfl)]
  simp only [Exact.Enumerate.Universe.rows, List.map_map, Function.comp_def]
  refine congrArg ENNReal.additiveLaws.listSum (List.map_congr_left fun outcome _ => ?_)
  rw [space.eval_tabulate base Exact.Enumerate.Universe.nnreal_total bodyPure]
  simp only [phrase_eval, BinaryOp.eval]
  rw [space.eval_lookup base Exact.Enumerate.Universe.nnreal_total tablePure pointPure,
    Phrase.eval_rename]
  simp only [phrase_eval, Var.get, JDen.comap, Renaming.eval_lift, Renaming.eval_weaken]
  exact (ENNReal.finite_mul_finite _ _).symm

/-! ### The draw -/

/-- The total of a weight table: its entries summed over the universe. -/
noncomputable def _root_.RePPL.Inference.Exact.Enumerate.Universe.mass {ty : Ty}
    (space : Exact.Enumerate.Universe ty) (table : (space.Dense (.real .nonneg)).denote base) :
    NNReal :=
  NNReal.additiveLaws.listSum ((space.elements base).map (space.read base table))

/-- A draw from a weight table: each outcome with its share of the total. An
index is one lane draw over its weights. A sum draws a side by the two sides'
totals and then draws within it. A product draws a row by the row totals and
then a column within the row. A lane choice at total zero is uniform, so the
draw is a law at every table. -/
def _root_.RePPL.Inference.Exact.Enumerate.Universe.drawCode {context : Ctx} :
    {ty : Ty} →
      (space : Exact.Enumerate.Universe ty) →
      Val context (space.Dense (.real .nonneg)) →
      Code context .prob ty
  | _, .unit, _ => ch% pure ()
  | _, .bool, table =>
      ch% do
          let index ← Distributions.Categorical.Code.code 2 table
          pure (Exact.Enumerate.Universe.indexBool index)
  | _, @Exact.Enumerate.Universe.index extent nonzero, table =>
      ch% (@Distributions.Categorical.Code.code _ extent nonzero table)
  | _, .product left right, table =>
      ch% do
        let held ← pure table
        let first ← left.drawCode (left.tabulate fun point => right.total (left.lookup held point))
        let second ← right.drawCode (left.lookup held first)
        pure (first, second)
  | _, .sum left right, table =>
      ch% do
        let held ← pure (table : left.Dense (.real .nonneg) × right.Dense (.real .nonneg))
        let selected ← Distributions.Categorical.Code.code 2
          (tabulate fun (lane : Fin [2]) =>
            if Exact.Enumerate.Universe.indexBool lane then right.total held.2 else left.total held.1)
        (match (if Exact.Enumerate.Universe.indexBool selected then inr () else inl () : Unit ⊕ Unit) with
        | inl side => do
            let value ← left.drawCode held.1
            pure (inl value)
        | inr side => do
            let value ← right.drawCode held.2
            pure (inr value))

/-- The draw's categorical lane, at weights that are pure. -/
theorem _root_.RePPL.Inference.Exact.Enumerate.Universe.categoricalMeaning {context : Ctx}
    (environment : FirstOrderContext context) {count : Nat} [NeZero count]
    {weights : Val context (.tensor [count] (.real .nonneg))} (weightsPure : Core.Pure weights) :
    FirstOrderInterpretation environment (.index [count])
      (Distributions.Categorical.Code.code count weights) :=
  ⟨Distributions.Categorical.Law.code_safe (Meaning.Safe.of_pure weightsPure _)⟩

/-- The draw is first-order wherever its table is pure. -/
theorem _root_.RePPL.Inference.Exact.Enumerate.Universe.drawMeaning :
    {context : Ctx} →
      (environment : FirstOrderContext context) →
      {ty : Ty} →
      (space : Exact.Enumerate.Universe ty) →
      {table : Val context (space.Dense (.real .nonneg))} →
      Core.Pure table →
      FirstOrderInterpretation environment space.firstOrder (space.drawCode table)
  | _, _, _, .unit, _, _ => FirstOrderInterpretation.ret rfl
  | _, environment, _, .bool, _, tablePure =>
      (Exact.Enumerate.Universe.categoricalMeaning environment tablePure).bind
        (FirstOrderInterpretation.ret
          (by
            simp [Exact.Enumerate.Universe.indexBool, Exact.Enumerate.Universe.boolLiteral,
              Core.Pure, Phrase.admitted, total_reads]))
  | _, environment, _, @Exact.Enumerate.Universe.index _ _, _, tablePure =>
      Exact.Enumerate.Universe.categoricalMeaning environment tablePure
  | context, environment, .product leftType rightType, .product left right, _, tablePure => by
      have tableOrder :=
        (Exact.Enumerate.Universe.product left right).dense_firstOrder (FirstOrder.real .nonneg)
      have tableVar : Core.Pure (.var (.tail .head) : Val
        (leftType :: (Exact.Enumerate.Universe.product left right).Dense (.real .nonneg) :: context)
        ((Exact.Enumerate.Universe.product left right).Dense (.real .nonneg))) :=
        (Exact.Enumerate.Universe.product left right).dense_total
          Exact.Enumerate.Universe.nnreal_total
      have pointVar : Core.Pure (.var .head : Val
        (leftType :: (Exact.Enumerate.Universe.product left right).Dense (.real .nonneg) :: context)
        leftType) := left.ty_total
      have row :=
        left.lookup_pure (right.dense_total Exact.Enumerate.Universe.nnreal_total) tableVar pointVar
      have marginal :=
        left.tabulate_pure Exact.Enumerate.Universe.nnreal_total (right.total_pure row)
      have outcome : Core.Pure (Phrase.pair (.var (.tail .head)) (.var .head) : Val
        (rightType ::
          leftType ::
          (Exact.Enumerate.Universe.product left right).Dense (.real .nonneg) ::
          context)
        (.product leftType rightType)) := by
        simp [Core.Pure, Phrase.admitted, left.ty_total, right.ty_total]
      exact (FirstOrderInterpretation.ret (o := tableOrder) tablePure).bind
        ((left.drawMeaning (FirstOrderContext.cons tableOrder environment) marginal).bind
          ((right.drawMeaning
              (FirstOrderContext.cons left.firstOrder
                (FirstOrderContext.cons tableOrder environment))
              row).bind
            (FirstOrderInterpretation.ret outcome)))
  | context, environment, .sum leftType rightType, .sum left right, _, tablePure => by
      have tableOrder :=
        (Exact.Enumerate.Universe.sum left right).dense_firstOrder (FirstOrder.real .nonneg)
      have first : Core.Pure (Phrase.projectFirst (.var (.tail .head) : Val
        (.index [2] :: (Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg) :: context)
        ((Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg)))) := by
        simp [Core.Pure, Phrase.admitted, total_reads, Exact.Enumerate.Universe.Dense,
          left.dense_total Exact.Enumerate.Universe.nnreal_total,
          right.dense_total Exact.Enumerate.Universe.nnreal_total]
      have second : Core.Pure (Phrase.projectSecond (.var (.tail .head) : Val
        (.index [2] :: (Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg) :: context)
        ((Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg)))) := by
        simp [Core.Pure, Phrase.admitted, total_reads, Exact.Enumerate.Universe.Dense,
          left.dense_total Exact.Enumerate.Universe.nnreal_total,
          right.dense_total Exact.Enumerate.Universe.nnreal_total]
      have weights : Core.Pure (Phrase.tabulate (Phrase.ite
        (Exact.Enumerate.Universe.indexBool (.var .head))
        (right.total (.projectSecond (.var (.tail .head))))
        (left.total (.projectFirst (.var (.tail .head))))) :
        Val ((Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg) :: context)
          (.tensor [2] (.real .nonneg))) := by
        have both := And.intro (right.total_pure second) (left.total_pure first)
        simp only [Core.Pure] at both
        simp [Exact.Enumerate.Universe.indexBool, Exact.Enumerate.Universe.boolLiteral, Core.Pure,
          Phrase.admitted, total_reads, both]
      have scrutinee : Core.Pure (Phrase.ite (Exact.Enumerate.Universe.indexBool (.var .head))
        (.inr .unit) (.inl .unit) :
        Val
          (.index [2] :: (Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg) :: context)
          (.sum .unit .unit)) := by
        simp [Exact.Enumerate.Universe.indexBool, Exact.Enumerate.Universe.boolLiteral, Core.Pure,
          Phrase.admitted, total_reads]
      have leftTable : Core.Pure (Phrase.projectFirst (.var (.tail (.tail .head)) : Val
        (.unit ::
          .index [2] ::
          (Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg) ::
          context)
        ((Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg)))) := by
        simp [Core.Pure, Phrase.admitted, total_reads, Exact.Enumerate.Universe.Dense,
          left.dense_total Exact.Enumerate.Universe.nnreal_total,
          right.dense_total Exact.Enumerate.Universe.nnreal_total]
      have rightTable : Core.Pure (Phrase.projectSecond (.var (.tail (.tail .head)) : Val
        (.unit ::
          .index [2] ::
          (Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg) ::
          context)
        ((Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg)))) := by
        simp [Core.Pure, Phrase.admitted, total_reads, Exact.Enumerate.Universe.Dense,
          left.dense_total Exact.Enumerate.Universe.nnreal_total,
          right.dense_total Exact.Enumerate.Universe.nnreal_total]
      have below := FirstOrderContext.cons FirstOrder.unit
        (FirstOrderContext.cons (FirstOrder.index [2])
          (FirstOrderContext.cons tableOrder environment))
      have onLeft : Core.Pure (Phrase.inl (.var .head) : Val
        (leftType ::
          .unit ::
          .index [2] ::
          (Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg) ::
          context)
        (.sum leftType rightType)) := by
        simp [Core.Pure, Phrase.admitted, left.ty_total, right.ty_total]
      have onRight : Core.Pure (Phrase.inr (.var .head) : Val
        (rightType ::
          .unit ::
          .index [2] ::
          (Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg) ::
          context)
        (.sum leftType rightType)) := by
        simp [Core.Pure, Phrase.admitted, left.ty_total, right.ty_total]
      exact (FirstOrderInterpretation.ret (o := tableOrder) tablePure).bind
        ((Exact.Enumerate.Universe.categoricalMeaning
            (FirstOrderContext.cons tableOrder environment) weights).bind
          (FirstOrderInterpretation.sumCases FirstOrder.unit FirstOrder.unit scrutinee
            ((left.drawMeaning below leftTable).bind (FirstOrderInterpretation.ret onLeft))
            ((right.drawMeaning below rightTable).bind (FirstOrderInterpretation.ret onRight))))

/-! ### The draw's law -/

/-- Lanes whose weights sum to zero each weigh zero. -/
theorem _root_.RePPL.Inference.Exact.Enumerate.Universe.weight_zero_of_total {ι : Type} :
    (lanes : List ι) →
      (weights : ι → NNReal) →
      NNReal.additiveLaws.listSum (lanes.map weights) = NNReal.zero →
      ∀ lane ∈ lanes, weights lane = NNReal.zero
  | [], _, _, _, member => nomatch member
  | first :: rest, weights, total, lane, member => by
      have split := NNReal.add_eq_zero_iff.mp total
      cases List.mem_cons.mp member with
      | inl same => rw [same]; exact split.1
      | inr later => exact weight_zero_of_total rest weights split.2 lane later

/-- A lane draw times its lanes' total is the lanes' weighted point masses, at
every total: at total zero both sides are zero. -/
theorem _root_.RePPL.Inference.Exact.Enumerate.Universe.laneDraw_scaled (count : Nat) [NeZero count]
    (weights : Shape.Index [count] → NNReal) :
    Measure.smul (ENNReal.finite (laneTotal count weights)) (laneDraw count weights) =
      Measure.listSum ((indexLanes count).list.map fun lane =>
        Measure.smul (ENNReal.finite (weights lane)) (Measure.dirac _ lane)) := by
  by_cases zero : laneTotal count weights = NNReal.zero
  · rw [zero]
    refine (Measure.zero_smul _).trans (Measure.listSum_zero _ fun measure member => ?_).symm
    obtain ⟨lane, listed, rfl⟩ := List.mem_map.mp member
    rw [Exact.Enumerate.Universe.weight_zero_of_total _ weights zero lane listed]
    exact Measure.zero_smul _
  · rw [laneDraw_positive count weights zero, categorical, Measure.smul_listSum, List.map_map]
    unfold laneTotal at zero
    refine congrArg Measure.listSum (List.map_congr_left fun lane _ => ?_)
    show Measure.smul _ (Measure.smul _ _) = _
    rw [Measure.smul_smul]
    unfold categoricalShare laneTotal
    rw [ENNReal.finite_mul_finite, NNReal.mul_div_cancel _ zero]

/-- The two lanes of `[2]`, in enumeration order. -/
theorem _root_.RePPL.Inference.Exact.Enumerate.Universe.lanes_two :
    (indexLanes 2).list = [(0, ()), (1, ())] :=
  rfl

/-- The draw's law: a table is its mass times the draw. -/
theorem _root_.RePPL.Inference.Exact.Enumerate.Universe.draw_law :
    {context : Ctx} →
      (environment : FirstOrderContext context) →
      {ty : Ty} →
      (space : Exact.Enumerate.Universe ty) →
      {table : Val context (space.Dense (.real .nonneg))} →
      (tablePure : Core.Pure table) →
      (meaning : FirstOrderInterpretation environment space.firstOrder (space.drawCode table)) →
      (input : Env base context) →
      Measure.smul (ENNReal.finite (space.mass (table.eval base tablePure input)))
          (meaning.kernel input) = space.measure space.firstOrder (table.eval base tablePure input)
  | _, _, _, .unit, _, _, meaning, input => by
      erw [FirstOrderInterpretation.kernel_ret_eval rfl meaning input]
      exact (congrArg (fun weight => Measure.smul (ENNReal.finite weight) _)
          (NNReal.additiveLaws.add_zero _)).trans
        (Measure.add_zero _).symm
  | _, _, _, @Exact.Enumerate.Universe.index extent nonzero, _, tablePure, meaning, input => by
      erw [Distributions.Categorical.Law.code_reading tablePure meaning input]
      refine (@Exact.Enumerate.Universe.laneDraw_scaled extent nonzero _).trans ?_
      unfold Exact.Enumerate.Universe.measure Exact.RuntimeTable.measure Exact.Enumerate.Universe.rows
      rw [List.map_map]
      rfl
  | context, environment, _, .bool, table, tablePure, meaning, input => by
      have boolPure : Core.Pure (Exact.Enumerate.Universe.indexBool (.var .head) : Val
        (.index [2] :: context) .bool) := by
        simp [Exact.Enumerate.Universe.indexBool, Exact.Enumerate.Universe.boolLiteral, Core.Pure,
          Phrase.admitted, total_reads]
      have atFalse :
          (Exact.Enumerate.Universe.indexBool (.var .head) : Val (.index [2] :: context) .bool).eval
                base boolPure ((0, ()), input) = false := by
        simp only [Exact.Enumerate.Universe.indexBool, Exact.Enumerate.Universe.boolLiteral,
          phrase_eval, Var.get]
        rfl
      have atTrue :
          (Exact.Enumerate.Universe.indexBool (.var .head) : Val (.index [2] :: context) .bool).eval
                base boolPure ((1, ()), input) = true := by
        simp only [Exact.Enumerate.Universe.indexBool, Exact.Enumerate.Universe.boolLiteral,
          phrase_eval, Var.get]
        rfl
      erw [FirstOrderInterpretation.kernel_bind_ret (FirstOrder.index [2]) boolPure meaning
          (FirstOrderInterpretation.ret boolPure) input (MeasurableMap.from_discrete _ _),
        Distributions.Categorical.Law.code_reading tablePure
          (meaning.source (a := FirstOrder.index [2])) input,
        ← Measure.map_smul,
        show Exact.Enumerate.Universe.bool.mass (table.eval base tablePure input) =
          laneTotal 2 (table.eval base tablePure input) from rfl,
        Exact.Enumerate.Universe.laneDraw_scaled, Measure.listSum_map, List.map_map, Exact.Enumerate.Universe.lanes_two]
      simp only [List.map_cons, List.map_nil, Function.comp_def]
      erw [Measure.map_smul, Measure.map_smul, Measure.map_dirac, Measure.map_dirac, atFalse,
        atTrue]
      rfl
  | context, environment, .product leftType rightType, .product left right, table, tablePure,
      meaning, input => by
      have tableOrder :=
        (Exact.Enumerate.Universe.product left right).dense_firstOrder (FirstOrder.real .nonneg)
      have tableVar : Core.Pure (.var (.tail .head) : Val
        (leftType :: (Exact.Enumerate.Universe.product left right).Dense (.real .nonneg) :: context)
        ((Exact.Enumerate.Universe.product left right).Dense (.real .nonneg))) :=
        (Exact.Enumerate.Universe.product left right).dense_total
          Exact.Enumerate.Universe.nnreal_total
      have pointVar : Core.Pure (.var .head : Val
        (leftType :: (Exact.Enumerate.Universe.product left right).Dense (.real .nonneg) :: context)
        leftType) := left.ty_total
      have row :=
        left.lookup_pure (right.dense_total Exact.Enumerate.Universe.nnreal_total) tableVar pointVar
      have marginal :=
        left.tabulate_pure Exact.Enumerate.Universe.nnreal_total (right.total_pure row)
      have outcome : Core.Pure (Phrase.pair (.var (.tail .head)) (.var .head) : Val
        (rightType ::
          leftType ::
          (Exact.Enumerate.Universe.product left right).Dense (.real .nonneg) ::
          context)
        (.product leftType rightType)) := by
        simp [Core.Pure, Phrase.admitted, left.ty_total, right.ty_total]
      have outer := FirstOrderContext.cons tableOrder environment
      have middle := FirstOrderContext.cons left.firstOrder outer
      have leftMeaning := left.drawMeaning outer marginal
      have rightMeaning := right.drawMeaning middle row
      have pairMeaning := FirstOrderInterpretation.ret
        (e := FirstOrderContext.cons right.firstOrder middle)
        (o := (Exact.Enumerate.Universe.product left right).firstOrder) outcome
      have inner := rightMeaning.bind pairMeaning
      have rowEval : ∀ point,
          (left.lookup (.var (.tail .head)) (.var .head) : Val
                (leftType ::
                  (Exact.Enumerate.Universe.product left right).Dense (.real .nonneg) ::
                  context)
                (right.Dense (.real .nonneg))).eval
              base row (point, (table.eval base tablePure input, input)) =
            left.read base (table.eval base tablePure input) point := by
        intro point
        rw [left.eval_lookup base (right.dense_total Exact.Enumerate.Universe.nnreal_total) tableVar
            pointVar]
        simp only [phrase_eval, Var.get]
      have marginalRead : ∀ point,
          left.read base
              ((left.tabulate (right.total (left.lookup (.var (.tail .head)) (.var .head)))).eval
                base marginal (table.eval base tablePure input, input))
              point = right.mass (left.read base (table.eval base tablePure input) point) := by
        intro point
        rw [left.eval_tabulate base Exact.Enumerate.Universe.nnreal_total (right.total_pure row),
          right.eval_total base NNReal.additiveLaws rfl Exact.Enumerate.Universe.additive_zero row,
          rowEval]
        rfl
      have massEq : (Exact.Enumerate.Universe.product left right).mass
            (table.eval base tablePure input) =
          left.mass
            ((left.tabulate (right.total (left.lookup (.var (.tail .head)) (.var .head)))).eval base
              marginal (table.eval base tablePure input, input)) := by
        unfold Exact.Enumerate.Universe.mass
        simp only [Exact.Enumerate.Universe.elements]
        rw [List.map_flatMap, NNReal.additiveLaws.listSum_flatMap]
        exact congrArg NNReal.additiveLaws.listSum
          (List.map_congr_left fun point _ =>
            (congrArg NNReal.additiveLaws.listSum List.map_map).trans (marginalRead point).symm)
      have pairMeasurable : ∀ point,
          MeasurableMap right.firstOrder.space
            (Exact.Enumerate.Universe.product left right).firstOrder.space fun second =>
              (Phrase.pair (.var (.tail .head)) (.var .head) : Val
                  (rightType ::
                    leftType ::
                    (Exact.Enumerate.Universe.product left right).Dense (.real .nonneg) ::
                    context)
                  (.product leftType rightType)).eval
                base outcome
                (second, (point, (table.eval base tablePure input, input))) := fun point =>
                  MeasurableMap.comp
                    (Meaning.Measurable.Evidence.valueMeasurable
                      (FirstOrderContext.cons right.firstOrder middle)
                      (Exact.Enumerate.Universe.product left right).firstOrder _ outcome)
                    (Space.pair_measurable (MeasurableMap.identity right.firstOrder.space)
                      (MeasurableMap.constant right.firstOrder.space middle.space _))
      erw [FirstOrderInterpretation.kernel_ret_bind tableOrder tablePure meaning
          (leftMeaning.bind inner) input,
        FirstOrderInterpretation.kernel_bind leftMeaning inner, massEq, ← Measure.smul_bind,
        left.draw_law outer marginal leftMeaning]
      unfold Exact.Enumerate.Universe.measure Exact.RuntimeTable.measure Exact.Enumerate.Universe.rows
      rw [Measure.listSum_bind]
      simp only [Exact.Enumerate.Universe.elements, List.map_map, List.map_flatMap,
        Function.comp_def]
      rw [Measure.listSum_flatMap]
      refine congrArg Measure.listSum (List.map_congr_left fun point _ => ?_)
      rw [Measure.smul_bind, Measure.dirac_bind, Kernel.precomp_apply,
        FirstOrderInterpretation.kernel_bind_ret right.firstOrder outcome inner pairMeaning _
          (pairMeasurable point),
        marginalRead point, ← Measure.map_smul]
      have law :=
        right.draw_law middle row rightMeaning (point, (table.eval base tablePure input, input))
      rw [rowEval point] at law
      rw [law]
      unfold Exact.Enumerate.Universe.measure Exact.RuntimeTable.measure Exact.Enumerate.Universe.rows
      rw [Measure.listSum_map, List.map_map, List.map_map]
      refine congrArg Measure.listSum (List.map_congr_left fun second _ => ?_)
      simp only [Function.comp_def]
      rw [Measure.map_smul, Measure.map_dirac]
      simp only [phrase_eval, Var.get]
      rfl
  | context, environment, .sum leftType rightType, .sum left right, table, tablePure,
      meaning, input => by
      have tableOrder :=
        (Exact.Enumerate.Universe.sum left right).dense_firstOrder (FirstOrder.real .nonneg)
      have first : Core.Pure (Phrase.projectFirst (.var (.tail .head) : Val
        (.index [2] :: (Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg) :: context)
        ((Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg)))) := by
        simp [Core.Pure, Phrase.admitted, total_reads, Exact.Enumerate.Universe.Dense,
          left.dense_total Exact.Enumerate.Universe.nnreal_total,
          right.dense_total Exact.Enumerate.Universe.nnreal_total]
      have second : Core.Pure (Phrase.projectSecond (.var (.tail .head) : Val
        (.index [2] :: (Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg) :: context)
        ((Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg)))) := by
        simp [Core.Pure, Phrase.admitted, total_reads, Exact.Enumerate.Universe.Dense,
          left.dense_total Exact.Enumerate.Universe.nnreal_total,
          right.dense_total Exact.Enumerate.Universe.nnreal_total]
      have weights : Core.Pure (Phrase.tabulate (Phrase.ite
        (Exact.Enumerate.Universe.indexBool (.var .head))
        (right.total (.projectSecond (.var (.tail .head))))
        (left.total (.projectFirst (.var (.tail .head))))) :
        Val ((Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg) :: context)
          (.tensor [2] (.real .nonneg))) := by
        have both := And.intro (right.total_pure second) (left.total_pure first)
        simp only [Core.Pure] at both
        simp [Exact.Enumerate.Universe.indexBool, Exact.Enumerate.Universe.boolLiteral, Core.Pure,
          Phrase.admitted, total_reads, both]
      have scrutinee : Core.Pure (Phrase.ite (Exact.Enumerate.Universe.indexBool (.var .head))
        (.inr .unit) (.inl .unit) :
        Val
          (.index [2] :: (Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg) :: context)
          (.sum .unit .unit)) := by
        simp [Exact.Enumerate.Universe.indexBool, Exact.Enumerate.Universe.boolLiteral, Core.Pure,
          Phrase.admitted, total_reads]
      have leftTable : Core.Pure (Phrase.projectFirst (.var (.tail (.tail .head)) : Val
        (.unit ::
          .index [2] ::
          (Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg) ::
          context)
        ((Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg)))) := by
        simp [Core.Pure, Phrase.admitted, total_reads, Exact.Enumerate.Universe.Dense,
          left.dense_total Exact.Enumerate.Universe.nnreal_total,
          right.dense_total Exact.Enumerate.Universe.nnreal_total]
      have rightTable : Core.Pure (Phrase.projectSecond (.var (.tail (.tail .head)) : Val
        (.unit ::
          .index [2] ::
          (Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg) ::
          context)
        ((Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg)))) := by
        simp [Core.Pure, Phrase.admitted, total_reads, Exact.Enumerate.Universe.Dense,
          left.dense_total Exact.Enumerate.Universe.nnreal_total,
          right.dense_total Exact.Enumerate.Universe.nnreal_total]
      have outer := FirstOrderContext.cons tableOrder environment
      have below :=
        FirstOrderContext.cons FirstOrder.unit (FirstOrderContext.cons (FirstOrder.index [2]) outer)
      have onLeft : Core.Pure (Phrase.inl (.var .head) : Val
        (leftType ::
          .unit ::
          .index [2] ::
          (Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg) ::
          context)
        (.sum leftType rightType)) := by
        simp [Core.Pure, Phrase.admitted, left.ty_total, right.ty_total]
      have onRight : Core.Pure (Phrase.inr (.var .head) : Val
        (rightType ::
          .unit ::
          .index [2] ::
          (Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg) ::
          context)
        (.sum leftType rightType)) := by
        simp [Core.Pure, Phrase.admitted, left.ty_total, right.ty_total]
      have leftMeaning := left.drawMeaning below leftTable
      have rightMeaning := right.drawMeaning below rightTable
      have leftReturn := FirstOrderInterpretation.ret
        (e := FirstOrderContext.cons left.firstOrder below)
        (o := (Exact.Enumerate.Universe.sum left right).firstOrder) onLeft
      have rightReturn := FirstOrderInterpretation.ret
        (e := FirstOrderContext.cons right.firstOrder below)
        (o := (Exact.Enumerate.Universe.sum left right).firstOrder) onRight
      have leftBranch := leftMeaning.bind leftReturn
      have rightBranch := rightMeaning.bind rightReturn
      have caseMeaning : FirstOrderInterpretation
          (FirstOrderContext.cons (FirstOrder.index [2]) outer)
          (Exact.Enumerate.Universe.sum left right).firstOrder
          (.sumCases
            (Phrase.ite (Exact.Enumerate.Universe.indexBool (.var .head)) (.inr .unit) (.inl .unit))
            (.bind (left.drawCode (.projectFirst (.var (.tail (.tail .head)))))
              (.ret (.inl (.var .head))))
            (.bind (right.drawCode (.projectSecond (.var (.tail (.tail .head)))))
              (.ret (.inr (.var .head))))) :=
        FirstOrderInterpretation.sumCases FirstOrder.unit FirstOrder.unit scrutinee leftBranch
          rightBranch
      have laneMeaning := Exact.Enumerate.Universe.categoricalMeaning outer weights
      have weight0 :
          (Phrase.tabulate (Phrase.ite (Exact.Enumerate.Universe.indexBool (.var .head))
                  (right.total (.projectSecond (.var (.tail .head))))
                  (left.total (.projectFirst (.var (.tail .head))))) :
                  Val ((Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg) :: context)
                    (.tensor [2] (.real .nonneg))).eval
                base weights (table.eval base tablePure input, input) (0, ()) =
              left.mass (table.eval base tablePure input).1 := by
        simp only [phrase_eval, Exact.Enumerate.Universe.indexBool,
          Exact.Enumerate.Universe.boolLiteral, Var.get]
        rw [left.eval_total base NNReal.additiveLaws rfl Exact.Enumerate.Universe.additive_zero
            first]
        simp only [phrase_eval, Var.get]
        rfl
      have weight1 :
          (Phrase.tabulate (Phrase.ite (Exact.Enumerate.Universe.indexBool (.var .head))
                  (right.total (.projectSecond (.var (.tail .head))))
                  (left.total (.projectFirst (.var (.tail .head))))) :
                  Val ((Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg) :: context)
                    (.tensor [2] (.real .nonneg))).eval
                base weights (table.eval base tablePure input, input) (1, ()) =
              right.mass (table.eval base tablePure input).2 := by
        simp only [phrase_eval, Exact.Enumerate.Universe.indexBool,
          Exact.Enumerate.Universe.boolLiteral, Var.get]
        rw [right.eval_total base NNReal.additiveLaws rfl Exact.Enumerate.Universe.additive_zero
            second]
        simp only [phrase_eval, Var.get]
        rfl
      have massEq : (Exact.Enumerate.Universe.sum left right).mass
            (table.eval base tablePure input) =
          laneTotal 2
            ((Phrase.tabulate (Phrase.ite (Exact.Enumerate.Universe.indexBool (.var .head))
                (right.total (.projectSecond (.var (.tail .head))))
                (left.total (.projectFirst (.var (.tail .head))))) :
                Val ((Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg) :: context)
                  (.tensor [2] (.real .nonneg))).eval
              base weights (table.eval base tablePure input, input)) := by
        unfold Exact.Enumerate.Universe.mass laneTotal
        rw [Exact.Enumerate.Universe.lanes_two]
        simp only [Exact.Enumerate.Universe.elements]
        rw [List.map_append, NNReal.additiveLaws.listSum_append, List.map_map, List.map_map]
        exact (congr (congrArg NNReal.additiveLaws.add weight0.symm) weight1.symm).trans
          (congrArg (NNReal.additiveLaws.add _) (NNReal.additiveLaws.add_zero _).symm)
      have branchMeasurable : ∀ {side : Ty} (order : FirstOrder side)
          {value : Val
            (side ::
              .unit ::
              .index [2] ::
              (Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg) ::
              context)
            (.sum leftType rightType)}
          (valuePure : Core.Pure value) (lane : Shape.Index [2]),
          MeasurableMap order.space (Exact.Enumerate.Universe.sum left right).firstOrder.space
            fun point =>
              value.eval base valuePure
                (point,
                  ((),
                    (lane, (table.eval base tablePure input, input)))) := fun order _ valuePure _ =>
                      MeasurableMap.comp
                        (Meaning.Measurable.Evidence.valueMeasurable
                          (FirstOrderContext.cons order below)
                          (Exact.Enumerate.Universe.sum left right).firstOrder _ valuePure)
                        (Space.pair_measurable (MeasurableMap.identity order.space)
                          (MeasurableMap.constant order.space below.space _))
      erw [FirstOrderInterpretation.kernel_ret_bind tableOrder tablePure meaning
          (laneMeaning.bind caseMeaning) input,
        FirstOrderInterpretation.kernel_bind laneMeaning caseMeaning,
        Distributions.Categorical.Law.code_reading weights laneMeaning, massEq,
        ← Measure.smul_bind, Exact.Enumerate.Universe.laneDraw_scaled, Measure.listSum_bind, List.map_map, Exact.Enumerate.Universe.lanes_two]
      unfold Exact.Enumerate.Universe.measure Exact.RuntimeTable.measure Exact.Enumerate.Universe.rows
      simp only [Exact.Enumerate.Universe.elements, List.map_append, List.map_map,
        Function.comp_def, List.map_cons, List.map_nil]
      rw [Measure.listSum_append]
      show Measure.add _ (Measure.add _ (Measure.zero _)) = _
      rw [Measure.add_zero]
      refine congr (congrArg Measure.add ?_) ?_
      · erw [Measure.smul_bind, Measure.dirac_bind, Kernel.precomp_apply,
          FirstOrderInterpretation.kernel_sumCases_apply FirstOrder.unit FirstOrder.unit
            caseMeaning leftBranch rightBranch scrutinee]
        have pick :
            (Phrase.ite (Exact.Enumerate.Universe.indexBool (.var .head)) (.inr .unit)
                    (.inl .unit) :
                    Val
                      (.index [2] ::
                        (Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg) ::
                        context)
                      (.sum .unit .unit)).eval
                  base scrutinee ((0, ()), (table.eval base tablePure input, input)) = .inl () := by
          simp only [phrase_eval, Exact.Enumerate.Universe.indexBool,
            Exact.Enumerate.Universe.boolLiteral, Var.get]
          rfl
        rw [pick]
        show Measure.smul _ (leftBranch.kernel _) = _
        rw [FirstOrderInterpretation.kernel_bind_ret left.firstOrder onLeft leftBranch leftReturn _
            (branchMeasurable left.firstOrder onLeft _),
          weight0, ← Measure.map_smul]
        have law := left.draw_law below leftTable leftMeaning
          ((), ((0, ()), (table.eval base tablePure input, input)))
        simp only [phrase_eval, Var.get] at law
        rw [law]
        unfold Exact.Enumerate.Universe.measure Exact.RuntimeTable.measure Exact.Enumerate.Universe.rows
        rw [Measure.listSum_map, List.map_map, List.map_map]
        refine congrArg Measure.listSum (List.map_congr_left fun point _ => ?_)
        simp only [Function.comp_def]
        rw [Measure.map_smul, Measure.map_dirac]
        simp only [phrase_eval, Var.get]
        rfl
      · erw [Measure.smul_bind, Measure.dirac_bind, Kernel.precomp_apply,
          FirstOrderInterpretation.kernel_sumCases_apply FirstOrder.unit FirstOrder.unit
            caseMeaning leftBranch rightBranch scrutinee]
        have pick :
            (Phrase.ite (Exact.Enumerate.Universe.indexBool (.var .head)) (.inr .unit)
                    (.inl .unit) :
                    Val
                      (.index [2] ::
                        (Exact.Enumerate.Universe.sum left right).Dense (.real .nonneg) ::
                        context)
                      (.sum .unit .unit)).eval
                  base scrutinee ((1, ()), (table.eval base tablePure input, input)) = .inr () := by
          simp only [phrase_eval, Exact.Enumerate.Universe.indexBool,
            Exact.Enumerate.Universe.boolLiteral, Var.get]
          rfl
        rw [pick]
        show Measure.smul _ (rightBranch.kernel _) = _
        rw [FirstOrderInterpretation.kernel_bind_ret right.firstOrder onRight rightBranch
            rightReturn _ (branchMeasurable right.firstOrder onRight _),
          weight1, ← Measure.map_smul]
        have law := right.draw_law below rightTable rightMeaning
          ((), ((1, ()), (table.eval base tablePure input, input)))
        simp only [phrase_eval, Var.get] at law
        rw [law]
        unfold Exact.Enumerate.Universe.measure Exact.RuntimeTable.measure Exact.Enumerate.Universe.rows
        rw [Measure.listSum_map, List.map_map, List.map_map]
        refine congrArg Measure.listSum (List.map_congr_left fun point _ => ?_)
        simp only [Function.comp_def]
        rw [Measure.map_smul, Measure.map_dirac]
        simp only [phrase_eval, Var.get]
        rfl

/-- A dense table's total is its mass. -/
theorem _root_.RePPL.Inference.Exact.Enumerate.Universe.measure_univ {ty : Ty} (result : FirstOrder ty)
    (space : Exact.Enumerate.Universe ty) (table : (space.Dense (.real .nonneg)).denote base) :
    space.measure result table Set.univ = ENNReal.finite (space.mass table) := by
  rw [Exact.Enumerate.Universe.measure, Exact.RuntimeTable.measure_univ]
  unfold Exact.RuntimeTable.mass Exact.Enumerate.Universe.rows
  rw [List.map_map]
  rfl

/-- A dense table's measure at a point is its entry there. -/
theorem _root_.RePPL.Inference.Exact.Enumerate.Universe.measure_singleton {ty : Ty}
    (result : FirstOrder ty) (space : Exact.Enumerate.Universe ty)
    (table : (space.Dense (.real .nonneg)).denote base) (point : ty.denote base) :
    space.measure result table (Set.singleton point) =
      ENNReal.finite (space.read base table point) := by
  have single := result.singleton_measurable point
  unfold Exact.Enumerate.Universe.measure Exact.RuntimeTable.measure Exact.Enumerate.Universe.rows
  rw [Measure.listSum_apply _ single, List.map_map, List.map_map]
  refine (ENNReal.additiveLaws.listSum_map_eq_single _ point (space.elements_nodup base)
      (space.mem_elements base point) _ fun other _ different => ?_).trans
    ?_
  · show Measure.smul _ (Measure.dirac _ other) (Set.singleton point) = ENNReal.zero
    rw [Measure.smul_apply_measurable _ _ single,
      Measure.dirac_apply_of_not_mem _ other single different, ENNReal.mul_zero]
  · show Measure.smul _ (Measure.dirac _ point) (Set.singleton point) = _
    rw [Measure.smul_apply_measurable _ _ single, Measure.dirac_apply_of_mem _ point single rfl,
      ENNReal.mul_one]

/-- The entry of the table bound at the head at the point beneath it. -/
def _root_.RePPL.Inference.Exact.Enumerate.Universe.readCode {ty : Ty}
    (space : Exact.Enumerate.Universe ty) {context : Ctx} :
    Val (space.Dense (.real .nonneg) :: ty :: context) (.real .nonneg) :=
  ch% point, table ⊢ space.lookup table point

theorem _root_.RePPL.Inference.Exact.Enumerate.Universe.readCode_table_pure {ty : Ty}
    (space : Exact.Enumerate.Universe ty) {context : Ctx} :
    Core.Pure (.var .head : Val (space.Dense (.real .nonneg) :: ty :: context) _) := by
  simp [Core.Pure, Phrase.admitted, space.dense_total Exact.Enumerate.Universe.nnreal_total]

theorem _root_.RePPL.Inference.Exact.Enumerate.Universe.readCode_point_pure {ty : Ty}
    (space : Exact.Enumerate.Universe ty) {context : Ctx} :
    Core.Pure (.var (.tail .head) : Val (space.Dense (.real .nonneg) :: ty :: context) _) := by
  simp [Core.Pure, Phrase.admitted, space.ty_total]

theorem _root_.RePPL.Inference.Exact.Enumerate.Universe.readCode_pure {ty : Ty}
    (space : Exact.Enumerate.Universe ty) {context : Ctx} :
    Core.Pure (space.readCode (context := context)) :=
  space.lookup_pure Exact.Enumerate.Universe.nnreal_total space.readCode_table_pure
    space.readCode_point_pure

theorem _root_.RePPL.Inference.Exact.Enumerate.Universe.readCode_eval {ty : Ty} (result : FirstOrder ty)
    (space : Exact.Enumerate.Universe ty) {context : Ctx}
    (table : (space.Dense (.real .nonneg)).denote base) (point : ty.denote base)
    (input : Env base context) :
    ENNReal.finite ((space.readCode (context := context)).eval base space.readCode_pure
        (table, point, input)) = space.measure result table (Set.singleton point) := by
  rw [Exact.Enumerate.Universe.measure_singleton]
  refine congrArg ENNReal.finite
    ((space.eval_lookup base Exact.Enumerate.Universe.nnreal_total space.readCode_table_pure
        space.readCode_point_pure _).trans
      ?_)
  simp only [phrase_eval, Var.get]

/-- Dense tables over a universe, as a table form. -/
noncomputable def _root_.RePPL.Inference.Exact.Enumerate.Universe.denseForm {ty : Ty}
    (space : Exact.Enumerate.Universe ty) : Exact.Enumerate.Form.TableForm space.firstOrder where
  Table := space.Dense (.real .nonneg)
  table := space.dense_firstOrder (FirstOrder.real .nonneg)
  measure := space.measure space.firstOrder
  expect := space.expectCode
  expect_pure := space.expectCode_pure
  expect_eval := fun {_} environment {_} testPure rows input =>
    space.expectCode_eval space.firstOrder environment testPure rows input
  draw := fun {context} => ch% table ⊢ space.drawCode table
  drawMeaning := fun environment =>
    space.drawMeaning _ (table := .var .head)
      (space.dense_total Exact.Enumerate.Universe.nnreal_total)
  draw_kernel := fun environment rows input => by
    have law := space.draw_law
      (FirstOrderContext.cons (space.dense_firstOrder (FirstOrder.real .nonneg)) environment)
      (table := .var .head) (space.dense_total Exact.Enumerate.Universe.nnreal_total)
      (space.drawMeaning _ (table := .var .head)
        (space.dense_total Exact.Enumerate.Universe.nnreal_total))
      (rows, input)
    simp only [phrase_eval, Var.get] at law
    rw [Exact.Enumerate.Universe.measure_univ]
    exact law

end Universe

end RePPL.Inference.Enumerate
