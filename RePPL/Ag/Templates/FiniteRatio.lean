import RePPL.Ag.Templates.Importance
import RePPL.Ag.Finite
import RePPL.Ag.Derive.Template
import RePPL.Ag.Continuous.Presentation
import Problib.Probability.Finite.Interpretation.Rows
import Problib.Probability.Finite.Density
import Problib.Measure.Integral.Density.Basic
import Problib.Measure.Integral.Lebesgue.Algebra
import Trust.Claim

set_option autoImplicit false

/-! A finite model's density against a finite proposal, from their exact tables.

The importance template asks the model's density against the proposal's law.
When both are closed finite programs, the term evaluator computes each one's
exact table, whose weights are real terms, and soundness makes each table the
program's measure. The density is then read from the tables: the model's mass
at the draw over the proposal's mass at the draw. A proposal that reaches one
value by several branches has the sum of those branches as its mass there,
because a value's mass sums every row of the table that lists it. No branch is
priced alone.

`finiteMassDensity` answers one program's density against the counting measure
on a finite set of values that holds its support: its mass, as Church code
that compares the draw with each value and returns that value's mass, quoted
as the term it is. A rational mass quotes as its literal, so a program with
rational weights delivers rational code. `finiteRatio` answers the model's density against the proposal's law through
`ratioDensity`, from both programs' masses against the counting measure on the
union of their supports. Its exhibit reads both masses at the draw and divides.
Its obligations are propositions the kernel decides: the evaluator computes
both tables, the model charges no value the proposal misses, checked at each
value either table lists, and every mass has a quotation. A table itself is data, which `derive` would count as a
parameter the goal leaves open, so the producer reads each table from its
program. The goal then determines every parameter, and `@[template]` registers
it.

The draw is compared by `Literal`: code that tests the point at the head of the
context against a finite value. Atoms have it through `atomEq`, Booleans
through `ite`, the unit trivially, index lanes through `indexEq` against a lane
literal, and a sum through a case on its tag and its payload's test. Native
code carries Booleans, units, index lanes and sums but not atoms. -/

namespace RePPL.Ag.Templates

open Problib.Measure Problib.Probability Problib.Real
open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Ag.Continuous

/-! ### Comparing the draw with a finite value -/

/-- A value type whose finite values Church code can name and compare with the
point at the head of its context. -/
class Literal (ty : Ty) where
  decEq : DecidableEq (ty.denote Finite.base)
  total : ty.total = true
  equals : ty.denote Finite.base → Val [ty] .bool
  equals_pure : ∀ value, Pure (equals value)
  equals_measurable : ∀ (result : FirstOrder ty) value,
    ValueMeasurable (FirstOrderContext.cons result FirstOrderContext.nil) .bool (equals value)
      (equals_pure value)
  equals_embed : ∀ (result : FirstOrder ty) value point,
    (equals value).eval base (equals_pure value) (Finite.embed result point, ()) =
      @decide (point = value) (decEq point value)

attribute [reducible, instance] Literal.decEq

/-- Atoms compare by `atomEq`. -/
instance : Literal .atom where
  decEq := inferInstanceAs (DecidableEq String)
  total := rfl
  equals value := .atomEq (.var .head) (.atom value)
  equals_pure _ := rfl
  equals_measurable _ value :=
    ValueMeasurable.atomEq (ValueMeasurable.var _ .head) (ValueMeasurable.atom _ value)
  equals_embed _ _ _ := rfl

/-- Booleans compare by branching on the draw. -/
instance : Literal .bool where
  decEq := inferInstanceAs (DecidableEq Bool)
  total := rfl
  equals value := .ite (.var .head) (.bool value) (.bool !value)
  equals_pure _ := rfl
  equals_measurable _ value :=
    ValueMeasurable.ite (ValueMeasurable.var _ .head) (ValueMeasurable.bool _ value)
      (ValueMeasurable.bool _ !value)
  equals_embed _ value point := by
    cases value <;> cases point <;> rfl

/-- The unit's one value matches every draw. -/
instance : Literal .unit where
  decEq := inferInstanceAs (DecidableEq Unit)
  total := rfl
  equals _ := .bool true
  equals_pure _ := rfl
  equals_measurable _ _ := ValueMeasurable.bool _ true
  equals_embed _ _ _ := rfl

/-- Index lanes compare by `indexEq` against the lane's literal. -/
instance (shape : Shape) : Literal (.index shape) where
  decEq := Shape.decideEq shape
  total := rfl
  equals value := .indexEq (.var .head) (.literal (.index shape) value)
  equals_pure _ := rfl
  equals_measurable _ value :=
    ValueMeasurable.indexEq (ValueMeasurable.var _ .head)
      (ValueMeasurable.literal _ (.index shape) value)
  equals_embed _ _ _ := rfl

/-- A test written at the payload, read beneath the sum it was cased out of. -/
def beneathSum {bound : Ty} (sum : Ty) : Renaming [bound] [bound, sum]
  | _, .head => .head

/-- A sum compares the draw's tag, then its payload under the matching tag. -/
def sumEquals {left right : Ty} [Literal left] [Literal right] :
    (left.denote Finite.base ⊕ right.denote Finite.base) → Val [.sum left right] .bool
  | .inl value => .sumCases (.var .head)
      ((Literal.equals value).rename (beneathSum (.sum left right))) (.bool false)
  | .inr value => .sumCases (.var .head) (.bool false)
      ((Literal.equals value).rename (beneathSum (.sum left right)))

theorem sum_total {left right : Ty} [Literal left] [Literal right] :
    (Ty.sum left right).total = true :=
  Bool.and_eq_true_iff.mpr ⟨Literal.total, Literal.total⟩

theorem sumEquals_pure {left right : Ty} [Literal left] [Literal right] :
    (value : left.denote Finite.base ⊕ right.denote Finite.base) → Pure (sumEquals value)
  | .inl value => Bool.and_eq_true_iff.mpr ⟨sum_total, Bool.and_eq_true_iff.mpr
      ⟨((Literal.equals value).admitted_rename _).trans (Literal.equals_pure value), rfl⟩⟩
  | .inr value => Bool.and_eq_true_iff.mpr ⟨sum_total, Bool.and_eq_true_iff.mpr
      ⟨rfl, ((Literal.equals value).admitted_rename _).trans (Literal.equals_pure value)⟩⟩

instance {left right : Ty} [Literal left] [Literal right] : Literal (.sum left right) where
  decEq := inferInstanceAs (DecidableEq (left.denote Finite.base ⊕ right.denote Finite.base))
  total := sum_total
  equals := sumEquals
  equals_pure := sumEquals_pure
  equals_measurable result value := by
    cases value with
    | inl value =>
        exact ValueMeasurable.sumCases result.sum_left result.sum_right
          (ValueMeasurable.var _ .head)
          (ValueMeasurable.rename (Literal.equals_measurable result.sum_left value) _ _)
          (ValueMeasurable.bool _ false)
    | inr value =>
        exact ValueMeasurable.sumCases result.sum_left result.sum_right
          (ValueMeasurable.var _ .head) (ValueMeasurable.bool _ false)
          (ValueMeasurable.rename (Literal.equals_measurable result.sum_right value) _ _)
  equals_embed result value point := by
    cases value with
    | inl value =>
        cases point with
        | inl point =>
            change ((Literal.equals value).rename (beneathSum (.sum left right))).eval base _
              (Finite.embed result.sum_left point, (Sum.inl (Finite.embed result.sum_left point), ())) = _
            rw [Phrase.eval_rename]
            change (Literal.equals value).eval base _ (Finite.embed result.sum_left point, ()) = _
            rw [Literal.equals_embed result.sum_left value point]
            by_cases same : point = value
            · simp [same]
            · rw [decide_eq_false same]
              exact (decide_eq_false fun equal => same (Sum.inl.inj equal)).symm
        | inr point => rfl
    | inr value =>
        cases point with
        | inl point => rfl
        | inr point =>
            change ((Literal.equals value).rename (beneathSum (.sum left right))).eval base _
              (Finite.embed result.sum_right point, (Sum.inr (Finite.embed result.sum_right point), ())) = _
            rw [Phrase.eval_rename]
            change (Literal.equals value).eval base _ (Finite.embed result.sum_right point, ()) = _
            rw [Literal.equals_embed result.sum_right value point]
            by_cases same : point = value
            · simp [same]
            · rw [decide_eq_false same]
              exact (decide_eq_false fun equal => same (Sum.inr.inj equal)).symm

/-! ### A mass table as Church code -/

variable {ty : Ty}

/-- The weight of the first row whose value is the point, and zero past the
last row. -/
def lookupWeight {β : Type} [DecidableEq β] : List (β × Finite.NNTerm) → β → Finite.NNTerm
  | [], _ => Finite.NNTerm.zero
  | (value, weight) :: rest, point => if point = value then weight else lookupWeight rest point

/-- Rows read from a function at each value of a list give the function on the
list and zero off it. -/
theorem lookupWeight_map {β : Type} [DecidableEq β] (weight : β → Finite.NNTerm) (point : β) :
    (values : List β) →
      lookupWeight (values.map fun value => (value, weight value)) point =
        if point ∈ values then weight point else Finite.NNTerm.zero
  | [] => rfl
  | value :: rest => by
      rw [List.map_cons, lookupWeight, lookupWeight_map weight point rest]
      by_cases same : point = value
      · subst same
        simp
      · simp [same]

/-- Church code for a weight: its quotation, or zero where it has none. A mass
lookup is checked to quote every weight it reads, so the zero is never read. -/
def weightCode (weight : Finite.NNTerm) : Val [ty] .nnreal :=
  (Finite.quoteNN? weight.val).getD (.nnrat 0)

/-- Whether every row's weight has a quotation. -/
def quotes (rows : List (ty.denote Finite.base × Finite.NNTerm)) : Bool :=
  rows.all fun row => (Finite.quoteNN? (context := [ty]) row.2.val).isSome

theorem weightCode_pure (weight : Finite.NNTerm) : Pure (weightCode (ty := ty) weight) := by
  unfold weightCode
  cases quoted : (Finite.quoteNN? (context := [ty]) weight.val) with
  | none => rfl
  | some code => exact (Finite.quoteNN?_denote weight quoted).1

/-- A weight's code computes one real at every input. -/
theorem weightCode_constant (weight : Finite.NNTerm) :
    ∃ constant : NNReal, ∀ input : Env base [ty],
      (weightCode weight).eval base (weightCode_pure weight) input = constant := by
  generalize weightCode_pure weight = pure
  revert pure
  unfold weightCode
  cases quoted : (Finite.quoteNN? (context := [ty]) weight.val) with
  | none => exact fun _ => ⟨_, fun _ => rfl⟩
  | some code => exact fun pure => ⟨weight.denote, (Finite.quoteNN?_denote weight quoted).2⟩

/-- A quoted weight's code computes the weight. -/
theorem weightCode_eval {weight : Finite.NNTerm}
    (quoted : (Finite.quoteNN? (context := [ty]) weight.val).isSome = true)
    (input : Env base [ty]) :
    (weightCode weight).eval base (weightCode_pure weight) input = weight.denote := by
  generalize weightCode_pure weight = pure
  revert pure
  unfold weightCode
  obtain ⟨code, found⟩ := Option.isSome_iff_exists.mp quoted
  rw [found]
  exact fun _ => (Finite.quoteNN?_denote weight found).2 input

theorem weightCode_measurable (result : FirstOrder ty) (weight : Finite.NNTerm) :
    ValueMeasurable (FirstOrderContext.cons result FirstOrderContext.nil) .nnreal
      (weightCode weight) (weightCode_pure weight) := by
  obtain ⟨constant, eval⟩ := weightCode_constant (ty := ty) weight
  show MeasurableMap _ _ _
  rw [show (weightCode weight).eval base (weightCode_pure weight) = fun _ => constant from
    funext eval]
  exact MeasurableMap.constant _ _ constant

/-- Church code for a table of weights: compare the draw with each row's value
and return the first match's weight, or zero. -/
def massLookup [Literal ty] : List (ty.denote Finite.base × Finite.NNTerm) → Val [ty] .nnreal
  | [] => .nnrat 0
  | (value, weight) :: rest => .ite (Literal.equals value) (weightCode weight) (massLookup rest)

theorem massLookup_pure [Literal ty] :
    (rows : List (ty.denote Finite.base × Finite.NNTerm)) → Pure (massLookup rows)
  | [] => rfl
  | (value, weight) :: rest =>
      Bool.and_eq_true_iff.mpr ⟨Literal.equals_pure value,
        Bool.and_eq_true_iff.mpr ⟨weightCode_pure weight, massLookup_pure rest⟩⟩

theorem massLookup_measurable [Literal ty] (result : FirstOrder ty) :
    (rows : List (ty.denote Finite.base × Finite.NNTerm)) →
      ValueMeasurable (FirstOrderContext.cons result FirstOrderContext.nil) .nnreal
        (massLookup rows) (massLookup_pure rows)
  | [] => ValueMeasurable.nnrat _ 0
  | (value, weight) :: rest =>
      ValueMeasurable.ite (Literal.equals_measurable result value)
        (weightCode_measurable result weight) (massLookup_measurable result rest)

/-- At an embedded finite value the code returns the table's weight there. -/
theorem massLookup_embed [Literal ty] (result : FirstOrder ty) (point : ty.denote Finite.base) :
    (rows : List (ty.denote Finite.base × Finite.NNTerm)) → quotes rows = true →
      (massLookup rows).eval base (massLookup_pure rows) (Finite.embed result point, ()) =
        (lookupWeight rows point).denote
  | [], _ => NNReal.ofRat_zero.trans Finite.NNTerm.denote_zero.symm
  | (value, weight) :: rest, quoted => by
      simp only [quotes, List.all_cons, Bool.and_eq_true] at quoted
      have test := Literal.equals_embed result value point
      have tail := massLookup_embed result point rest quoted.2
      simp only [massLookup, Phrase.eval]
      split
      · rename_i accepted
        rw [test] at accepted
        rw [weightCode_eval quoted.1]
        simp [lookupWeight, of_decide_eq_true accepted]
      · rename_i refused
        rw [test] at refused
        rw [tail]
        simp [lookupWeight, of_decide_eq_false refused]

/-! ### One program's mass against a counting measure -/

/-- The rows of a table's mass at each value of a finite set: the table
regrouped at the set's values. -/
def massRows [Literal ty] (table : Finite.Table (ty.denote Finite.base))
    (points : FiniteSet (ty.denote Finite.base)) : List (ty.denote Finite.base × Finite.NNTerm) :=
  (table.regroup points.elements).weights

/-- The values two tables list, without repetition. -/
def jointPoints [Literal ty] (left right : Finite.Table (ty.denote Finite.base)) :
    FiniteSet (ty.denote Finite.base) :=
  FiniteSet.ofList (left.weights.map Prod.fst ++ right.weights.map Prod.fst)

/-- Unit weight at each value of a finite set. -/
def countingTable [Literal ty] (points : FiniteSet (ty.denote Finite.base)) :
    Finite.Table (ty.denote Finite.base) :=
  ⟨points.elements.map fun point => (point, Finite.NNTerm.one)⟩

/-- The counting measure on a finite set of values, as a constant kernel. -/
noncomputable def countingReference [Literal ty] {α : Type} (source : Space α)
    (result : FirstOrder ty) (points : FiniteSet (ty.denote Finite.base)) :
    Kernel source result.space :=
  Kernel.const source (Finite.embedTable result (countingTable points))

/-- A mass read at a listed value is the weight of the rows there. -/
theorem lookupWeight_massRows [Literal ty] (table : Finite.Table (ty.denote Finite.base))
    {points : FiniteSet (ty.denote Finite.base)} {point : ty.denote Finite.base}
    (member : point ∈ points.elements) :
    lookupWeight (massRows table points) point =
      table.weightWhere fun value => decide (value = point) := by
  rw [massRows, Finite.Table.regroup, lookupWeight_map, ite_eq_left member]

/-- A table is the counting measure on a set that holds its values, with the
table's mass at each value as its density. -/
@[trust_claim] theorem embedTable_counting [Literal ty] (result : FirstOrder ty)
    (table : Finite.Table (ty.denote Finite.base)) (points : FiniteSet (ty.denote Finite.base))
    (cover : ∀ row ∈ table.weights, row.1 ∈ points.elements)
    (quoted : quotes (massRows table points) = true) :
    Finite.embedTable result table =
      Measure.withDensity (Finite.embedTable result (countingTable points)) fun point =>
        ENNReal.finite ((massLookup (massRows table points)).eval base
          (massLookup_pure _) (point, ())) := by
  classical
  apply Measure.ext
  intro set measurable
  let holds : ty.denote Finite.base → Bool := fun value => decide (set (Finite.embed result value))
  have agree : ∀ value, set (Finite.embed result value) ↔ holds value = true :=
    fun _ => decide_eq_true_iff.symm
  rw [Finite.embedTable, Finite.Table.toMeasure_map_weightWhere _ table _ measurable holds
      fun row _ => agree row.1,
    ← Finite.Table.weightWhere_regroup table points.nodup cover holds,
    Measure.withDensity_apply _ _ measurable, ← lintegral_indicator _ set measurable,
    Finite.embedTable, Finite.Table.lintegral_toMeasure_map_integral _ (countingTable points) _ _
      (fun row _ => result.singleton_measurable _)
      (fun point => if holds point then table.weightWhere (fun value => decide (value = point))
        else Finite.NNTerm.zero)
      fun row listed => ?_,
    countingTable, Finite.Table.integral_ones]
  · rfl
  · obtain ⟨point, member, same⟩ := List.mem_map.mp listed
    subst same
    by_cases inside : set (Finite.embed result point)
    · rw [ennrealIndicator_of_mem inside, massLookup_embed result point _ quoted,
        lookupWeight_massRows table member]
      simp only [(agree point).mp inside, ↓reduceIte]
    · rw [ennrealIndicator_of_not_mem inside]
      have outside : holds point = false := Bool.eq_false_iff.mpr fun held => inside ((agree point).mpr held)
      simp only [outside, Bool.false_eq_true, ↓reduceIte, Finite.NNTerm.denote_zero]
      rfl

/-- The table the finite evaluator computes for a closed program it accepts. -/
def computedTable {grade : Grade} (program : Code [] grade ty)
    (computed : (Finite.table? program () : Option _).isSome = true) :
    Finite.Table (ty.denote Finite.base) :=
  (Finite.table? program () : Option _).get computed

theorem computedTable_out {grade : Grade} (program : Code [] grade ty)
    (computed : (Finite.table? program () : Option _).isSome = true) :
    Finite.Out program () (computedTable program computed) :=
  Option.eq_some_of_isSome computed

variable {α : Type} {source : Space α}

/-- A closed finite program's density against the counting measure on a set of
values that holds its support is its mass, as Church code. The table is the
program's measure by `Finite.sound`, and regrouped at the set's values it is
the counting measure weighted by the mass. -/
@[macro_inline] def finiteMassDensity [Literal ty] {grade : Grade} {program : Code [] grade ty}
    {environment : FirstOrderContext []} {result : FirstOrder ty}
    {encoding : Encoding source environment}
    (table : Finite.Table (ty.denote Finite.base)) (out : Finite.Out program () table)
    (points : FiniteSet (ty.denote Finite.base))
    (cover : ∀ row ∈ table.weights, row.1 ∈ points.elements)
    (quoted : quotes (massRows table points) = true)
    (interpreted : Nonempty (Interpretation environment result program)) :
    Encoded.ChurchDensityAnswer source environment result grade program
      (countingReference source result points) encoding where
  exhibit := ⟨massLookup (massRows table points),
    ⟨massLookup_pure _, massLookup_measurable result _⟩⟩
  ledger := .nil
  holds := by
    obtain ⟨interpretation⟩ := interpreted
    let rows := massRows table points
    refine law_holds_of interpretation
      ⟨fun parameter point => ENNReal.finite
        ((massLookup rows).eval base (massLookup_pure rows) (point, encoding.encode parameter)),
        ⟨?_, fun parameter => ?_⟩, fun _ _ => rfl⟩
    · exact ennreal_of_nnreal_measurable (MeasurableMap.comp (massLookup_measurable result rows)
        (stepInput_measurable result encoding.encode encoding.measurable))
    · rw [Kernel.precomp_apply]
      have kernel : ⟦interpretation⟧ (encoding.encode parameter) = Finite.embedTable result table :=
        Finite.sound interpretation out
      rw [kernel]
      exact embedTable_counting result table points cover quoted

/-! ### The model against the proposal -/

/-- The model charges no value its proposal misses, read at each value either
table lists: the model's mass there is decided zero, or the proposal's is
decided positive. The kernel decides it on concrete tables. -/
def Covered [Literal ty] (model proposal : Finite.Table (ty.denote Finite.base))
    (points : FiniteSet (ty.denote Finite.base)) : Bool :=
  points.elements.all fun point =>
    (model.weightWhere fun value => decide (value = point)).positive? == some false ||
      (proposal.weightWhere fun value => decide (value = point)).positive? == some true

/-- The checks `finiteRatio` asks of two computed tables: coverage, and a
quotation for every mass it delivers. -/
def ratioChecked [Literal ty] (model proposal : Finite.Table (ty.denote Finite.base)) : Bool :=
  let points := jointPoints model proposal
  Covered model proposal points && quotes (massRows model points) &&
    quotes (massRows proposal points)

private theorem eq_zero_of_not_positive {value : Finite.NNTerm}
    (decided : value.positive? = some false) : value.denote = NNReal.zero :=
  Classical.byContradiction fun nonzero =>
    Bool.false_ne_true ((Finite.NNTerm.positive?_sound decided).mpr
      ((NNReal.zero_lt_iff_ne_zero _).mpr nonzero))

/-- A closed finite model that charges no value its proposal misses is
absolutely continuous with respect to it. -/
@[trust_claim] theorem finite_absolutelyContinuous [Literal ty] {grade : Grade} {model : Code [] grade ty}
    {proposal : [] ⊢ Prob ty} {environment : FirstOrderContext []} {result : FirstOrder ty}
    {modelTable proposalTable : Finite.Table (ty.denote Finite.base)}
    (modelOut : Finite.Out model () modelTable)
    (proposalOut : Finite.Out proposal () proposalTable)
    {points : FiniteSet (ty.denote Finite.base)}
    (modelCover : ∀ row ∈ modelTable.weights, row.1 ∈ points.elements)
    (proposalCover : ∀ row ∈ proposalTable.weights, row.1 ∈ points.elements)
    (covered : Covered modelTable proposalTable points = true)
    (modelInterpretation : Interpretation environment result model)
    (proposalInterpretation : Interpretation environment result proposal) :
    Measure.AbsolutelyContinuous (⟦modelInterpretation⟧ ()) (⟦proposalInterpretation⟧ ()) := by
  classical
  rw [show ⟦modelInterpretation⟧ () = Finite.embedTable result modelTable from
      Finite.sound modelInterpretation modelOut,
    show ⟦proposalInterpretation⟧ () = Finite.embedTable result proposalTable from
      Finite.sound proposalInterpretation proposalOut]
  intro set measurable null
  let holds : ty.denote Finite.base → Bool := fun value => decide (set (Finite.embed result value))
  have agree : ∀ value, set (Finite.embed result value) ↔ holds value = true :=
    fun _ => decide_eq_true_iff.symm
  rw [Finite.embedTable, Finite.Table.toMeasure_map_weightWhere _ _ _ measurable holds
      fun row _ => agree row.1,
    ← Finite.Table.weightWhere_regroup _ points.nodup proposalCover holds] at null
  rw [Finite.embedTable, Finite.Table.toMeasure_map_weightWhere _ _ _ measurable holds
      fun row _ => agree row.1,
    ← Finite.Table.weightWhere_regroup _ points.nodup modelCover holds]
  have vanishing := (Finite.Table.weightWhere_eq_zero _ holds).mp (ENNReal.finite_injective null)
  refine congrArg ENNReal.finite ((Finite.Table.weightWhere_eq_zero _ holds).mpr ?_)
  intro row listed inside
  obtain ⟨point, member, same⟩ := List.mem_map.mp listed
  subst same
  have decided := List.all_eq_true.mp covered point member
  simp only [Bool.or_eq_true, beq_iff_eq] at decided
  rcases decided with zero | positive
  · exact eq_zero_of_not_positive zero
  · have proposalZero := vanishing _ (List.mem_map_of_mem member) inside
    have less : NNReal.lt NNReal.zero
        (proposalTable.weightWhere fun value => decide (value = point)).denote :=
      (Finite.NNTerm.positive?_sound positive).mp rfl
    rw [proposalZero] at less
    exact absurd less (NNReal.lt_irrefl _)

/-- `finiteRatio`: a closed finite model's density against a closed finite
proposal's law. The exhibit reads the model's and the proposal's masses at the
draw and divides, through `ratioDensity` against the counting measure on the
values either table lists. The obligations are propositions the kernel decides:
the term evaluator computes both tables, the model charges no value the
proposal misses, and every mass has a quotation. The goal determines every
parameter, so `@[template]` registers it. -/
@[template Rank.exactComputed, macro_inline, trust_claim] def finiteRatio [Literal ty] {grade : Grade} {model : Code [] grade ty}
    {proposal : [] ⊢ Prob ty} {environment : FirstOrderContext []} {result : FirstOrder ty}
    {encoding : Encoding source environment}
    (proposalInterpretation : Nonempty (Interpretation environment result proposal))
    (modelInterpretation : Nonempty (Interpretation environment result model))
    (modelComputed : (Finite.table? model () : Option _).isSome = true := by decide +kernel)
    (proposalComputed : (Finite.table? proposal () : Option _).isSome = true := by
      decide +kernel)
    (checked : ratioChecked (computedTable model modelComputed)
      (computedTable proposal proposalComputed) = true := by decide +kernel) :
    Encoded.ChurchDensityCodeAnswer source environment result grade model
      (⟦chosen proposalInterpretation⟧.precomp encoding.encode encoding.measurable) encoding :=
  let modelTable := computedTable model modelComputed
  let proposalTable := computedTable proposal proposalComputed
  let points := jointPoints modelTable proposalTable
  have parts : (Covered modelTable proposalTable points = true ∧
      quotes (massRows modelTable points) = true) ∧
        quotes (massRows proposalTable points) = true := by
    simpa only [ratioChecked, Bool.and_eq_true] using checked
  have modelCover : ∀ row ∈ modelTable.weights, row.1 ∈ points.elements :=
    fun row listed => (FiniteSet.mem_ofList (value := row.1)).2
      (List.mem_append_left _ (List.mem_map_of_mem listed))
  have proposalCover : ∀ row ∈ proposalTable.weights, row.1 ∈ points.elements :=
    fun row listed => (FiniteSet.mem_ofList (value := row.1)).2
      (List.mem_append_right _ (List.mem_map_of_mem listed))
  ratioDensity proposalInterpretation
    (densityCodeOfValue (finiteMassDensity modelTable (computedTable_out model modelComputed)
      points modelCover parts.1.2 modelInterpretation))
    (densityCodeOfValue (finiteMassDensity proposalTable
      (computedTable_out proposal proposalComputed) points proposalCover parts.2
      proposalInterpretation))
    (fun parameter => by
      obtain ⟨modelMeaning⟩ := modelInterpretation
      obtain ⟨proposalMeaning⟩ := proposalInterpretation
      rw [law_target_apply _ modelMeaning, law_target_apply _ proposalMeaning]
      exact finite_absolutelyContinuous (computedTable_out model modelComputed)
        (computedTable_out proposal proposalComputed) modelCover proposalCover parts.1.1
        modelMeaning proposalMeaning)

end RePPL.Ag.Templates
