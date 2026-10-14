import RePPL.Ag.Finite.Rows.Table

/-! The structural row rules and their laws.

Each rule builds a table from its children's tables and proves `RowsFor` from
theirs. A return is one row of weight one, and a score is the unit row weighted
by the score. A bind reads every continuation row at every first row's outcome
and multiplies the two weights, so its row count is the product of its
children's. A Boolean branch keeps both arms' rows and masks each arm's weights
to zero where the condition selects the other arm. -/

set_option autoImplicit false

namespace RePPL.Ag.Rows

open RePPL.Ch RePPL.Ch.Semantics Problib.Measure Problib.Real

variable {context : Ctx} {ty : Ty}

/-! ### Rows -/

namespace Row

/-- The row a return contributes: its value at weight one. -/
def ret (value : context ⊢ ty) (pure : Pure value) : Row context ty :=
  ⟨value, .nnrat 1, pure, rfl⟩

/-- A row beneath one binder, read at a pure value of that binder. -/
def instantiate {first : Ty} (value : context ⊢ first) (pure : Pure value)
    (row : Row (first :: context) ty) : Row context ty where
  outcome := row.outcome.subst (Substitution.single value)
  weight := row.weight.subst (Substitution.single value)
  outcomePure := Phrase.admitted_subst _ (Substitution.Admits.single fun _ => pure) row.outcomePure
  weightPure := Phrase.admitted_subst _ (Substitution.Admits.single fun _ => pure) row.weightPure

/-- A row with its weight multiplied by a pure factor. -/
def scale (factor : context ⊢ ℝ≥0) (pure : Pure factor) (row : Row context ty) :
    Row context ty where
  outcome := row.outcome
  weight := .nnrealMul factor row.weight
  outcomePure := row.outcomePure
  weightPure := Bool.and_eq_true_iff.mpr ⟨pure, row.weightPure⟩

/-- A continuation row after a first row: the continuation read at the first
outcome, weighted by both. -/
def bind {first : Ty} (head : Row context first) (next : Row (first :: context) ty) :
    Row context ty :=
  (next.instantiate head.outcome head.outcomePure).scale head.weight head.weightPure

/-- A row kept where a pure condition is `selected` and weighted zero
elsewhere. -/
def mask (condition : context ⊢ 𝔹) (pure : Pure condition) (selected : Bool)
    (row : Row context ty) : Row context ty where
  outcome := row.outcome
  weight := if selected then .ite condition row.weight (.nnrat 0)
    else .ite condition (.nnrat 0) row.weight
  outcomePure := row.outcomePure
  weightPure := by
    cases selected
    · exact Bool.and_eq_true_iff.mpr ⟨pure, Bool.and_eq_true_iff.mpr ⟨rfl, row.weightPure⟩⟩
    · exact Bool.and_eq_true_iff.mpr ⟨pure, Bool.and_eq_true_iff.mpr ⟨row.weightPure, rfl⟩⟩

end Row

/-! ### Tables -/

namespace Table

/-- The one-row table of a return. -/
def ret (value : context ⊢ ty) (pure : Pure value) : Table context ty :=
  ⟨[Row.ret value pure], List.cons_ne_nil _ _⟩

/-- The one-row table of a score: the unit at the score's weight. -/
def score (weight : context ⊢ ℝ≥0) (pure : Pure weight) : Table context .unit :=
  ⟨[⟨.unit, weight, rfl, pure⟩], List.cons_ne_nil _ _⟩

/-- Every continuation row after every first row. -/
def bind {first : Ty} (source : Table context first) (next : Table (first :: context) ty) :
    Table context ty where
  rows := source.rows.flatMap fun head => next.rows.map (Row.bind head)
  nonempty := by
    obtain ⟨head, rest, sourceEq⟩ := List.exists_cons_of_ne_nil source.nonempty
    obtain ⟨nextHead, nextRest, nextEq⟩ := List.exists_cons_of_ne_nil next.nonempty
    rw [sourceEq, nextEq]
    simp

/-- Both arms of a Boolean branch, each read at the unit payload and masked to
the condition that selects it. -/
def branch (condition : context ⊢ 𝔹) (pure : Pure condition)
    (onTrue onFalse : Table (.unit :: context) ty) : Table context ty where
  rows := onTrue.rows.map (fun row => (row.instantiate .unit rfl).mask condition pure true) ++
    onFalse.rows.map (fun row => (row.instantiate .unit rfl).mask condition pure false)
  nonempty := by
    obtain ⟨head, rest, trueEq⟩ := List.exists_cons_of_ne_nil onTrue.nonempty
    rw [trueEq]
    simp

end Table

/-! ### Evaluation -/

private theorem literal_one : ENNReal.finite (base.nnrealLiteral 1) = ENNReal.one :=
  congrArg ENNReal.finite Problib.Real.NNReal.ofRat_one

private theorem literal_zero : ENNReal.finite (base.nnrealLiteral 0) = ENNReal.zero :=
  congrArg ENNReal.finite Problib.Real.NNReal.ofRat_zero

/-- A single value substitution evaluates at the extended environment. -/
private theorem single_agrees {first : Ty} (value : context ⊢ first) (pure : Pure value)
    (input : Env base context) :
    Substitution.Agrees base (Substitution.single value) (value.eval base pure input, input)
      input := by
  intro _ boundVar _
  cases boundVar <;> rfl

@[trust_claim] theorem Row.instantiate_measure {first : Ty} (result : FirstOrder ty)
    (value : context ⊢ first) (pure : Pure value) (row : Row (first :: context) ty)
    (input : Env base context) :
    (row.instantiate value pure).measure result input =
      row.measure result (value.eval base pure input, input) := by
  have outcome := Phrase.eval_subst base row.outcome (Substitution.single value)
    (value.eval base pure input, input) input (single_agrees value pure input)
    row.outcomePure (row.instantiate value pure).outcomePure
  have weight := Phrase.eval_subst base row.weight (Substitution.single value)
    (value.eval base pure input, input) input (single_agrees value pure input)
    row.weightPure (row.instantiate value pure).weightPure
  unfold Row.measure
  change Measure.smul (ENNReal.finite ((row.weight.subst (Substitution.single value)).eval base
      (row.instantiate value pure).weightPure input))
    (Measure.dirac result.space ((row.outcome.subst (Substitution.single value)).eval base
      (row.instantiate value pure).outcomePure input)) = _
  rw [show (row.weight.subst (Substitution.single value)).eval base
      (row.instantiate value pure).weightPure input = _ from weight,
    show (row.outcome.subst (Substitution.single value)).eval base
      (row.instantiate value pure).outcomePure input = _ from outcome]

@[trust_claim] theorem Row.scale_measure (result : FirstOrder ty) (factor : context ⊢ ℝ≥0)
    (pure : Pure factor) (row : Row context ty) (input : Env base context) :
    (row.scale factor pure).measure result input =
      Measure.smul (ENNReal.finite (factor.eval base pure input)) (row.measure result input) := by
  unfold Row.measure
  rw [Measure.smul_smul, ENNReal.finite_mul_finite]
  rfl

@[trust_claim] theorem Row.bind_measure {first : Ty} (result : FirstOrder ty)
    (head : Row context first) (next : Row (first :: context) ty) (input : Env base context) :
    (head.bind next).measure result input =
      Measure.smul (ENNReal.finite (head.weight.eval base head.weightPure input))
        (next.measure result (head.outcome.eval base head.outcomePure input, input)) := by
  unfold Row.bind
  rw [Row.scale_measure, Row.instantiate_measure]

/-- A conditional value evaluates its selected arm. -/
private theorem eval_ite {ty : Ty} (condition : context ⊢ 𝔹) (left right : context ⊢ ty)
    (pure : Pure (Val.ite condition left right)) (input : Env base context) :
    (Val.ite condition left right).eval base pure input =
      cond (condition.eval base (Pure.left pure) input)
        (left.eval base (Pure.left (Pure.right pure)) input)
        (right.eval base (Pure.right (Pure.right pure)) input) := by
  simp only [Phrase.eval]
  cases condition.eval base (Pure.left pure) input <;> rfl

/-- A masked row is the row where its arm is selected. -/
@[trust_claim] theorem Row.mask_kept (result : FirstOrder ty) (condition : context ⊢ 𝔹)
    (pure : Pure condition) (selected : Bool) (row : Row context ty) (input : Env base context)
    (selects : condition.eval base pure input = selected) :
    (row.mask condition pure selected).measure result input = row.measure result input := by
  unfold Row.measure
  cases selected
  · change Measure.smul (ENNReal.finite ((Val.ite condition (.nnrat 0) row.weight).eval base
        (Bool.and_eq_true_iff.mpr ⟨pure, Bool.and_eq_true_iff.mpr ⟨rfl, row.weightPure⟩⟩)
        input)) _ = _
    rw [eval_ite]
    change Measure.smul (ENNReal.finite (cond (condition.eval base pure input) _ _)) _ = _
    rw [selects]
    rfl
  · change Measure.smul (ENNReal.finite ((Val.ite condition row.weight (.nnrat 0)).eval base
        (Bool.and_eq_true_iff.mpr ⟨pure, Bool.and_eq_true_iff.mpr ⟨row.weightPure, rfl⟩⟩)
        input)) _ = _
    rw [eval_ite]
    change Measure.smul (ENNReal.finite (cond (condition.eval base pure input) _ _)) _ = _
    rw [selects]
    rfl

/-- A masked row is zero where the other arm is selected. -/
@[trust_claim] theorem Row.mask_dropped (result : FirstOrder ty) (condition : context ⊢ 𝔹)
    (pure : Pure condition) (selected : Bool) (row : Row context ty) (input : Env base context)
    (differs : condition.eval base pure input = !selected) :
    (row.mask condition pure selected).measure result input = Measure.zero result.space := by
  unfold Row.measure
  cases selected
  · change Measure.smul (ENNReal.finite ((Val.ite condition (.nnrat 0) row.weight).eval base
        (Bool.and_eq_true_iff.mpr ⟨pure, Bool.and_eq_true_iff.mpr ⟨rfl, row.weightPure⟩⟩)
        input)) _ = _
    rw [eval_ite]
    change Measure.smul (ENNReal.finite (cond (condition.eval base pure input) _ _)) _ = _
    rw [differs]
    change Measure.smul (ENNReal.finite (base.nnrealLiteral 0)) _ = _
    rw [literal_zero, Measure.zero_smul]
  · change Measure.smul (ENNReal.finite ((Val.ite condition row.weight (.nnrat 0)).eval base
        (Bool.and_eq_true_iff.mpr ⟨pure, Bool.and_eq_true_iff.mpr ⟨row.weightPure, rfl⟩⟩)
        input)) _ = _
    rw [eval_ite]
    change Measure.smul (ENNReal.finite (cond (condition.eval base pure input) _ _)) _ = _
    rw [differs]
    change Measure.smul (ENNReal.finite (base.nnrealLiteral 0)) _ = _
    rw [literal_zero, Measure.zero_smul]

/-! ### Laws -/

variable {environment : FirstOrderContext context}

/-- A return is its one row. -/
@[trust_claim] theorem ret_rows (result : FirstOrder ty) (value : context ⊢ ty) (pure : Pure value) :
    RowsFor environment result (.ret value) (Table.ret value pure) := by
  intro meaning derivation input
  obtain ⟨_, _, equal⟩ := derivation
  rw [equal]
  change Measure.dirac result.space _ = Measure.add (Measure.smul
    (ENNReal.finite (base.nnrealLiteral 1)) (Measure.dirac result.space _)) (Measure.zero _)
  rw [Measure.add_zero, literal_one, Measure.one_smul]
  rfl

/-- A score is the unit at its weight. -/
@[trust_claim] theorem score_rows (weight : context ⊢ ℝ≥0) (pure : Pure weight) :
    RowsFor environment .unit (.score weight) (Table.score weight pure) := by
  intro meaning derivation input
  obtain ⟨_, measurable, equal⟩ := derivation
  rw [equal, Meaning.score_apply]
  change _ = Measure.add (Measure.smul _ (Measure.dirac (FirstOrder.space .unit) ())) (Measure.zero _)
  rw [Measure.add_zero]

/-- Inclusion into the measure grade keeps the rows. -/
@[trust_claim] theorem lift_rows (result : FirstOrder ty) {source : context ⊢ Prob ty}
    {table : Table context ty} (rows : RowsFor environment result source table) :
    RowsFor environment result (.lift source) table := by
  intro meaning derivation input
  obtain ⟨sourceMeaning, sourceDerivation, equal⟩ := derivation
  rw [equal]
  exact rows sourceMeaning sourceDerivation input

/-- A bind reads the continuation's rows at each first row. -/
@[trust_claim] theorem bind_rows {first : Ty} {left right : Grade} (result : FirstOrder ty)
    {source : Code context left first} {continuation : Code (first :: context) right ty}
    {sourceTable : Table context first} {nextTable : Table (first :: context) ty}
    (sourceRows : ∀ firstType : FirstOrder first, RowsFor environment firstType source sourceTable)
    (nextRows : ∀ firstType : FirstOrder first,
      RowsFor (FirstOrderContext.cons firstType environment) result continuation nextTable) :
    RowsFor environment result (.bind source continuation) (sourceTable.bind nextTable) := by
  intro meaning derivation input
  obtain ⟨firstType, sourceMeaning, continuationMeaning, sourceDerivation, continuationDerivation,
    equal⟩ := derivation
  rw [equal, Meaning.bind_apply, sourceRows firstType sourceMeaning sourceDerivation input]
  unfold Table.measure Table.bind
  rw [listSum_bind, List.map_flatMap, listSum_flatMap, List.map_map]
  congr 1
  apply List.map_congr_left
  intro head _
  change (Measure.smul _ (Measure.dirac firstType.space _)).bind _ = _
  rw [Measure.smul_bind, Measure.dirac_bind, Kernel.precomp_apply,
    nextRows firstType continuationMeaning continuationDerivation, Table.measure,
    smul_listSum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro next _
  exact (Row.bind_measure result head next input).symm

/-- A Boolean branch keeps both arms, each masked to its condition. -/
@[trust_claim] theorem branch_rows {grade : Grade} (result : FirstOrder ty)
    (condition : context ⊢ 𝔹) (pure : Pure condition)
    {onTrue onFalse : Code (.unit :: context) grade ty}
    {trueTable falseTable : Table (.unit :: context) ty}
    (trueRows : ∀ unitType : FirstOrder .unit,
      RowsFor (FirstOrderContext.cons unitType environment) result onTrue trueTable)
    (falseRows : ∀ unitType : FirstOrder .unit,
      RowsFor (FirstOrderContext.cons unitType environment) result onFalse falseTable) :
    RowsFor environment result
      (.sumCases (Val.ite condition (Val.inl Val.unit) (Val.inr Val.unit)) onTrue onFalse)
      (Table.branch condition pure trueTable falseTable) := by
  intro meaning derivation input
  obtain ⟨leftType, rightType, scrutineePure, measurable, firstMeaning, secondMeaning,
    firstDerivation, secondDerivation, equal⟩ := derivation
  rw [equal, Meaning.sumCases_apply]
  unfold Table.measure Table.branch
  rw [List.map_append, listSum_append, List.map_map, List.map_map]
  have scrutinee : (Val.ite condition (Val.inl Val.unit) (Val.inr Val.unit)).eval base
      scrutineePure input =
        cond (condition.eval base pure input) (Sum.inl ()) (Sum.inr ()) :=
    eval_ite _ _ _ scrutineePure input
  rw [scrutinee]
  have kept : ∀ (selected : Bool) (table : Table (.unit :: context) ty),
      condition.eval base pure input = selected →
        Measure.listSum (table.rows.map ((fun row => row.measure result input) ∘
          fun row => (row.instantiate .unit rfl).mask condition pure selected)) =
          table.measure result ((), input) := by
    intro selected table selects
    unfold Table.measure
    congr 1
    apply List.map_congr_left
    intro row _
    change ((row.instantiate .unit rfl).mask condition pure selected).measure result input = _
    rw [Row.mask_kept result condition pure selected _ input selects, Row.instantiate_measure]
    rfl
  have dropped : ∀ (selected : Bool) (table : Table (.unit :: context) ty),
      condition.eval base pure input = !selected →
        Measure.listSum (table.rows.map ((fun row => row.measure result input) ∘
          fun row => (row.instantiate .unit rfl).mask condition pure selected)) =
          Measure.zero result.space := by
    intro selected table differs
    apply listSum_zero
    intro measure member
    obtain ⟨row, _, rowEq⟩ := List.mem_map.mp member
    rw [← rowEq]
    change ((row.instantiate .unit rfl).mask condition pure selected).measure result input = _
    exact Row.mask_dropped result condition pure selected _ input differs
  cases selects : condition.eval base pure input
  · rw [kept false falseTable selects, dropped true trueTable selects, Measure.zero_add]
    exact falseRows rightType secondMeaning secondDerivation ((), input)
  · rw [kept true trueTable selects, dropped false falseTable selects, Measure.add_zero]
    exact trueRows leftType firstMeaning firstDerivation ((), input)

end RePPL.Ag.Rows
