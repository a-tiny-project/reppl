module
meta import Trust.Claim

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Inference.Exact.Rows.Table
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Meaning.Safe.Images
import Probability.Measure.Kernel.Composition.Bind.ListSum
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! The structural row rules and their laws.

Each rule builds a table from its children's tables and proves `LawRows` from
theirs, at every quasi-Borel environment. A return is one row of weight one, and a score is the unit row weighted
by the score. A bind reads every continuation row at every first row's outcome
and multiplies the two weights, so its row count is the product of its
children's. A Boolean branch keeps both arms' rows and masks each arm's weights
to zero where the condition selects the other arm. -/

set_option autoImplicit false

namespace RePPL.Inference.Exact.Rows.Law

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Kernel RePPL.Ch.Carrier.Lanes RePPL.Ch.Carrier.Law.Function RePPL.Ch.Carrier.Law.Giry RePPL.Ch.Carrier.Presentation RePPL.Ch.Carrier.Scalar RePPL.Ch.Carrier.Space RePPL.Ch.Carrier.Uniform RePPL.Ch.Meaning.FirstOrder.Buildable RePPL.Ch.Meaning.Space.Keys RePPL.Ch.Meaning.Space.ValueMeasurable RePPL.Ch.Meaning.Space RePPL.Ch.Syntax RePPL.Ch.Syntax.FirstOrder RePPL.Ch.Syntax.FirstOrderDecision Probability.Measure Probability.Real
open RePPL.Ch.Meaning (Safe)
open RePPL.Ch.Meaning.Safe (safe_restrict)
open Meaning.Safe.Meaning (meaning)

variable {context : Ctx} {ty : Ty}

theorem unit_safe : Safe (Val.unit : Val context .unit) Set.univ := Safe.unit

/-! ### Rows -/

namespace Row

/-- The row a return contributes: its value at weight one. -/
def _root_.RePPL.Inference.Exact.Rows.Table.Row.ret (value : context ⊢ ty) (pure : Pure value)
    (safe : Safe value Set.univ) : Table.Row context ty :=
  ⟨value, ch% 1, pure, rfl, safe, (Safe.literal (.real .nonneg) ⟨1, rfl⟩)⟩

/-- A row beneath one binder, read at a pure value of that binder. -/
def _root_.RePPL.Inference.Exact.Rows.Table.Row.instantiate {first : Ty} (value : context ⊢ first)
    (pure : Pure value) (safe : Safe value Set.univ) (row : Table.Row (first :: context) ty) :
    Table.Row context ty where
  outcome := row.outcome.subst (Substitution.single value)
  weight := row.weight.subst (Substitution.single value)
  outcomePure := Phrase.admitted_subst _ (Substitution.Admits.single fun _ => pure) row.outcomePure
  weightPure := Phrase.admitted_subst _ (Substitution.Admits.single fun _ => pure) row.weightPure
  outcomeSafe := Safe.subst row.outcome _ (Meaning.Safe.Images.single safe) row.outcomeSafe
  weightSafe := Safe.subst row.weight _ (Meaning.Safe.Images.single safe) row.weightSafe

/-- A row with its weight multiplied by a pure factor. -/
def _root_.RePPL.Inference.Exact.Rows.Table.Row.scale (factor : context ⊢ ℝ≥0) (pure : Pure factor)
    (safe : Safe factor Set.univ) (row : Table.Row context ty) : Table.Row context ty where
  outcome := row.outcome
  weight := ch% factor * row.weight
  outcomePure := row.outcomePure
  weightPure := Bool.and_eq_true_iff.mpr ⟨pure, row.weightPure⟩
  outcomeSafe := row.outcomeSafe
  weightSafe := Safe.binary (.mul (d := .nonneg) (e := .nonneg) rfl) safe row.weightSafe

/-- A continuation row after a first row: the continuation read at the first
outcome, weighted by both. -/
def _root_.RePPL.Inference.Exact.Rows.Table.Row.bind {first : Ty} (head : Table.Row context first)
    (next : Table.Row (first :: context) ty) : Table.Row context ty :=
  (next.instantiate head.outcome head.outcomePure head.outcomeSafe).scale head.weight
    head.weightPure head.weightSafe

/-- A row kept where a pure condition is `selected` and weighted zero
elsewhere. -/
def _root_.RePPL.Inference.Exact.Rows.Table.Row.mask (condition : context ⊢ 𝔹) (pure : Pure condition)
    (safe : Safe condition Set.univ) (selected : Bool) (row : Table.Row context ty) :
    Table.Row context ty where
  outcome := row.outcome
  weight :=
    if selected then (ch% if condition then row.weight else 0)
    else (ch% if condition then 0 else row.weight)
  outcomePure := row.outcomePure
  weightPure := by
    cases selected
    · exact Bool.and_eq_true_iff.mpr ⟨pure, Bool.and_eq_true_iff.mpr ⟨rfl, row.weightPure⟩⟩
    · exact Bool.and_eq_true_iff.mpr ⟨pure, Bool.and_eq_true_iff.mpr ⟨row.weightPure, rfl⟩⟩
  outcomeSafe := row.outcomeSafe
  weightSafe := by
    cases selected
    · exact Safe.ite safe ((Safe.literal (.real .nonneg) ⟨0, rfl⟩)) row.weightSafe
    · exact Safe.ite safe row.weightSafe ((Safe.literal (.real .nonneg) ⟨0, rfl⟩))

end Row

/-! ### Tables -/

namespace Table

/-- The one-row table of a return. -/
def _root_.RePPL.Inference.Exact.Rows.Table.ret (value : context ⊢ ty) (pure : Pure value)
    (safe : Safe value Set.univ) : Table context ty :=
  ⟨[Table.Row.ret value pure safe], List.cons_ne_nil _ _⟩

/-- The one-row table of a score: the unit at the score's weight. -/
def _root_.RePPL.Inference.Exact.Rows.Table.score (weight : context ⊢ ℝ≥0) (pure : Pure weight)
    (safe : Safe weight Set.univ) : Table context .unit :=
  ⟨[⟨ch% (), weight, rfl, pure, unit_safe, safe⟩], List.cons_ne_nil _ _⟩

/-- Every continuation row after every first row. -/
def _root_.RePPL.Inference.Exact.Rows.Table.bind {first : Ty} (source : Table context first)
    (next : Table (first :: context) ty) : Table context ty where
  rows := source.rows.flatMap fun head => next.rows.map (Table.Row.bind head)
  nonempty := by
    obtain ⟨head, rest, sourceEq⟩ := List.exists_cons_of_ne_nil source.nonempty
    obtain ⟨nextHead, nextRest, nextEq⟩ := List.exists_cons_of_ne_nil next.nonempty
    rw [sourceEq, nextEq]
    simp

/-- Both arms of a Boolean branch, each read at the unit payload and masked to
the condition that selects it. -/
def _root_.RePPL.Inference.Exact.Rows.Table.branch (condition : context ⊢ 𝔹) (pure : Pure condition)
    (safe : Safe condition Set.univ) (onTrue onFalse : Table (.unit :: context) ty) :
    Table context ty where
  rows := onTrue.rows.map
      (fun row => (row.instantiate (ch% ()) rfl unit_safe).mask condition pure safe true) ++
    onFalse.rows.map
      (fun row => (row.instantiate (ch% ()) rfl unit_safe).mask condition pure safe false)
  nonempty := by
    obtain ⟨head, rest, trueEq⟩ := List.exists_cons_of_ne_nil onTrue.nonempty
    rw [trueEq]
    simp

end Table

/-! ### Meaning -/

private theorem literal_one :
    ENNReal.finite ((Values.literalPoint (place := .top) (.real .nonneg) ⟨1, rfl⟩)) = ENNReal.one :=
  congrArg ENNReal.finite Probability.Real.NNReal.ofRat_one

private theorem literal_zero :
    ENNReal.finite ((Values.literalPoint (place := .top) (.real .nonneg) ⟨0, rfl⟩)) =
      ENNReal.zero :=
  congrArg ENNReal.finite Probability.Real.NNReal.ofRat_zero

/-- A row read at a value is the row at the environment that value extends. -/
@[trust_claim] theorem _root_.RePPL.Inference.Exact.Rows.Table.Row.instantiate_law {first : Ty}
    (value : context ⊢ first) (pure : Pure value) (safe : Safe value Set.univ)
    (row : Table.Row (first :: context) ty) (semantic : (Types.environment context).Carrier) :
    (row.instantiate value pure safe).law semantic =
      row.law (meaning value safe semantic, semantic) := by
  have reads : ∀ {τ : Ty} (phrase : Phrase (first :: context) (.val τ))
      (phraseSafe : Safe phrase Set.univ)
      (substituted : Safe (phrase.subst (Substitution.single value)) Set.univ),
      meaning (phrase.subst (Substitution.single value)) substituted semantic =
        meaning phrase phraseSafe
          (meaning value safe semantic, semantic) := fun phrase phraseSafe substituted =>
            Safe.Meaning.subst_at phrase phraseSafe (Substitution.single value) (Meaning.Safe.Images.single safe)
              substituted _ _ fun boundVar => by
                cases boundVar with
                | head => rfl
                | tail => exact Safe.Values.var_apply _ _ _
  exact congr
    (congrArg
      (fun weight outcome =>
        Measure.smul (ENNReal.finite weight) (Measure.dirac (Types.space ty).toMeasurable outcome))
      (reads row.weight row.weightSafe _))
    (reads row.outcome row.outcomeSafe _)

/-- A scaled row is the row weighted by its factor's meaning. -/
@[trust_claim] theorem _root_.RePPL.Inference.Exact.Rows.Table.Row.scale_law (factor : context ⊢ ℝ≥0)
    (pure : Pure factor) (safe : Safe factor Set.univ) (row : Table.Row context ty)
    (semantic : (Types.environment context).Carrier) :
    (row.scale factor pure safe).law semantic =
      Measure.smul (ENNReal.finite (meaning factor safe semantic)) (row.law semantic) := by
  have weight : meaning (row.scale factor pure safe).weight (row.scale factor pure safe).weightSafe
        semantic =
      Operations.binaryValue (.mul (d := .nonneg) (e := .nonneg) rfl)
        (meaning factor safe semantic, meaning row.weight row.weightSafe semantic) :=
    Safe.Values.binary_apply (.mul (d := .nonneg) (e := .nonneg) rfl) factor row.weight _ safe
      row.weightSafe semantic
  unfold Table.Row.law
  rw [weight, Measure.smul_smul]
  exact congrArg (fun scale => Measure.smul scale _) (ENNReal.finite_mul_finite _ _).symm

/-- A continuation row after a first row is the continuation at the first
outcome, weighted by the first weight. -/
@[trust_claim] theorem _root_.RePPL.Inference.Exact.Rows.Table.Row.bind_law {first : Ty}
    (head : Table.Row context first) (next : Table.Row (first :: context) ty)
    (semantic : (Types.environment context).Carrier) :
    (head.bind next).law semantic =
      Measure.smul (ENNReal.finite (meaning head.weight head.weightSafe semantic))
        (next.law (meaning head.outcome head.outcomeSafe semantic, semantic)) := by
  unfold Table.Row.bind
  rw [Table.Row.scale_law, Table.Row.instantiate_law]

/-- A masked row's weight is its row's where the condition is `selected`, and
zero elsewhere. -/
private theorem _root_.RePPL.Inference.Exact.Rows.Table.Row.mask_weight (condition : context ⊢ 𝔹)
    (pure : Pure condition) (safe : Safe condition Set.univ) (selected : Bool)
    (row : Table.Row context ty) (semantic : (Types.environment context).Carrier) :
    meaning (row.mask condition pure safe selected).weight
        (row.mask condition pure safe selected).weightSafe semantic =
      cond selected
        (cond (meaning condition safe semantic) (meaning row.weight row.weightSafe semantic)
          ((Values.literalPoint (place := .top) (.real .nonneg) ⟨0, rfl⟩)))
        (cond (meaning condition safe semantic)
          ((Values.literalPoint (place := .top) (.real .nonneg) ⟨0, rfl⟩))
          (meaning row.weight row.weightSafe semantic)) := by
  cases selected
  · refine (Safe.Values.ite_apply condition ((.rat .nonneg ⟨0, rfl⟩)) row.weight _ safe
        ((Safe.literal (.real .nonneg) ⟨0, rfl⟩)) row.weightSafe semantic).trans
      ?_
    rw [Safe.Rules.literal_apply]
    rfl
  · refine (Safe.Values.ite_apply condition row.weight ((.rat .nonneg ⟨0, rfl⟩)) _ safe
        row.weightSafe ((Safe.literal (.real .nonneg) ⟨0, rfl⟩)) semantic).trans
      ?_
    rw [Safe.Rules.literal_apply]
    rfl

/-- A masked row is the row where its arm is selected. -/
@[trust_claim] theorem _root_.RePPL.Inference.Exact.Rows.Table.Row.mask_kept_law (condition : context ⊢ 𝔹)
    (pure : Pure condition) (safe : Safe condition Set.univ) (selected : Bool)
    (row : Table.Row context ty) (semantic : (Types.environment context).Carrier)
    (selects : meaning condition safe semantic = selected) :
    (row.mask condition pure safe selected).law semantic = row.law semantic := by
  unfold Table.Row.law
  rw [Table.Row.mask_weight, selects]
  cases selected <;> rfl

/-- A masked row is zero where the other arm is selected. -/
@[trust_claim] theorem _root_.RePPL.Inference.Exact.Rows.Table.Row.mask_dropped_law
    (condition : context ⊢ 𝔹) (pure : Pure condition) (safe : Safe condition Set.univ)
    (selected : Bool) (row : Table.Row context ty) (semantic : (Types.environment context).Carrier)
    (differs : meaning condition safe semantic = !selected) :
    (row.mask condition pure safe selected).law semantic = Measure.zero _ := by
  unfold Table.Row.law
  rw [Table.Row.mask_weight, differs]
  cases selected <;>
    · change Measure.smul (ENNReal.finite ((Values.literalPoint (place := .top) (.real .nonneg) ⟨0, rfl⟩))) _ = _
      rw [literal_zero, Measure.zero_smul]

/-! ### Laws -/

/-- A return is its one row. -/
@[trust_claim] theorem ret_law (value : context ⊢ ty) (pure : Pure value)
    (safe : Safe value Set.univ) : Table.LawRows (.ret value) (Table.ret value pure safe) where
  safe := Safe.ret safe
  law semantic := by
    rw [Safe.Rules.ret_everywhere_of value _ safe, Laws.embed_unit,
      Probability.QuasiBorel.SFinite.pure_val]
    change _ = Measure.add (Measure.smul (ENNReal.finite
      (meaning (Phrase.literal (context := context) (.real .nonneg) ⟨1, rfl⟩) ((Safe.literal (.real .nonneg) ⟨1, rfl⟩)) semantic))
        (Measure.dirac _ _)) (Measure.zero _)
    rw [Safe.Rules.literal_apply, Measure.add_zero, literal_one, Measure.one_smul]
    rfl

/-- A score is the unit at its weight. -/
@[trust_claim] theorem score_law (weight : context ⊢ ℝ≥0) (pure : Pure weight)
    (safe : Safe weight Set.univ) :
    Table.LawRows (.score weight) (Table.score weight pure safe) where
  safe := Safe.score safe
  law semantic := by
    rw [Safe.Rules.score_apply weight _ safe]
    change (Primitive.scoreValue (meaning weight safe semantic)).val = _
    rw [Primitive.scoreValue_apply, Probability.QuasiBorel.SFinite.map_val,
      Probability.QuasiBorel.SFinite.score_val, Measure.map_smul, Measure.map_dirac]
    change _ = Measure.add (Measure.smul _ (Measure.dirac _ ())) (Measure.zero _)
    rw [Measure.add_zero]
    rfl

/-- Inclusion into the measure grade keeps the rows. -/
@[trust_claim] theorem lift_law {source : context ⊢ Prob ty} {table : Table context ty}
    (rows : Table.LawRows source table) : Table.LawRows (.lift source) table where
  safe := Safe.lift rows.safe
  law semantic := by
    have read : meaning (.lift source) (Safe.lift rows.safe) semantic =
        Probability.QuasiBorel.SFinite.ofProbability (meaning source rows.safe semantic) :=
      (Safe.Meaning.meaning_apply _ _ _).trans
        ((Safe.lift_apply source _ _).trans (congrArg _ (Safe.Meaning.meaning_apply _ _ _).symm))
    rw [read]
    exact rows.law semantic

/-- A bind reads the continuation's rows at each first row, at any type of the
first result. -/
@[trust_claim] theorem bind_law {first : Ty} {left right : Grade} {source : Code context left first}
    {continuation : Code (first :: context) right ty} {sourceTable : Table context first}
    {nextTable : Table (first :: context) ty} (sourceRows : Table.LawRows source sourceTable)
    (nextRows : Table.LawRows continuation nextTable) :
    Table.LawRows (.bind source continuation) (sourceTable.bind nextTable) where
  safe := Safe.Meaning.bind_safe source continuation sourceRows.safe
    (safe_restrict continuation (fun _ _ => trivial) nextRows.safe)
  law semantic := by
    rw [Safe.Meaning.bind_embed_everywhere source continuation _ sourceRows.safe nextRows.safe,
      Probability.QuasiBorel.SFinite.bind_val, sourceRows.law]
    unfold Table.law Table.bind
    rw [Measure.listSum_bind, List.map_flatMap, Measure.listSum_flatMap, List.map_map]
    congr 1
    apply List.map_congr_left
    intro head _
    change (Measure.smul _ (Measure.dirac _ _)).bind _ = _
    rw [Measure.smul_bind, Measure.dirac_bind, Probability.QuasiBorel.SFinite.toKernel_apply]
    change Measure.smul _ (Probability.QuasiBorel.Hom.toFun (Monad.Laws.embed right _)
      (meaning continuation nextRows.safe
        (meaning head.outcome head.outcomeSafe semantic, semantic))).val = _
    rw [nextRows.law, Table.law, Measure.smul_listSum, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro next _
    exact (Table.Row.bind_law head next semantic).symm

/-- The scrutinee of a Boolean branch, `if condition then inl () else inr ()`,
is safe everywhere where its condition is. -/
theorem branchScrutinee_safe {condition : context ⊢ 𝔹} (safe : Safe condition Set.univ) :
    Safe (Val.ite condition (Val.inl Val.unit) (Val.inr Val.unit)) Set.univ :=
  Safe.ite safe (Safe.inl Safe.unit) (Safe.inr Safe.unit)

/-- A Boolean branch keeps both arms, each masked to its condition. -/
@[trust_claim] theorem branch_law {grade : Grade} (condition : context ⊢ 𝔹) (pure : Pure condition)
    (conditionSafe : Safe condition Set.univ) {onTrue onFalse : Code (.unit :: context) grade ty}
    {trueTable falseTable : Table (.unit :: context) ty} (trueRows : Table.LawRows onTrue trueTable)
    (falseRows : Table.LawRows onFalse falseTable) :
    Table.LawRows
      (.sumCases (Val.ite condition (Val.inl Val.unit) (Val.inr Val.unit)) onTrue onFalse)
      (Table.branch condition pure conditionSafe trueTable falseTable) where
  safe := Safe.sumCases (branchScrutinee_safe conditionSafe)
    (safe_restrict onTrue (fun _ _ => trivial) trueRows.safe)
    (safe_restrict onFalse (fun _ _ => trivial) falseRows.safe)
  law semantic := by
    have kept : ∀ (selected : Bool) (table : Table (.unit :: context) ty),
        meaning condition conditionSafe semantic = selected →
          Measure.listSum (table.rows.map ((fun row => row.law semantic) ∘
              fun row =>
                (row.instantiate Val.unit rfl unit_safe).mask condition pure conditionSafe
                  selected)) = table.law ((), semantic) := by
      intro selected table selects
      unfold Table.law
      congr 1
      apply List.map_congr_left
      intro row _
      change ((row.instantiate Val.unit rfl unit_safe).mask condition pure conditionSafe
        selected).law semantic = _
      rw [Table.Row.mask_kept_law condition pure conditionSafe selected _ semantic selects,
        Table.Row.instantiate_law]
      rfl
    have dropped : ∀ (selected : Bool) (table : Table (.unit :: context) ty),
        meaning condition conditionSafe semantic = !selected →
          Measure.listSum (table.rows.map ((fun row => row.law semantic) ∘
              fun row =>
                (row.instantiate Val.unit rfl unit_safe).mask condition pure conditionSafe
                  selected)) = Measure.zero _ := by
      intro selected table differs
      apply Measure.listSum_zero
      intro measure member
      obtain ⟨row, _, rowEq⟩ := List.mem_map.mp member
      rw [← rowEq]
      exact Table.Row.mask_dropped_law condition pure conditionSafe selected _ semantic differs
    unfold Table.law Table.branch
    rw [List.map_append, Measure.listSum_append, List.map_map, List.map_map]
    erw [Safe.Meaning.sumCases_everywhere _ onTrue onFalse _
        (branchScrutinee_safe conditionSafe) trueRows.safe falseRows.safe,
      Operations.sumCases_apply,
      Safe.Values.ite_apply condition (Val.inl Val.unit) (Val.inr Val.unit) _
        conditionSafe (Safe.inl Safe.unit)
        (Safe.inr Safe.unit) semantic]
    rw [Safe.Rules.inl_apply _ _ Safe.unit, Safe.Rules.inr_apply _ _ Safe.unit]
    cases selects : meaning condition conditionSafe semantic
    · rw [kept false falseTable selects, dropped true trueTable selects, Measure.zero_add]
      exact falseRows.law ((), semantic)
    · rw [kept true trueTable selects, dropped false falseTable selects, Measure.add_zero]
      exact trueRows.law ((), semantic)

end RePPL.Inference.Exact.Rows.Law

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
