import RePPL.Ch.Finite.Sound.Trust
import RePPL.Ch.HigherOrder.FirstOrder
import RePPL.Ch.HigherOrder.Renaming
import Trust.Claim

/-! # Finite rows at the higher-order law

Exact and quasi-Borel values agree through one raw value. The relation retains
function-valued intermediate rows without requiring a measurable raw carrier.
A represented table has the same finite weights and related semantic rows.
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite

open Problib Problib.Measure Problib.Real RePPL.Ch.Semantics

/-- An exact value and a quasi-Borel point share a trusted raw value. -/
def ValueRelated (ty : Ty) (exact : ty.denote base)
    (semantic : (HigherOrder.space ty).Carrier) : Prop :=
  ∃ raw, Represents ty exact (Cert.trusted ty) raw ∧ HigherOrder.Related ty semantic raw

/-- Both environments agree with the same raw de Bruijn environment. -/
def InputsRelated (context : Ctx) (exact : Env base context)
    (semantic : (HigherOrder.environment context).Carrier) : Prop :=
  ∃ raw, EnvRepresents context exact (EnvCert.trusted context) raw ∧
    HigherOrder.EnvironmentsRelated context semantic raw

@[trust_claim] theorem InputsRelated.cons {context : Ctx} {ty : Ty} {exact : Env base context}
    {semantic : (HigherOrder.environment context).Carrier} {value : ty.denote base}
    {point : (HigherOrder.space ty).Carrier} (head : ValueRelated ty value point)
    (tail : InputsRelated context exact semantic) :
    InputsRelated (ty :: context) (value, exact) (point, semantic) := by
  obtain ⟨rawHead, headExact, headSemantic⟩ := head
  obtain ⟨rawTail, tailExact, tailSemantic⟩ := tail
  exact ⟨(rawHead, rawTail), ⟨headExact, tailExact⟩, ⟨headSemantic, tailSemantic⟩⟩

@[trust_claim] theorem InputsRelated.embed {context : Ctx} (e : FirstOrderContext context)
    (exact : Env base context) :
    InputsRelated context exact (HigherOrder.ofAtomicEnvironmentHom e (embedEnv e exact)) :=
  ⟨embedEnv e exact, envRepresents_embedEnv e exact,
    (HigherOrder.environmentsRelated_iff_toAtomicEnvironment e _ _).mpr
      (HigherOrder.toAtomicEnvironment_ofAtomicEnvironment e _)⟩

/-- Accepted pure evaluation preserves the common-raw relation, at arbitrary
intermediate types. The existing two value theorems supply its two halves. -/
@[trust_claim] theorem eval_value_related {context : Ctx} {ty : Ty}
    (value : context ⊢ ty) (pure : Pure value) (exact : Env base context)
    (semantic : (HigherOrder.environment context).Carrier)
    (inputs : InputsRelated context exact semantic) (accepted : accepts value pure exact = true) :
    ValueRelated ty (value.eval base pure exact) (HigherOrder.meaning value pure semantic) := by
  obtain ⟨raw, represented, related⟩ := inputs
  refine ⟨value.eval Semantics.base pure raw, ?_,
    HigherOrder.meaning_related value pure semantic raw related⟩
  obtain ⟨cert, found, full | free⟩ := accepts_cases accepted
  · exact Cert.represents_trusted_of_full _ _ cert _ full
      (eval_represents value pure exact (EnvCert.trusted context) raw represented cert found)
  · exact represents_trusted_of_comparisonFree value pure free exact raw represented

@[trust_claim] theorem ValueRelated.toAtomic {ty : Ty} (o : FirstOrder ty) {exact : ty.denote base}
    {semantic : (HigherOrder.space ty).Carrier} (related : ValueRelated ty exact semantic) :
    HigherOrder.toAtomic o semantic = embed o exact := by
  obtain ⟨raw, represented, agrees⟩ := related
  exact ((HigherOrder.related_iff_toAtomic o _ _).mp agrees).trans
    ((represents_iff_embed o _ _).mp represented)

/-- Rows that keep their exact weights and relate their values, at any carrier
and under any relation. `RowsRelated` is its instance at `ValueRelated`. -/
def RowsAgree {α : Type} {space : QuasiBorel.Space QuasiBorel.SFinite.realSource}
    (related : α → space.Carrier → Prop) (exact : Table α) (semantic : Table space.Carrier) :
    Prop :=
  Relation.ListLift (fun left right => left.2 = right.2 ∧ related left.1 right.1)
    exact.weights semantic.weights

@[trust_claim] theorem RowsAgree.add {α : Type}
    {space : QuasiBorel.Space QuasiBorel.SFinite.realSource} {related : α → space.Carrier → Prop}
    {left right : Table α} {first second : Table space.Carrier}
    (a : RowsAgree related left first) (b : RowsAgree related right second) :
    RowsAgree related (left + right) (first + second) := by
  cases left
  cases first
  dsimp only [RowsAgree] at a
  induction a with
  | nil => exact b
  | cons head tail ih => exact .cons head ih

@[trust_claim] theorem RowsAgree.scale {α : Type}
    {space : QuasiBorel.Space QuasiBorel.SFinite.realSource} {related : α → space.Carrier → Prop}
    {exact : Table α} {semantic : Table space.Carrier} (rows : RowsAgree related exact semantic)
    (factor : NNTerm) : RowsAgree related (exact.scale factor) (semantic.scale factor) := by
  cases exact
  cases semantic
  dsimp only [RowsAgree] at rows
  induction rows with
  | nil => exact .nil
  | cons head tail ih => exact .cons ⟨congrArg (NNTerm.mul factor) head.1, head.2⟩ ih

/-- Row correspondence retains each exact weight, including zero weights. -/
def RowsRelated (ty : Ty) (exact : Table (ty.denote base))
    (semantic : Table (HigherOrder.space ty).Carrier) : Prop :=
  Relation.ListLift (fun left right => left.2 = right.2 ∧ ValueRelated ty left.1 right.1)
    exact.weights semantic.weights

@[trust_claim] theorem RowsRelated.add {ty : Ty} {left right : Table (ty.denote base)}
    {first second : Table (HigherOrder.space ty).Carrier}
    (a : RowsRelated ty left first) (b : RowsRelated ty right second) :
    RowsRelated ty (left + right) (first + second) :=
  RowsAgree.add a b

@[trust_claim] theorem RowsRelated.scale {ty : Ty} {exact : Table (ty.denote base)}
    {semantic : Table (HigherOrder.space ty).Carrier} (related : RowsRelated ty exact semantic)
    (factor : NNTerm) : RowsRelated ty (exact.scale factor) (semantic.scale factor) :=
  RowsAgree.scale related factor

@[trust_claim] theorem RowsRelated.total {ty : Ty} {exact : Table (ty.denote base)}
    {semantic : Table (HigherOrder.space ty).Carrier} (related : RowsRelated ty exact semantic) :
    exact.total = semantic.total := by
  cases exact
  cases semantic
  dsimp only [RowsRelated] at related
  induction related with
  | nil => rfl
  | cons head tail ih => exact congr (congrArg NNTerm.add head.1) ih

@[trust_claim] theorem RowsRelated.booleans (table : Table Bool) : RowsRelated .bool table table := by
  cases table with
  | mk rows =>
      induction rows with
      | nil => exact .nil
      | cons head tail ih => exact .cons ⟨rfl, ⟨head.1, rfl, rfl⟩⟩ ih

/-- A finite table reads the same region in either measurable structure, when
that region is measurable in both. Only its weighted points are inspected. -/
@[trust_claim] theorem Table.toMeasure_change_space {α : Type} (table : Table α) (first second : Space α)
    (region : Set α) (firstMeasurable : first.Measurable region)
    (secondMeasurable : second.Measurable region) :
    table.toMeasure first region = table.toMeasure second region := by
  cases table with
  | mk rows =>
      induction rows with
      | nil =>
          change (Measure.zero first) region = (Measure.zero second) region
          rw [Measure.zero_apply, Measure.zero_apply]
      | cons head tail ih =>
          rw [Table.toMeasure_cons, Table.toMeasure_cons,
            Measure.add_apply_measurable _ _ firstMeasurable,
            Measure.add_apply_measurable _ _ secondMeasurable,
            Measure.smul_apply_measurable _ _ firstMeasurable,
            Measure.smul_apply_measurable _ _ secondMeasurable,
            Measure.dirac_apply _ _ firstMeasurable, Measure.dirac_apply _ _ secondMeasurable, ih]

@[trust_claim] theorem RowsRelated.read {ty : Ty} (o : FirstOrder ty) {exact : Table (ty.denote base)}
    {semantic : Table (HigherOrder.space ty).Carrier} (related : RowsRelated ty exact semantic) :
    semantic.map (HigherOrder.toAtomic o) = exact.map (embed o) := by
  cases exact
  cases semantic
  dsimp only [RowsRelated] at related
  apply congrArg Table.mk
  induction related with
  | nil => rfl
  | cons head tail ih =>
      exact congr (congrArg List.cons (Prod.ext (ValueRelated.toAtomic o head.2) head.1.symm)) ih

/-- A law is a finite semantic table with exactly the evaluator's weights. -/
def TableRepresents (ty : Ty) (table : Table (ty.denote base))
    (law : QuasiBorel.SFinite.Law (HigherOrder.space ty)) : Prop :=
  ∃ semantic, RowsRelated ty table semantic ∧
    law.val = semantic.toMeasure (HigherOrder.space ty).toMeasurable

/-- A represented law's mass is the exact finite table's total. -/
@[trust_claim] theorem TableRepresents.mass {ty : Ty} {table : Table (ty.denote base)}
    {law : QuasiBorel.SFinite.Law (HigherOrder.space ty)} (represented : TableRepresents ty table law) :
    law.val Set.univ = ENNReal.finite table.total.denote := by
  obtain ⟨semantic, rows, equal⟩ := represented
  rw [equal, Table.toMeasure_univ, ← rows.total]

/-- Bind needs witnesses only at the finitely many source rows. The existing
continuation morphism supplies measurability; no family of chosen tables over
the whole semantic carrier is constructed. -/
@[trust_claim] theorem RowsAgree.bind {α β : Type}
    {source target : QuasiBorel.Space QuasiBorel.SFinite.realSource}
    {related : α → source.Carrier → Prop} {other : β → target.Carrier → Prop}
    {table : Table α} {semantic : Table source.Carrier} (rows : RowsAgree related table semantic)
    (family : α → Table β)
    (kernel : QuasiBorel.Hom source (QuasiBorel.SFinite.object target))
    (represents : ∀ row ∈ table.weights, ∀ point, related row.1 point →
      ∃ image, RowsAgree other (family row.1) image ∧
        (kernel point).val = image.toMeasure target.toMeasurable) :
    ∃ image, RowsAgree other (table.bind family) image ∧
      (semantic.toMeasure source.toMeasurable).bind (QuasiBorel.SFinite.toKernel kernel) =
        image.toMeasure target.toMeasurable := by
  cases table
  cases semantic
  dsimp only [RowsAgree] at rows
  revert represents
  induction rows with
  | nil => intro _; exact ⟨0, .nil, Measure.zero_bind _⟩
  | @cons head point tail rest headRelated tailRelated ih =>
      intro represents
      obtain ⟨current, currentRows, currentEqual⟩ :=
        represents head (List.Mem.head _) point.1 headRelated.2
      obtain ⟨later, laterRows, laterEqual⟩ :=
        ih (fun row member => represents row (List.Mem.tail _ member))
      refine ⟨current.scale head.2 + later, (currentRows.scale head.2).add laterRows, ?_⟩
      change (Measure.add (Measure.smul (ENNReal.finite point.2.denote)
        (Measure.dirac _ point.1)) ((Table.mk rest).toMeasure _)).bind _ = _
      rw [Measure.add_bind, Measure.smul_bind, Measure.dirac_bind,
        QuasiBorel.SFinite.toKernel_apply, currentEqual, laterEqual,
        Table.toMeasure_add, Table.toMeasure_scale, headRelated.1]

/-- `RowsAgree.bind` at the relation between exact and quasi-Borel values. -/
@[trust_claim] theorem RowsRelated.bind {first ty : Ty} {table : Table (first.denote base)}
    {semantic : Table (HigherOrder.space first).Carrier} (rows : RowsRelated first table semantic)
    (family : first.denote base → Table (ty.denote base))
    (kernel : QuasiBorel.Hom (HigherOrder.space first)
      (QuasiBorel.SFinite.object (HigherOrder.space ty)))
    (represents : ∀ row ∈ table.weights, ∀ point, ValueRelated first row.1 point →
      TableRepresents ty (family row.1) (kernel point)) :
    ∃ target, RowsRelated ty (table.bind family) target ∧
      (semantic.toMeasure (HigherOrder.space first).toMeasurable).bind
        (QuasiBorel.SFinite.toKernel kernel) = target.toMeasure (HigherOrder.space ty).toMeasurable :=
  RowsAgree.bind rows family kernel represents

/-- A tensor's rows relate exactly when its entries do. -/
@[trust_claim] theorem valueRelated_tensor {shape : Shape} {element : Ty}
    {exact : (Ty.tensor shape element).denote base}
    {semantic : (HigherOrder.space (.tensor shape element)).Carrier} :
    ValueRelated (.tensor shape element) exact semantic ↔
      ∀ index, ValueRelated element (exact index) (semantic index) := by
  constructor
  · rintro ⟨raw, represented, related⟩ index
    exact ⟨raw index, represented index, related index⟩
  · intro each
    exact ⟨fun index => Classical.choose (each index),
      fun index => (Classical.choose_spec (each index)).1,
      fun index => (Classical.choose_spec (each index)).2⟩

/-- A left injection relates only to a left injection of a related point. -/
@[trust_claim] theorem ValueRelated.inl {left right : Ty} {value : left.denote base}
    {semantic : (HigherOrder.space (.sum left right)).Carrier}
    (related : ValueRelated (.sum left right) (.inl value) semantic) :
    ∃ point, semantic = .inl point ∧ ValueRelated left value point := by
  obtain ⟨raw, represented, agrees⟩ := related
  cases raw with
  | inl raw =>
      cases semantic with
      | inl point => exact ⟨point, rfl, raw, represented, agrees⟩
      | inr _ => exact (agrees : False).elim
  | inr _ => exact (represented : False).elim

/-- A right injection relates only to a right injection of a related point. -/
@[trust_claim] theorem ValueRelated.inr {left right : Ty} {value : right.denote base}
    {semantic : (HigherOrder.space (.sum left right)).Carrier}
    (related : ValueRelated (.sum left right) (.inr value) semantic) :
    ∃ point, semantic = .inr point ∧ ValueRelated right value point := by
  obtain ⟨raw, represented, agrees⟩ := related
  cases raw with
  | inr raw =>
      cases semantic with
      | inr point => exact ⟨point, rfl, raw, represented, agrees⟩
      | inl _ => exact (agrees : False).elim
  | inl _ => exact (represented : False).elim

/-! ### Law readings of the evaluator's leaves -/

/-- An exact first-order value relates to its embedding carried back. -/
@[trust_claim] theorem valueRelated_ofAtomic {ty : Ty} (o : FirstOrder ty) (value : ty.denote base) :
    ValueRelated ty value (HigherOrder.ofAtomic o (embed o value)) :=
  ⟨embed o value, (represents_iff_embed o _ _).mpr rfl,
    (HigherOrder.related_iff_toAtomic o _ _).mpr (HigherOrder.toAtomic_ofAtomic o _)⟩

/-- At a first-order type, a law whose carrier measure the table represents is
a law the table represents. Rows are carried back along `ofAtomic`, which
inverts `toAtomic`. -/
@[trust_claim] theorem TableRepresents.of_lawMeasure {ty : Ty} (o : FirstOrder ty) {grade : Grade}
    {law : (HigherOrder.laws grade (HigherOrder.space ty)).Carrier} {table : Table (ty.denote base)}
    (equal : HigherOrder.lawMeasure grade o law = embedTable o table) :
    TableRepresents ty table (HigherOrder.Laws.embed grade (HigherOrder.space ty) law) := by
  have identity : MeasurableMap o.space (HigherOrder.atomic o).toMeasurable fun value => value := by
    show MeasurableMap o.space
      (QuasiBorel.Space.toMeasurable (QuasiBorel.Space.ofMeasurable Real.borel o.space)) _
    rw [QuasiBorel.Space.toMeasurable_of_standardBorel_real o.standardBorel]
    exact MeasurableMap.identity o.space
  have back : MeasurableMap o.space (HigherOrder.space ty).toMeasurable (HigherOrder.ofAtomic o) :=
    MeasurableMap.comp (HigherOrder.ofAtomic o).toMeasurable identity
  refine ⟨table.map fun value => HigherOrder.ofAtomic o (embed o value), ?_, ?_⟩
  · clear equal
    cases table with
    | mk rows =>
        dsimp only [RowsRelated, Table.map]
        induction rows with
        | nil => exact .nil
        | cons head tail ih => exact .cons ⟨rfl, valueRelated_ofAtomic o head.1⟩ ih
  · have mapped : (table.map fun value => HigherOrder.ofAtomic o (embed o value)) =
        (table.map (embed o)).map (HigherOrder.ofAtomic o) := by
      clear equal
      cases table with
      | mk rows =>
          dsimp only [Table.map]
          congr 1
          induction rows with
          | nil => rfl
          | cons head tail ih => exact congrArg (_ :: ·) ih
    rw [mapped, Table.toMeasure_map _ _ back]
    change _ = (embedTable o table).map _ back
    rw [← equal, HigherOrder.lawMeasure_eq]
    apply Measure.ext
    intro set measurable
    have outer := Measure.map_apply
      ((HigherOrder.Laws.embed grade (HigherOrder.space ty) law).val.map (HigherOrder.toAtomic o)
        (HigherOrder.toAtomic_measurable o)) (HigherOrder.ofAtomic o) back @measurable
    have inner := Measure.map_apply (HigherOrder.Laws.embed grade (HigherOrder.space ty) law).val
      (HigherOrder.toAtomic o) (HigherOrder.toAtomic_measurable o) (back @measurable)
    refine Eq.trans ?_ (outer.trans inner).symm
    exact congrArg _ (funext fun value =>
      congrArg set (HigherOrder.ofAtomic_toAtomic o value).symm)

/-- A related point's Dirac law is represented by the exact value's Dirac table. -/
@[trust_claim] theorem TableRepresents.pure {ty : Ty} {exact : ty.denote base}
    {point : (HigherOrder.space ty).Carrier} (related : ValueRelated ty exact point) :
    TableRepresents ty (Table.dirac exact) (QuasiBorel.SFinite.pure _ point) :=
  ⟨Table.dirac point, .cons ⟨rfl, related⟩ .nil, (Table.toMeasure_dirac _ point).symm⟩

/-- The term a library call returns names the real the call returns. -/
theorem RealFunction.denote_term (function : RealFunction) (argument : Term) :
    (RealFunction.term function argument).denote = realFunction function argument.denote := by
  cases function with
  | exp => exact Term.denote_exponential argument
  | log => exact Term.denote_logarithm argument
  | sqrt => exact Term.denote_root argument
  | pi => rfl

/-- A library call's term relates to the call at a related argument. -/
@[trust_claim] theorem ValueRelated.realFunction (function : RealFunction) {exact : Term}
    {point : (HigherOrder.space .real).Carrier} (related : ValueRelated .real exact point) :
    ValueRelated .real (RealFunction.term function exact)
      (HigherOrder.realFunctionValue function point) := by
  have equal : point = exact.denote := related.toAtomic FirstOrder.real
  refine ⟨embed FirstOrder.real (RealFunction.term function exact),
    (represents_iff_embed FirstOrder.real _ _).mpr rfl,
    (HigherOrder.related_iff_toAtomic FirstOrder.real _ _).mpr ?_⟩
  change Semantics.realFunction function point = (RealFunction.term function exact).denote
  rw [RealFunction.denote_term, equal]

/-- A score's unit table, scaled by the exact weight, represents the score law
at the related weight. -/
@[trust_claim] theorem score_represents {exact : NNTerm}
    {weight : (HigherOrder.space .nnreal).Carrier} (related : ValueRelated .nnreal exact weight) :
    TableRepresents .unit ((Table.dirac ()).scale exact) (HigherOrder.scoreValue weight) := by
  have equal : weight = exact.denote := related.toAtomic FirstOrder.nnreal
  refine TableRepresents.of_lawMeasure (grade := .sfin) FirstOrder.unit ?_
  rw [HigherOrder.lawMeasure_eq]
  change (HigherOrder.scoreValue weight).val.map _ _ = _
  rw [HigherOrder.scoreValue_apply, QuasiBorel.SFinite.map_val, QuasiBorel.SFinite.score_val,
    Measure.map_smul, Measure.map_dirac, Measure.map_smul, Measure.map_dirac, equal]
  unfold embedTable
  rw [Table.map_scale, Table.toMeasure_scale]
  change _ = Measure.smul _ ((Table.dirac (embed FirstOrder.unit ())).toMeasure _)
  rw [Table.toMeasure_dirac]
  rfl

@[trust_claim] theorem RowsAgree.divide {α : Type}
    {space : QuasiBorel.Space QuasiBorel.SFinite.realSource} {related : α → space.Carrier → Prop}
    {exact : Table α} {semantic : Table space.Carrier} (rows : RowsAgree related exact semantic)
    (divisor : NNTerm) : RowsAgree related (exact.divide divisor) (semantic.divide divisor) := by
  cases exact
  cases semantic
  dsimp only [RowsAgree] at rows
  induction rows with
  | nil => exact .nil
  | cons head tail ih =>
      exact .cons ⟨congrArg (fun weight => NNTerm.div weight divisor) head.1, head.2⟩ ih

/-- A normalized table represents the normalization of the law its table
represents. Both sides divide by one total, because the rows carry the exact
weights. -/
@[trust_claim] theorem TableRepresents.normalize {ty : Ty} {table normalized : Table (ty.denote base)}
    {law other : QuasiBorel.SFinite.Law (HigherOrder.space ty)}
    (represented : TableRepresents ty table law) (found : table.normalize? = some normalized)
    (ready : Measure.IsNormalizable law.val) (equal : other.val = Measure.normalize law.val ready) :
    TableRepresents ty normalized other := by
  obtain ⟨semantic, rows, lawEqual⟩ := represented
  obtain ⟨positive, rfl⟩ := Table.normalize?_spec found
  have semanticPositive : Real.Construction.Dedekind.lt Real.Construction.Dedekind.zero
      semantic.total.val.denote := by
    rw [← rows.total]
    exact positive
  refine ⟨semantic.divide semantic.total, ?_, ?_⟩
  · rw [← rows.total]
    exact RowsAgree.divide rows _
  · rw [equal, Table.toMeasure_divide_total _ semantic semanticPositive]
    exact Measure.normalize_congr lawEqual _ _

/-- Represented summands sum to a represented list sum, at every measurable
region. -/
@[trust_claim] theorem TableRepresents.superpose {ty : Ty} {β : Type}
    (kernel : β → Table (ty.denote base))
    (laws : β → QuasiBorel.SFinite.Law (HigherOrder.space ty)) :
    (values : List β) → (∀ value ∈ values, TableRepresents ty (kernel value) (laws value)) →
      ∃ semantic, RowsRelated ty (superposeTable kernel values) semantic ∧
        ∀ region, (HigherOrder.space ty).toMeasurable.Measurable region →
          semantic.toMeasure (HigherOrder.space ty).toMeasurable region =
            listSum (values.map fun value => (laws value).val region)
  | [], _ => ⟨0, .nil, fun _ _ => Measure.zero_apply _⟩
  | [value], each => by
      obtain ⟨semantic, rows, equal⟩ := each value (List.Mem.head _)
      refine ⟨semantic, rows, fun region _ => ?_⟩
      rw [← equal]
      exact (ENNReal.add_zero _).symm
  | value :: next :: rest, each => by
      obtain ⟨head, headRows, headEqual⟩ := each value (List.Mem.head _)
      obtain ⟨tail, tailRows, tailEqual⟩ := TableRepresents.superpose kernel laws (next :: rest)
        fun other member => each other (List.Mem.tail _ member)
      refine ⟨head + tail, RowsRelated.add headRows tailRows, fun region measurable => ?_⟩
      rw [Table.toMeasure_add, Measure.add_apply_measurable _ _ @measurable,
        tailEqual region @measurable, ← headEqual]
      rfl

/-- A superposition's table represents the superposition law, when the body's
tables represent the body's laws at every listed index value. -/
@[trust_claim] theorem superpose_represents {context : Ctx} {index ty : Ty}
    (countable : Countable index) {values : List (index.denote base)}
    (listed : enumerate countable = some values)
    (body : QuasiBorel.Hom (HigherOrder.environment (index :: context))
      (HigherOrder.laws .sfin (HigherOrder.space ty)))
    (semantic : (HigherOrder.environment context).Carrier)
    (kernel : index.denote base → Table (ty.denote base))
    (each : ∀ value ∈ values, TableRepresents ty (kernel value)
      (body (HigherOrder.ofAtomic countable.firstOrder (embed countable.firstOrder value), semantic))) :
    TableRepresents ty (superposeTable kernel values)
      (HigherOrder.superposeValue countable body semantic) := by
  obtain ⟨target, rows, regions⟩ := TableRepresents.superpose kernel _ values each
  refine ⟨target, rows, ?_⟩
  apply Measure.ext
  intro region measurable
  rw [regions region @measurable, HigherOrder.superposeValue_apply,
    QuasiBorel.SFinite.Law.sum_val, Measure.sum_apply _ @measurable]
  have decoded := tsum_decode (Countable.enumeration Semantics.base countable)
    (lists_embed countable (enumerate_lists countable listed))
    fun value => (body (HigherOrder.ofAtomic countable.firstOrder value, semantic)).val region
  refine (ENNReal.tsum_congr fun position => ?_).trans (decoded.trans ?_)
  · cases (Countable.enumeration Semantics.base countable).decode position with
    | none => exact Measure.zero_apply _
    | some _ => rfl
  rw [List.map_map]
  rfl

end RePPL.Ch.Finite
