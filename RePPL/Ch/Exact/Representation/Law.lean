module
import RePPL.Ch.Syntax.Notation

public import RePPL.Ch.Exact.Representation.Relation
public import RePPL.Ch.Exact.Representation.EnumerationLaw
public import RePPL.Ch.Exact.Representation.Trust
public import RePPL.Ch.Meaning.FirstOrder.Values
public import RePPL.Ch.Meaning.Space.Renaming
public import RePPL.Ch.Meaning.Safe.Relation
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Exact.Representation.Law

open Probability Probability.Measure Probability.Real RePPL.Ch.Syntax RePPL.Ch.Carrier.Space

def InputsRelated (context : Core.Ctx) (exact : Core.Env Core.base context)
    (semantic : (Meaning.Space.Types.environment context).Carrier) : Prop :=
  ∃ raw,
    EnvRepresents context exact (Check.EnvCert.trusted context) raw ∧
      Meaning.Space.Relation.EnvironmentsRelated context semantic raw

@[trust_claim] theorem InputsRelated.cons {context : Core.Ctx} {ty : Type.Ty}
    {exact : Core.Env Core.base context}
    {semantic : (Meaning.Space.Types.environment context).Carrier} {value : ty.denote Core.base}
    {point : (Meaning.Space.Types.space ty).Carrier} (head : Relation.ValueRelated ty value point)
    (tail : InputsRelated context exact semantic) :
    InputsRelated (ty :: context) (value, exact) (point, semantic) := by
  obtain ⟨rawHead, headExact, headSemantic⟩ := head
  obtain ⟨rawTail, tailExact, tailSemantic⟩ := tail
  exact ⟨(rawHead, rawTail), ⟨headExact, tailExact⟩, ⟨headSemantic, tailSemantic⟩⟩

@[trust_claim] theorem InputsRelated.embed {context : Core.Ctx} (e : FirstOrderContext context)
    (exact : Core.Env Core.base context) :
    InputsRelated context exact
      (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom e (embedEnv e exact)) :=
  ⟨embedEnv e exact, envRepresents_embedEnv e exact,
    (Meaning.FirstOrder.Values.environmentsRelated_iff_toAtomicEnvironment e _ _).mpr
      (Meaning.FirstOrder.Values.toAtomicEnvironment_ofAtomicEnvironment e _)⟩

@[trust_claim] theorem eval_represents_trusted {context : Core.Ctx} {ty : Type.Ty}
    (value : context ⊢ ty) (pure : Core.Pure value) (exact : Core.Env Core.base context)
    (raw : Core.Env Carrier.Base.base context)
    (represented : EnvRepresents context exact (Check.EnvCert.trusted context) raw)
    (accepted : Check.accepts value pure exact = true) :
    Represents ty (value.eval Core.base pure exact) (Check.Certificate.Cert.trusted ty)
      (value.eval Carrier.Base.base pure raw) := by
  obtain ⟨cert, found, full | free⟩ := Check.accepts_cases accepted
  · exact Check.Certificate.Cert.represents_trusted_of_full _ _ cert _ full
      (Value.eval_represents value pure exact (Check.EnvCert.trusted context) raw represented cert
        found)
  · exact Free.represents_trusted_of_comparisonFree value pure free exact raw represented

@[trust_claim] theorem eval_value_related {context : Core.Ctx} {ty : Type.Ty} (value : context ⊢ ty)
    (pure : Core.Pure value) (exact : Core.Env Core.base context)
    (semantic : (Meaning.Space.Types.environment context).Carrier)
    (inputs : InputsRelated context exact semantic)
    (accepted : Check.accepts value pure exact = true) :
    Relation.ValueRelated ty (value.eval Core.base pure exact)
      (Meaning.Safe.Meaning.meaning value (Meaning.Safe.of_pure pure _) semantic) := by
  obtain ⟨raw, represented, related⟩ := inputs
  exact ⟨value.eval Carrier.Base.base pure raw,
    eval_represents_trusted value pure exact raw represented accepted,
    Meaning.Safe.Relation.meaning_related value pure _ semantic raw related⟩

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Representation.Relation.RowsAgree.add {α : Type}
    {space : QuasiBorel.Space QuasiBorel.SFinite.realSource} {related : α → space.Carrier → Prop}
    {left right : Table α} {first second : Table space.Carrier}
    (a : Relation.RowsAgree related left first) (b : Relation.RowsAgree related right second) :
    Relation.RowsAgree related (left + right) (first + second) := by
  cases left
  cases first
  dsimp only [Relation.RowsAgree] at a
  induction a with
  | nil => exact b
  | cons head tail ih => exact .cons head ih

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Representation.Relation.RowsAgree.scale {α : Type}
    {space : QuasiBorel.Space QuasiBorel.SFinite.realSource} {related : α → space.Carrier → Prop}
    {exact : Table α} {semantic : Table space.Carrier}
    (rows : Relation.RowsAgree related exact semantic) (factor : Term.NNTerm) :
    Relation.RowsAgree related (exact.scale factor) (semantic.scale factor) := by
  cases exact
  cases semantic
  dsimp only [Relation.RowsAgree] at rows
  induction rows with
  | nil => exact .nil
  | cons head tail ih => exact .cons ⟨congrArg (Term.NNTerm.mul factor) head.1, head.2⟩ ih

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Representation.Relation.RowsRelated.add {ty : Type.Ty}
    {left right : Table (ty.denote Core.base)}
    {first second : Table (Meaning.Space.Types.space ty).Carrier}
    (a : Relation.RowsRelated ty left first) (b : Relation.RowsRelated ty right second) :
    Relation.RowsRelated ty (left + right) (first + second) :=
  Relation.RowsAgree.add a b

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Representation.Relation.RowsRelated.prune
    {ty : Type.Ty} {exact : Table (ty.denote Core.base)}
    {semantic : Table (Meaning.Space.Types.space ty).Carrier}
    (related : Relation.RowsRelated ty exact semantic) :
    Relation.RowsRelated ty exact.prune semantic.prune :=
  Relation.RowsAgree.prune related

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Representation.Relation.RowsRelated.scale
    {ty : Type.Ty} {exact : Table (ty.denote Core.base)}
    {semantic : Table (Meaning.Space.Types.space ty).Carrier}
    (related : Relation.RowsRelated ty exact semantic) (factor : Term.NNTerm) :
    Relation.RowsRelated ty (exact.scale factor) (semantic.scale factor) :=
  Relation.RowsAgree.scale related factor

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Representation.Relation.RowsRelated.total
    {ty : Type.Ty} {exact : Table (ty.denote Core.base)}
    {semantic : Table (Meaning.Space.Types.space ty).Carrier}
    (related : Relation.RowsRelated ty exact semantic) : exact.total = semantic.total := by
  cases exact
  cases semantic
  dsimp only [Relation.RowsRelated] at related
  induction related with
  | nil => rfl
  | cons head tail ih => exact congr (congrArg Term.NNTerm.add head.1) ih

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Representation.Relation.RowsRelated.booleans
    (table : Table Bool) : Relation.RowsRelated .bool table table := by
  cases table with
  | mk rows =>
      induction rows with
      | nil => exact .nil
      | cons head tail ih => exact .cons ⟨rfl, ⟨head.1, rfl, rfl⟩⟩ ih

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Table.toMeasure_change_space {α : Type}
    (table : Table α) (first second : Space α) (region : Set α)
    (firstMeasurable : first.Measurable region) (secondMeasurable : second.Measurable region) :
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

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Representation.Relation.RowsRelated.read {ty : Type.Ty}
    (o : FirstOrder ty) {exact : Table (ty.denote Core.base)}
    {semantic : Table (Meaning.Space.Types.space ty).Carrier}
    (related : Relation.RowsRelated ty exact semantic) :
    semantic.map (Meaning.Space.Comparison.toAtomic o) = exact.map (embed o) := by
  cases exact
  cases semantic
  dsimp only [Relation.RowsRelated] at related
  apply congrArg Table.mk
  induction related with
  | nil => rfl
  | cons head tail ih =>
      exact congr
        (congrArg List.cons (Prod.ext (Relation.ValueRelated.toAtomic o head.2) head.1.symm)) ih

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Representation.Relation.TableRepresents.mass
    {ty : Type.Ty} {table : Table (ty.denote Core.base)}
    {law : QuasiBorel.SFinite.Law (Meaning.Space.Types.space ty)}
    (represented : Relation.TableRepresents ty table law) :
    law.val Set.univ = ENNReal.finite table.total.denote := by
  obtain ⟨semantic, rows, equal⟩ := represented
  rw [equal, Table.toMeasure_univ, ← rows.total]

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Representation.Relation.RowsAgree.bind {α β : Type}
    {source target : QuasiBorel.Space QuasiBorel.SFinite.realSource}
    {related : α → source.Carrier → Prop} {other : β → target.Carrier → Prop} {table : Table α}
    {semantic : Table source.Carrier} (rows : Relation.RowsAgree related table semantic)
    (family : α → Table β) (kernel : QuasiBorel.Hom source (QuasiBorel.SFinite.object target))
    (represents : ∀ row ∈ table.weights, ∀ point, related row.1 point →
      ∃ image, Relation.RowsAgree other (family row.1) image ∧
        (kernel point).val = image.toMeasure target.toMeasurable) :
    ∃ image,
      Relation.RowsAgree other (table.bind family) image ∧
        (semantic.toMeasure source.toMeasurable).bind (QuasiBorel.SFinite.toKernel kernel) =
          image.toMeasure target.toMeasurable := by
  cases table
  cases semantic
  dsimp only [Relation.RowsAgree] at rows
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
        QuasiBorel.SFinite.toKernel_apply, currentEqual, laterEqual, Table.toMeasure_add,
        Table.toMeasure_scale, headRelated.1]

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Representation.Relation.RowsRelated.bind
    {first ty : Type.Ty} {table : Table (first.denote Core.base)}
    {semantic : Table (Meaning.Space.Types.space first).Carrier}
    (rows : Relation.RowsRelated first table semantic)
    (family : first.denote Core.base → Table (ty.denote Core.base))
    (kernel : QuasiBorel.Hom (Meaning.Space.Types.space first)
      (QuasiBorel.SFinite.object (Meaning.Space.Types.space ty)))
    (represents : ∀ row ∈ table.weights, ∀ point, Relation.ValueRelated first row.1 point →
      Relation.TableRepresents ty (family row.1) (kernel point)) :
    ∃ target,
      Relation.RowsRelated ty (table.bind family) target ∧
        (semantic.toMeasure (Meaning.Space.Types.space first).toMeasurable).bind
            (QuasiBorel.SFinite.toKernel kernel) =
          target.toMeasure (Meaning.Space.Types.space ty).toMeasurable :=
  Relation.RowsAgree.bind rows family kernel represents

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Representation.Relation.TableRepresents.pure
    {ty : Type.Ty} {exact : ty.denote Core.base} {point : (Meaning.Space.Types.space ty).Carrier}
    (related : Relation.ValueRelated ty exact point) :
    Relation.TableRepresents ty (Table.dirac exact) (QuasiBorel.SFinite.pure _ point) :=
  ⟨Table.dirac point, .cons ⟨rfl, related⟩ .nil, (Table.toMeasure_dirac _ point).symm⟩

@[trust_claim] theorem score_represents {exact : Term.NNTerm}
    {weight : (Meaning.Space.Types.space (.real .nonneg)).Carrier}
    (related : Relation.ValueRelated (.real .nonneg) exact weight) :
    Relation.TableRepresents .unit ((Table.dirac ()).scale exact)
      (Meaning.Space.Primitive.scoreValue weight) := by
  have equal : weight = exact.denote := related.toAtomic (FirstOrder.real .nonneg)
  refine Relation.TableRepresents.of_lawMeasure (grade := .sfin) FirstOrder.unit ?_
  rw [Meaning.FirstOrder.Values.lawMeasure_eq]
  change (Meaning.Space.Primitive.scoreValue weight).val.map _ _ = _
  rw [Meaning.Space.Primitive.scoreValue_apply, QuasiBorel.SFinite.map_val,
    QuasiBorel.SFinite.score_val, Measure.map_smul, Measure.map_dirac, Measure.map_smul,
    Measure.map_dirac, equal]
  unfold embedTable
  rw [Table.map_scale, Table.toMeasure_scale]
  change _ = Measure.smul _ ((Table.dirac (embed FirstOrder.unit ())).toMeasure _)
  rw [Table.toMeasure_dirac]
  rfl

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Representation.Relation.RowsAgree.divide {α : Type}
    {space : QuasiBorel.Space QuasiBorel.SFinite.realSource} {related : α → space.Carrier → Prop}
    {exact : Table α} {semantic : Table space.Carrier}
    (rows : Relation.RowsAgree related exact semantic) (divisor : Term.PosTerm) :
    Relation.RowsAgree related (exact.divide divisor) (semantic.divide divisor) := by
  cases exact
  cases semantic
  dsimp only [Relation.RowsAgree] at rows
  induction rows with
  | nil => exact .nil
  | cons head tail ih =>
      exact .cons ⟨congrArg (fun weight => Term.NNTerm.div weight divisor) head.1, head.2⟩ ih

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Representation.Relation.TableRepresents.normalize
    {ty : Type.Ty} {table normalized : Table (ty.denote Core.base)}
    {law other : QuasiBorel.SFinite.Law (Meaning.Space.Types.space ty)}
    (represented : Relation.TableRepresents ty table law)
    (found : table.normalize? = some normalized) (ready : Measure.IsNormalizable law.val)
    (equal : other.val = Measure.normalize law.val ready) :
    Relation.TableRepresents ty normalized other := by
  obtain ⟨semantic, rows, lawEqual⟩ := represented
  obtain ⟨positive, rfl⟩ := Table.normalize?_spec found
  have semanticPositive : Real.Construction.Dedekind.lt Real.Construction.Dedekind.zero
      semantic.total.val.denote := by
    rw [← rows.total]
    exact positive
  have same : (⟨table.total.val, positive⟩ : Term.PosTerm) =
      ⟨semantic.total.val, semanticPositive⟩ :=
    Subtype.ext (congrArg (fun total : Term.NNTerm => total.val) rows.total)
  refine ⟨semantic.divide ⟨semantic.total.val, semanticPositive⟩, ?_, ?_⟩
  · rw [same]
    exact Relation.RowsAgree.divide rows _
  · rw [equal, Table.toMeasure_divide_total _ semantic semanticPositive]
    exact Measure.normalize_congr lawEqual _ _

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Representation.Relation.TableRepresents.superpose
    {ty : Type.Ty} {β : Type} (kernel : β → Table (ty.denote Core.base))
    (laws : β → QuasiBorel.SFinite.Law (Meaning.Space.Types.space ty)) :
    (values : List β) →
      (∀ value ∈ values, Relation.TableRepresents ty (kernel value) (laws value)) →
      ∃ semantic,
        Relation.RowsRelated ty (Table.Algebra.superposeTable kernel values) semantic ∧
          ∀ region,
            (Meaning.Space.Types.space ty).toMeasurable.Measurable region →
              semantic.toMeasure (Meaning.Space.Types.space ty).toMeasurable region =
                Check.Enumeration.listSum (values.map fun value => (laws value).val region)
  | [], _ => ⟨0, .nil, fun _ _ => Measure.zero_apply _⟩
  | [value], each => by
      obtain ⟨semantic, rows, equal⟩ := each value (List.Mem.head _)
      refine ⟨semantic, rows, fun region _ => ?_⟩
      rw [← equal]
      exact (ENNReal.add_zero _).symm
  | value :: next :: rest, each => by
      obtain ⟨head, headRows, headEqual⟩ := each value (List.Mem.head _)
      obtain ⟨tail, tailRows, tailEqual⟩ := Relation.TableRepresents.superpose kernel laws (next :: rest)
        fun other member => each other (List.Mem.tail _ member)
      refine ⟨head + tail, Relation.RowsRelated.add headRows tailRows, fun region measurable => ?_⟩
      rw [Table.toMeasure_add, Measure.add_apply_measurable _ _ @measurable,
        tailEqual region @measurable, ← headEqual]
      rfl

end RePPL.Ch.Exact.Representation.Law
