import RePPL.Ag.Finite
import RePPL.Ch.Data
import RePPL.Ch.Finite.Decoder
import Trust.Claim

/-! # Samplers over exact reals

A sampler for a closed program is runnable code whose law is the program's
normalized kernel. The code reads one Uniform draw through a chain of cuts:
the draw below the first cut gives the first value, below the second the
second, and so on. Each cut is the running total of the normalized weights,
a term, so the cuts are exact reals and not rational stand-ins.

The term evaluator tables the delivered code, and `chain_table` gives that
table's rows: each value with the distance between consecutive cuts, which
is its normalized weight. The answer's witness is that table, so a pin can
read the sampler's law exactly as the evaluator computes it.
-/

set_option autoImplicit false

namespace RePPL.Ag

open RePPL.Ch RePPL.Ch.Semantics
open Problib.Measure Problib.Measure.Real Problib.Real Problib.Real.Construction

/-! ### Rows and cuts -/

/-- The rows decided positive, dropping those decided zero. A row whose sign
is not decided refuses. -/
def positiveRows? {α : Type} : List (α × Finite.NNTerm) → Option (List (α × Finite.NNTerm))
  | [] => some []
  | row :: rest =>
      match row.2.positive? with
      | some true => (positiveRows? rest).map (row :: ·)
      | some false => positiveRows? rest
      | none => none

/-- Every row kept is positive. -/
@[trust_claim] theorem positiveRows?_positive {α : Type} :
    {rows kept : List (α × Finite.NNTerm)} → positiveRows? rows = some kept →
      ∀ row ∈ kept, Dedekind.lt Dedekind.zero row.2.val.denote
  | [], kept, found => by cases found; intro row member; cases member
  | row :: rest, kept, found => by
      simp only [positiveRows?] at found
      split at found
      · rename_i decided
        obtain ⟨tail, tailFound, rfl⟩ := Option.map_eq_some_iff.mp found
        intro member inside
        cases inside with
        | head => exact (Finite.NNTerm.positive?_sound decided).mp rfl
        | tail _ inside => exact positiveRows?_positive tailFound member inside
      · exact positiveRows?_positive found
      · cases found

/-- A nonnegative term that is not positive is zero. -/
private theorem denote_zero_of_not_positive {weight : Finite.NNTerm}
    (decided : weight.positive? = some false) : weight.denote = NNReal.zero := by
  apply NNReal.ext
  have notPositive : ¬Dedekind.lt Dedekind.zero weight.val.denote := fun positive =>
    Bool.false_ne_true ((Finite.NNTerm.positive?_sound decided).mpr positive)
  exact Dedekind.le_antisymm (not_lt_iff_le.mp notPositive) weight.property

/-- Dropping rows of weight zero keeps the measure, pushed along any function. -/
@[trust_claim] theorem positiveRows?_toMeasure_map {α β : Type} (space : Space β) (function : α → β) :
    {rows kept : List (α × Finite.NNTerm)} → positiveRows? rows = some kept →
      ((Finite.Table.mk kept).map function).toMeasure space =
        ((Finite.Table.mk rows).map function).toMeasure space
  | [], kept, found => by cases found; rfl
  | row :: rest, kept, found => by
      simp only [positiveRows?] at found
      split at found
      · obtain ⟨tail, tailFound, rfl⟩ := Option.map_eq_some_iff.mp found
        change Measure.add _ (((Finite.Table.mk tail).map function).toMeasure space) =
          Measure.add _ (((Finite.Table.mk rest).map function).toMeasure space)
        rw [positiveRows?_toMeasure_map space function tailFound]
      · rename_i decided
        change _ = Measure.add (Measure.smul (ENNReal.finite row.2.denote)
          (Measure.dirac space (function row.1))) _
        rw [denote_zero_of_not_positive decided,
          show ENNReal.finite NNReal.zero = ENNReal.zero from rfl, Measure.zero_smul,
          Measure.zero_add]
        exact positiveRows?_toMeasure_map space function found
      · cases found

/-- Dropping rows of weight zero keeps the total. -/
@[trust_claim] theorem positiveRows?_total {α : Type} :
    {rows kept : List (α × Finite.NNTerm)} → positiveRows? rows = some kept →
      (Finite.Table.mk kept).total.val.denote = (Finite.Table.mk rows).total.val.denote
  | [], kept, found => by cases found; rfl
  | row :: rest, kept, found => by
      simp only [positiveRows?] at found
      split at found
      · obtain ⟨tail, tailFound, rfl⟩ := Option.map_eq_some_iff.mp found
        show (Finite.Term.sum _ _).denote = (Finite.Term.sum _ _).denote
        rw [Finite.Term.denote_sum, Finite.Term.denote_sum]
        exact congrArg _ (positiveRows?_total tailFound)
      · rename_i decided
        show _ = (Finite.Term.sum _ _).denote
        rw [Finite.Term.denote_sum,
          show row.2.val.denote = Dedekind.zero from
            congrArg NNReal.toReal (denote_zero_of_not_positive decided),
          Dedekind.zero_add]
        exact positiveRows?_total found
      · cases found

/-- Rows that match expected rows of the weights' own denotations name the
same measure, pushed along any function. -/
@[trust_claim] theorem RowsMatch.toMeasure_map {α β : Type} (space : Space β) (function : α → β) :
    {rows other : List (α × Finite.NNTerm)} →
      Finite.RowsMatch rows (other.map fun row => (row.1, row.2.val.denote)) →
        ((Finite.Table.mk rows).map function).toMeasure space =
          ((Finite.Table.mk other).map function).toMeasure space
  | [], [], _ => rfl
  | row :: rows, expected :: other, ⟨value, weight, rest⟩ => by
      have same : row.2.denote = expected.2.denote := NNReal.ext weight
      change Measure.add (Measure.smul (ENNReal.finite row.2.denote)
          (Measure.dirac space (function row.1))) _ =
        Measure.add (Measure.smul (ENNReal.finite expected.2.denote)
          (Measure.dirac space (function expected.1))) _
      simp only at value
      rw [same, value]
      exact congrArg _ (RowsMatch.toMeasure_map space function rest)
  | [], _ :: _, matched => matched.elim
  | _ :: _, [], matched => matched.elim

/-! ### The chain a table cuts -/

/-- The reader the evaluator uses for a closed program's draw. -/
abbrev closedRead : Finite.DrawFreeReader [.unitInterval] :=
  fun {_} leaf => Finite.uniformLeaf (context := []) () leaf

/-- A chain built for rows: each row but the last is a step whose value
quotes the row's value and whose cut is the running total through it. -/
inductive CutChain {ty : Ty} : Finite.NNTerm → (ty.denote Finite.base × Finite.NNTerm) →
    List (ty.denote Finite.base × Finite.NNTerm) → Type where
  | last {sum : Finite.NNTerm} {value : ty.denote Finite.base} {weight : Finite.NNTerm}
      (code : ([], 𝕀) ⊢ ty) (reads : closedRead code = some value)
      (leaf : Finite.leafValue code = true) : CutChain sum (value, weight) []
  | step {sum : Finite.NNTerm} {value : ty.denote Finite.base} {weight : Finite.NNTerm}
      {next : ty.denote Finite.base × Finite.NNTerm}
      {rest : List (ty.denote Finite.base × Finite.NNTerm)}
      (link : Finite.ChainStep (ty := ty) closedRead) (same : link.output = value)
      (cut : link.cut.denote = (Finite.NNTerm.add sum weight).val.denote)
      (tail : CutChain (Finite.NNTerm.add sum weight) next rest) :
      CutChain sum (value, weight) (next :: rest)

namespace CutChain

variable {ty : Ty}

private theorem add_denote (left right : Finite.NNTerm) :
    (Finite.NNTerm.add left right).val.denote = Dedekind.add left.val.denote right.val.denote :=
  Finite.Term.denote_sum left.val right.val

private theorem total_cons {α : Type} (row : α × Finite.NNTerm)
    (rest : List (α × Finite.NNTerm)) :
    (Finite.Table.mk (row :: rest)).total.val.denote =
      Dedekind.add row.2.val.denote (Finite.Table.mk rest).total.val.denote :=
  add_denote _ _

private theorem total_nil {α : Type} :
    (Finite.Table.mk ([] : List (α × Finite.NNTerm))).total.val.denote = Dedekind.zero := by
  show (Finite.Term.rat 0).denote = _
  rw [Finite.Term.denote_rat, Dedekind.ofRat_zero]

private theorem lt_add_positive {base shift : Carrier}
    (positive : Dedekind.lt Dedekind.zero shift) :
    Dedekind.lt base (Dedekind.add base shift) := by
  have shifted := Dedekind.add_lt_add_left base positive
  rwa [Dedekind.add_zero] at shifted

/-- The chain's steps. -/
def steps {sum : Finite.NNTerm} {head : ty.denote Finite.base × Finite.NNTerm}
    {rest : List (ty.denote Finite.base × Finite.NNTerm)} :
    CutChain sum head rest → List (Finite.ChainStep (ty := ty) closedRead)
  | .last .. => []
  | .step link _ _ tail => link :: tail.steps

/-- The value above every cut. -/
def lastCode {sum : Finite.NNTerm} {head : ty.denote Finite.base × Finite.NNTerm}
    {rest : List (ty.denote Finite.base × Finite.NNTerm)} :
    CutChain sum head rest → (([], 𝕀) ⊢ ty)
  | .last code .. => code
  | .step _ _ _ tail => tail.lastCode

/-- The last row's value. -/
def lastValue {sum : Finite.NNTerm} {head : ty.denote Finite.base × Finite.NNTerm}
    {rest : List (ty.denote Finite.base × Finite.NNTerm)} :
    CutChain sum head rest → ty.denote Finite.base
  | @CutChain.last _ _ value _ .. => value
  | .step _ _ _ tail => tail.lastValue

theorem lastCode_reads {sum : Finite.NNTerm} {head : ty.denote Finite.base × Finite.NNTerm}
    {rest : List (ty.denote Finite.base × Finite.NNTerm)} :
    (chain : CutChain sum head rest) → closedRead chain.lastCode = some chain.lastValue
  | .last _ reads _ => reads
  | .step _ _ _ tail => tail.lastCode_reads

theorem lastCode_leaf {sum : Finite.NNTerm} {head : ty.denote Finite.base × Finite.NNTerm}
    {rest : List (ty.denote Finite.base × Finite.NNTerm)} :
    (chain : CutChain sum head rest) → Finite.leafValue chain.lastCode = true
  | .last _ _ leaf => leaf
  | .step _ _ _ tail => tail.lastCode_leaf

/-- The cuts ascend strictly below one when every weight is positive and the
running total reaches one. -/
@[trust_claim] theorem ascending {sum : Finite.NNTerm} {head : ty.denote Finite.base × Finite.NNTerm}
    {rest : List (ty.denote Finite.base × Finite.NNTerm)} :
    (chain : CutChain sum head rest) →
      (∀ row ∈ head :: rest, Dedekind.lt Dedekind.zero row.2.val.denote) →
      Dedekind.add sum.val.denote (Finite.Table.mk (head :: rest)).total.val.denote =
        Dedekind.one →
      Finite.Ascending sum.val.denote (chain.steps.map (·.cut.denote))
  | @CutChain.last _ sum _ weight _ _ _, positive, total => by
      show Dedekind.lt sum.val.denote Dedekind.one
      rw [← total, total_cons, total_nil, Dedekind.add_zero]
      exact lt_add_positive (positive _ (List.Mem.head _))
  | @CutChain.step _ sum value weight next rest link _ cut tail, positive, total => by
      have above : Dedekind.lt sum.val.denote link.cut.denote := by
        rw [cut, add_denote]
        exact lt_add_positive (positive _ (List.Mem.head _))
      refine ⟨above, ?_⟩
      show Finite.Ascending link.cut.denote _
      rw [cut]
      apply tail.ascending fun row member => positive row (List.Mem.tail _ member)
      rw [add_denote, Dedekind.add_assoc, ← total_cons (value, weight)]
      exact total

/-- The distances between consecutive cuts are the rows' weights. -/
@[trust_claim] theorem widths {sum : Finite.NNTerm} {head : ty.denote Finite.base × Finite.NNTerm}
    {rest : List (ty.denote Finite.base × Finite.NNTerm)} :
    (chain : CutChain sum head rest) →
      Dedekind.add sum.val.denote (Finite.Table.mk (head :: rest)).total.val.denote =
        Dedekind.one →
      Finite.chainWidths sum.val.denote
          (chain.steps.map fun step => (step.output, step.cut.denote)) chain.lastValue =
        (head :: rest).map fun row => (row.1, row.2.val.denote)
  | @CutChain.last _ sum value weight _ _ _, total => by
      show [(value, Dedekind.sub Dedekind.one sum.val.denote)] = [(value, weight.val.denote)]
      rw [← total, total_cons, total_nil, Dedekind.add_zero, Dedekind.add_sub_self]
  | @CutChain.step _ sum value weight next rest link same cut tail, total => by
      show (link.output, Dedekind.sub link.cut.denote sum.val.denote) ::
          Finite.chainWidths link.cut.denote
            (tail.steps.map fun step => (step.output, step.cut.denote)) tail.lastValue = _
      have tailTotal : Dedekind.add (Finite.NNTerm.add sum weight).val.denote
          (Finite.Table.mk (next :: rest)).total.val.denote = Dedekind.one := by
        rw [add_denote, Dedekind.add_assoc, ← total_cons (value, weight)]
        exact total
      rw [cut, tail.widths tailTotal, same, add_denote, Dedekind.add_sub_self]
      rfl

end CutChain

/-! ### Building the chain -/

/-- A sample of the unit interval, at which the reader's leaves are read. -/
private def origin : UnitInterval :=
  ⟨Dedekind.zero, Dedekind.le_refl _, by
    rw [← Dedekind.ofRat_zero, ← Dedekind.ofRat_one]
    exact (Dedekind.ofRat_le_iff 0 1).mpr (by decide)⟩

/-- A cut the evaluator reads back from a term's quotation names the term's
real. -/
theorem closedRead_quote {term : Finite.Term} {code : ([], 𝕀) ⊢ ℝ}
    (quoted : Finite.quote? .real term = some code) {cut : Finite.Term}
    (reads : closedRead code = some cut) : cut.denote = term.denote := by
  obtain ⟨pure, means⟩ := Finite.quote?_denote .real term quoted
  have read := Finite.uniformLeaf_eval FirstOrderContext.nil FirstOrder.real () pure reads origin
  exact read.symm.trans (means _)

/-- Quote a value at the draw's context and read it back, refusing a value
that does not come back as itself or that is an `ite`. -/
def quoteLeaf? {ty : Ty} (data : Data ty) (value : ty.denote Finite.base) :
    Except String { code : ([], 𝕀) ⊢ ty //
      closedRead code = some value ∧ Finite.leafValue code = true } :=
  match data.quoteFinite? (context := [.unitInterval]) value with
  | none => .error "a value of the table has no quotation as code"
  | some code =>
      match reads : closedRead code with
      | none => .error "the evaluator does not read back a quoted value"
      | some output =>
          match data.finiteDecEq output value with
          | isFalse _ => .error "a quoted value reads back as a different term"
          | isTrue same =>
              if leaf : Finite.leafValue code = true then
                .ok ⟨code, same ▸ reads, leaf⟩
              else
                .error "a quoted value is a branch, not a leaf"

/-- Build the chain for rows, cutting after each row at the running total. -/
def cutChain? {ty : Ty} (data : Data ty) :
    (sum : Finite.NNTerm) → (head : ty.denote Finite.base × Finite.NNTerm) →
      (rest : List (ty.denote Finite.base × Finite.NNTerm)) →
      Except String (CutChain sum head rest)
  | _, (value, _), [] => do
      let leaf ← quoteLeaf? data value
      return .last leaf.val leaf.property.1 leaf.property.2
  | sum, (value, weight), next :: rest => do
      let leaf ← quoteLeaf? data value
      let running := Finite.NNTerm.add sum weight
      match quoted : Finite.quote? (context := [.unitInterval]) .real running.val with
      | none => .error "a cut of the sampler has no quotation as code"
      | some cutCode =>
          match reads : closedRead cutCode with
          | none => .error "the evaluator does not read back a quoted cut"
          | some cut =>
              let link : Finite.ChainStep (ty := ty) closedRead :=
                { value := leaf.val, threshold := cutCode, output := value, cut,
                  reads := leaf.property.1, cuts := reads,
                  leaf := Finite.uniformValueTable?_of_leafValue _ leaf.property.2 }
              let tail ← cutChain? data running next rest
              return .step link rfl (closedRead_quote quoted reads) tail

/-! ### The sampler answer -/

/-- Normalize a source at either measure grade. -/
def normalizeCode {result : Ty} : {grade : Grade} →
    Ch.Code [] grade result → (⊢ Prob result)
  | .prob, source => Ch.Code.normalize (Ch.Code.lift source)
  | .sfin, source => Ch.Code.normalize source

/-- The normalized source's table is the source table's normalization. -/
@[trust_claim] theorem normalizeCode_out {grade : Grade} {result : Ty} {source : Code [] grade result}
    {table normalized : Finite.Table (result.denote Finite.base)}
    (out : Finite.Out source () table) (found : table.normalize? = some normalized) :
    Finite.Out (normalizeCode source) () normalized := by
  cases grade with
  | prob =>
      show (do let table ← (Finite.table? (Code.lift source) () : Option _); table.normalize?) = _
      show (do let table ← (Finite.table? source () : Option _); table.normalize?) = _
      rw [out]
      exact found
  | sfin =>
      show (do let table ← (Finite.table? source () : Option _); table.normalize?) = _
      rw [out]
      exact found

/-- A buildable source whose table the evaluator decides positive has an
interpretation of its normalization. -/
@[trust_claim] theorem normalizeCode_interpreted {grade : Grade} {result : Ty} (resultType : FirstOrder result)
    {source : Code [] grade result} (buildable : Semantics.Buildable source)
    {table : Finite.Table (result.denote Finite.base)} (out : Finite.Out source () table)
    (positive : Dedekind.lt Dedekind.zero table.total.val.denote) :
    Nonempty (Interpretation FirstOrderContext.nil resultType (normalizeCode source)) := by
  let interpretation := Interpretation.ofBuildable FirstOrderContext.nil resultType source buildable
  cases grade with
  | prob =>
      exact ⟨interpretation.lift.normalize fun _ =>
        Finite.normalizable interpretation.lift
          (show Finite.Out (Code.lift source) () table from out)
          positive⟩
  | sfin =>
      exact ⟨interpretation.normalize fun _ => Finite.normalizable interpretation out positive⟩

/-- A normalized table's weights total one. -/
@[trust_claim] theorem total_normalize? {α : Type} {table normalized : Finite.Table α}
    (found : table.normalize? = some normalized) :
    normalized.total.val.denote = Dedekind.one := by
  have probability := Measure.normalize_isProbability _
    ((Finite.Table.toMeasure_isNormalizable (Space.discrete α) table
      (Finite.Table.normalize?_spec found).1))
  rw [← Finite.Table.toMeasure_normalize? (Space.discrete α) found] at probability
  have univ := probability.univ_eq_one
  rw [Finite.Table.toMeasure_univ] at univ
  exact congrArg NNReal.toReal (ENNReal.finite_injective univ)

/-- A draw is delivered as runnable closed code, and the witness is the table
the term evaluator computes for it. -/
@[implicit_reducible] def exactDraw (result : Ty) :
    Interface (Finite.Table (result.denote Finite.base)) where
  Exhibit := { code : ⊢ Prob result // Ch.Runnable code }
  realizes code witness := Finite.table? code.val () = some witness

/-- Request a sampler whose law, the measure its table names, is the kernel at
the one input. -/
@[implicit_reducible] def samplerRequest {result : Ty} (resultType : FirstOrder result) :
    Request (Kernel (Space.discrete Unit) resultType.space) :=
  request (exactDraw result) fun kernel witness =>
    kernel () = Finite.embedTable resultType witness

/-- Runnable code for a closed program's normalized law. -/
abbrev SamplerAnswer {grade : Grade} {result : Ty} (source : Code [] grade result)
    (resultType : FirstOrder result := by first_order) :=
  Answer (churchLawSubject [] .prob result)
    ((samplerRequest resultType).pullback (closedView resultType)) (normalizeCode source)

/-- A chain cut at the running totals of a normalized table's positive rows
represents the normalized table: the evaluator's table of its code matches the
rows, up to the denotation of each weight. -/
@[trust_claim] theorem witness_normalized {result : Ty} (resultType : FirstOrder result)
    {table normalized : Finite.Table (result.denote Finite.base)}
    (found : table.normalize? = some normalized)
    {head : result.denote Finite.base × Finite.NNTerm}
    {rest : List (result.denote Finite.base × Finite.NNTerm)}
    (kept : positiveRows? normalized.weights = some (head :: rest))
    (chain : CutChain Finite.NNTerm.zero head rest)
    {witness : Finite.Table (result.denote Finite.base)}
    (actual : (Finite.table? (Code.bind Uniform (Code.ret (Finite.chain
      (chain.steps.map fun step => (step.value, step.threshold)) chain.lastCode))) () :
        Option _) = some witness) :
    Finite.embedTable resultType normalized = Finite.embedTable resultType witness := by
  have zeroDenote : Finite.NNTerm.zero.val.denote = Dedekind.zero := by
    show (Finite.Term.rat 0).denote = _
    rw [Finite.Term.denote_rat, Dedekind.ofRat_zero]
  have total : Dedekind.add Finite.NNTerm.zero.val.denote
      (Finite.Table.mk (head :: rest)).total.val.denote = Dedekind.one := by
    rw [zeroDenote, Dedekind.zero_add, positiveRows?_total kept]
    exact total_normalize? found
  have decoded := (Finite.table?_chainCode _ chain.lastCode () chain.lastCode_reads).symm.trans
    actual
  have rows := Finite.chain_table closedRead rfl chain.steps chain.lastCode chain.lastValue
    chain.lastCode_reads (Finite.uniformValueTable?_of_leafValue _ chain.lastCode_leaf) (.rat 0)
    (chain.ascending (positiveRows?_positive kept) total) decoded
  rw [show (Finite.Term.rat 0).denote = Finite.NNTerm.zero.val.denote from rfl,
    chain.widths total] at rows
  have matched := RowsMatch.toMeasure_map resultType.space (Finite.embed resultType) rows
  have dropped := positiveRows?_toMeasure_map resultType.space (Finite.embed resultType) kept
  exact (dropped.symm.trans matched.symm)

/-- The law of a chain cut at the running totals of a normalized table's
positive rows is the normalized kernel. -/
@[trust_claim] theorem sampled {grade : Grade} {result : Ty} {resultType : FirstOrder result}
    {source : Code [] grade result} {table : ExactTable source}
    (interpretation : Interpretation FirstOrderContext.nil resultType (normalizeCode source))
    {normalized : Finite.Table (result.denote Finite.base)}
    (found : table.val.normalize? = some normalized)
    {head : result.denote Finite.base × Finite.NNTerm}
    {rest : List (result.denote Finite.base × Finite.NNTerm)}
    (kept : positiveRows? normalized.weights = some (head :: rest))
    (chain : CutChain Finite.NNTerm.zero head rest)
    {witness : Finite.Table (result.denote Finite.base)}
    (actual : (Finite.table? (Code.bind Uniform (Code.ret (Finite.chain
      (chain.steps.map fun step => (step.value, step.threshold)) chain.lastCode))) () :
        Option _) = some witness) :
    ⟦interpretation⟧ () = Finite.embedTable resultType witness :=
  (Finite.sound interpretation (normalizeCode_out table.property found)).trans
    (witness_normalized resultType found kept chain actual)

/-- The code that cuts one Uniform draw along a chain. -/
def CutChain.code {result : Ty} {sum : Finite.NNTerm}
    {head : result.denote Finite.base × Finite.NNTerm}
    {rest : List (result.denote Finite.base × Finite.NNTerm)}
    (chain : CutChain sum head rest) : ⊢ Prob result :=
  Code.bind Uniform (Code.ret (Finite.chain
    (chain.steps.map fun step => (step.value, step.threshold)) chain.lastCode))

/-- A checked inverse-CDF decoder for a normalized table: the chain cut at the
running totals of its positive rows, runnable, with the table the evaluator
computes for it. -/
structure CutDecoder {result : Ty} (normalized : Finite.Table (result.denote Finite.base)) where
  head : result.denote Finite.base × Finite.NNTerm
  rest : List (result.denote Finite.base × Finite.NNTerm)
  kept : positiveRows? normalized.weights = some (head :: rest)
  chain : CutChain Finite.NNTerm.zero head rest
  runnable : Ch.Runnable chain.code
  witness : Finite.Table (result.denote Finite.base)
  actual : (Finite.table? chain.code () : Option _) = some witness
  regular : ∀ step ∈ chain.steps, Finite.Term.Regular step.cut

/-- The cuts a decoder reads its draw at, in order. -/
def CutDecoder.thresholds {result : Ty} {normalized : Finite.Table (result.denote Finite.base)}
    (decoder : CutDecoder normalized) : List Finite.Term :=
  decoder.chain.steps.map (·.cut)

/-- A decoder's witness represents the normalized table it cuts. -/
@[trust_claim] theorem CutDecoder.embedTable_witness {result : Ty}
    {table normalized : Finite.Table (result.denote Finite.base)}
    (decoder : CutDecoder normalized) (found : table.normalize? = some normalized)
    (resultType : FirstOrder result) :
    Finite.embedTable resultType decoder.witness = Finite.embedTable resultType normalized :=
  (witness_normalized resultType found decoder.kept decoder.chain decoder.actual).symm

/-- The value a decoder gives the draw `sample`, a real in the unit interval. -/
noncomputable def CutDecoder.pick {result : Ty}
    {normalized : Finite.Table (result.denote Finite.base)} (decoder : CutDecoder normalized)
    (sample : Carrier) : result.denote Finite.base :=
  Finite.pick sample decoder.chain.steps decoder.chain.lastValue

/-- The decoder's law is its witness: a Uniform draw lands, through `pick`, in
a region with the mass the witness table gives it. -/
@[trust_claim] theorem CutDecoder.law {result : Ty} {normalized : Finite.Table (result.denote Finite.base)}
    (decoder : CutDecoder normalized) (resultType : FirstOrder result)
    {region : Set (result.denote Semantics.base)}
    (measurable : resultType.space.Measurable region) :
    uniform01 (fun sample => region (Finite.embed resultType (decoder.pick sample.val))) =
      Finite.embedTable resultType decoder.witness region := by
  have pure : Pure (Finite.chain (decoder.chain.steps.map fun step => (step.value, step.threshold))
      decoder.chain.lastCode) := (Bool.and_eq_true_iff.mp decoder.runnable).2
  have defined := (Finite.table?_chainCode _ decoder.chain.lastCode ()
    decoder.chain.lastCode_reads).symm.trans decoder.actual
  have evaluated : (fun sample : UnitInterval =>
      region (Finite.embed resultType (decoder.pick sample.val))) = fun sample =>
      region ((Finite.chain (decoder.chain.steps.map fun step => (step.value, step.threshold))
        decoder.chain.lastCode).eval Semantics.base pure
          (sample, Finite.embedEnv FirstOrderContext.nil ())) := by
    funext sample
    rw [Finite.chain_eval FirstOrderContext.nil resultType () decoder.chain.steps
      decoder.chain.lastCode decoder.chain.lastCode_reads pure sample]
    rfl
  have zeroLe : Dedekind.le Dedekind.zero (Finite.Term.rat 0).denote := by
    rw [Finite.Term.denote_rat, Dedekind.ofRat_zero]
    exact Dedekind.le_refl _
  have oneLe : Dedekind.le (Finite.Term.rat 1).denote Dedekind.one := by
    rw [Finite.Term.denote_rat, Dedekind.ofRat_one]
    exact Dedekind.le_refl _
  rw [evaluated, Finite.uniform01_band_whole,
    ← Finite.uniformValueTable?_mass FirstOrderContext.nil resultType () region measurable _ pure
      (.rat 0) (.rat 1) zeroLe oneLe defined]
  rfl

/-- Draw from a decoder, the draw read by `prefixes` at each precision. The
draw refuses when a comparison with a cut does not decide within `fuel`
precisions. -/
def CutDecoder.draw {result : Ty} {normalized : Finite.Table (result.denote Finite.base)}
    (decoder : CutDecoder normalized) (prefixes : Nat → Int) (fuel : Nat) :
    Option (result.denote Finite.base) :=
  Finite.drawSteps prefixes fuel decoder.chain.steps decoder.chain.lastValue

/-- A draw that answers gives the value the decoder's code gives the draw. -/
@[trust_claim] theorem CutDecoder.draw_sound {result : Ty}
    {normalized : Finite.Table (result.denote Finite.base)} (decoder : CutDecoder normalized)
    {prefixes : Nat → Int} {sample : Carrier} (reads : Finite.Term.Reads sample prefixes)
    {fuel : Nat} {value : result.denote Finite.base}
    (drawn : decoder.draw prefixes fuel = some value) : value = decoder.pick sample :=
  Finite.drawSteps_sound reads fuel _ _ drawn

/-- A draw at none of the cuts answers within some fuel. -/
@[trust_claim] theorem CutDecoder.draw_answers {result : Ty}
    {normalized : Finite.Table (result.denote Finite.base)} (decoder : CutDecoder normalized)
    {prefixes : Nat → Int} {sample : Carrier} (reads : Finite.Term.Reads sample prefixes)
    (apart : ∀ cut ∈ decoder.thresholds, sample ≠ cut.denote) :
    ∃ fuel, decoder.draw prefixes fuel = some (decoder.pick sample) :=
  Finite.drawSteps_answers reads _ _ decoder.regular fun step member =>
    apart step.cut (List.mem_map.mpr ⟨step, member, rfl⟩)

/-- The draws at a cut have uniform mass zero. -/
@[trust_claim] theorem cuts_null : (cuts : List Finite.Term) →
    uniform01.NullSet fun draw : UnitInterval => ∃ cut ∈ cuts, draw.val = cut.denote
  | [] => uniform01.null_empty.mono fun _ ⟨_, member, _⟩ => nomatch member
  | cut :: rest => by
      apply (Measure.NullSet.union (Finite.level_null cut.denote) (cuts_null rest)).mono
      intro draw ⟨other, member, level⟩
      rcases List.mem_cons.mp member with same | later
      · subst same
        exact .inl level
      · exact .inr ⟨other, later, level⟩

/-- A sampler: the decoder of the source's normalized table, and the answer
whose exhibit is that decoder's code. -/
structure Sample {grade : Grade} {result : Ty} (source : Code [] grade result)
    (resultType : FirstOrder result := by first_order) where
  normalized : Finite.Table (result.denote Finite.base)
  decoder : CutDecoder normalized
  answer : SamplerAnswer source resultType
  delivers : answer.exhibit.val = decoder.chain.code

/-- The cuts the sampler reads its draw at, in order. -/
def Sample.thresholds {grade : Grade} {result : Ty} {source : Code [] grade result}
    {resultType : FirstOrder result} (sample : Sample source resultType) : List Finite.Term :=
  sample.decoder.thresholds

/-- The sampler's law is the normalized source's kernel: a Uniform draw lands,
through the decoder's `pick`, in each region with the kernel's mass. -/
@[trust_claim] theorem Sample.law {grade : Grade} {result : Ty} {source : Code [] grade result}
    {resultType : FirstOrder result} (sample : Sample source resultType)
    {region : Set (result.denote Semantics.base)}
    (measurable : resultType.space.Measurable region) :
    uniform01 (fun draw => region (Finite.embed resultType (sample.decoder.pick draw.val))) =
      closedView resultType sample.answer.target () region := by
  have realized : (Finite.table? sample.decoder.chain.code () : Option _) =
      some sample.answer.witness := sample.delivers ▸ sample.answer.realization
  have same : sample.decoder.witness = sample.answer.witness :=
    Option.some.inj (sample.decoder.actual.symm.trans realized)
  rw [sample.decoder.law resultType measurable, same]
  exact (congrArg (fun kernel : Measure resultType.space => kernel region)
    sample.answer.satisfaction).symm

/-- Draw from the sampler, the draw read by `prefixes`, within `fuel`
precisions. -/
def Sample.draw {grade : Grade} {result : Ty} {source : Code [] grade result}
    {resultType : FirstOrder result} (sample : Sample source resultType) (prefixes : Nat → Int)
    (fuel : Nat) : Option (result.denote Finite.base) :=
  sample.decoder.draw prefixes fuel

/-- The sampler's draw has the normalized source's law. For `u ~ uniform01`
read through its dyadic prefixes:
- the draws at a cut have mass zero;
- every other draw answers within some fuel, with the decoder's value at `u`;
- every answer is that value;
- and that value lands in each region with the normalized kernel's mass. -/
@[trust_claim] theorem Sample.draw_law {grade : Grade} {result : Ty} {source : Code [] grade result}
    {resultType : FirstOrder result} (sample : Sample source resultType) :
    uniform01.NullSet (fun draw : UnitInterval =>
        ∃ cut ∈ sample.thresholds, draw.val = cut.denote) ∧
      (∀ (draw : UnitInterval) (prefixes : Nat → Int), Finite.Term.Reads draw.val prefixes →
        (∀ cut ∈ sample.thresholds, draw.val ≠ cut.denote) →
        ∃ fuel, sample.draw prefixes fuel = some (sample.decoder.pick draw.val)) ∧
      (∀ (draw : UnitInterval) (prefixes : Nat → Int), Finite.Term.Reads draw.val prefixes →
        ∀ fuel value, sample.draw prefixes fuel = some value →
          value = sample.decoder.pick draw.val) ∧
      (∀ region : Set (result.denote Semantics.base), resultType.space.Measurable region →
        uniform01 (fun draw => region (Finite.embed resultType (sample.decoder.pick draw.val))) =
          closedView resultType sample.answer.target () region) :=
  ⟨cuts_null _,
    fun _ _ reads apart => sample.decoder.draw_answers reads apart,
    fun _ _ reads _ _ drawn => sample.decoder.draw_sound reads drawn,
    fun _ measurable => sample.law measurable⟩

/-- The integer the first `count` bits spell, most significant first: the
prefix `⌊2^count u⌋` of the draw `u` whose binary digits the bits are. -/
def prefixOf (bits : Array Bool) (count : Nat) : Int :=
  (bits.toList.take count).foldl (fun spelled bit => 2 * spelled + if bit then 1 else 0) 0

/-- Draw from the sampler with fair bits from the generator, read on demand:
the draw is tried at 8 bits, then at twice as many each time a comparison is
undecided, up to `limit` bits. That fair bits make a Uniform draw is the
generator's contract, not a theorem here. -/
def Sample.drawIO {grade : Grade} {result : Ty} {source : Code [] grade result}
    {resultType : FirstOrder result} (sample : Sample source resultType)
    (limit : Nat := 1024) : IO (result.denote Finite.base) := do
  let mut bits : Array Bool := #[]
  let mut target := 8
  for _ in [0:limit] do
    while bits.size < target do
      bits := bits.push ((← IO.rand 0 1) == 1)
    if let some value := sample.draw (prefixOf bits) bits.size then
      return value
    if target ≥ limit then
      break
    target := min limit (2 * target)
  throw (IO.userError s!"the draw did not separate from a cut within {limit} bits")

/-- Build and check the decoder of a normalized table: drop the rows decided
zero, and cut one Uniform draw at the running totals. -/
@[trust_claim] def cutDecoder? {result : Ty} (data : Data result)
    (normalized : Finite.Table (result.denote Finite.base)) :
    Except String (CutDecoder normalized) :=
  match kept : positiveRows? normalized.weights with
  | none => .error "the evaluator does not decide whether a weight of the table is zero"
  | some [] => .error "the sampler needs a row of positive weight"
  | some (head :: rest) =>
      match cutChain? data Finite.NNTerm.zero head rest with
      | .error message => .error message
      | .ok chain =>
          if runnable : Ch.Runnable chain.code then
            match actual : (Finite.table? chain.code () : Option _) with
            | none => .error "the evaluator refuses the generated sampler"
            | some witness =>
                if checked : chain.steps.all (fun step => Finite.Term.regular? step.cut) then
                  .ok { head, rest, kept, chain, runnable, witness, actual,
                        regular := fun step member => Finite.Term.regular?_sound _
                          (List.all_eq_true.mp checked step member) }
                else
                  .error "a cut of the sampler has an enclosure at the evaluator's precision \
                    that does not keep a divisor, a clamped value, or a log or sqrt argument \
                    apart from zero, so its draws need not terminate"
          else
            .error "the generated sampler leaves the runnable fragment"

/-- Normalize a closed program's exact table and decode it. -/
@[trust_claim] def decodeExact {grade : Grade} {result : Ty} (data : Data result)
    {source : Code [] grade result} (table : ExactTable source) :
    Except String (Σ' normalized, table.val.normalize? = some normalized ×'
      CutDecoder normalized) :=
  match table.val.normalize? with
  | none => .error "the sampler needs a total the evaluator decides positive"
  | some normalized => do
      let decoder ← cutDecoder? data normalized
      return ⟨normalized, rfl, decoder⟩

/-- Sample a closed program from its exact table. The evaluator's table of the
delivered code matches the normalized table row for row, up to the denotation
of each weight, so its law is the normalized kernel. -/
@[trust_claim] def sampleExactTable {grade : Grade} {result : Ty} (data : Data result)
    (resultType : FirstOrder result) (source : Code [] grade result)
    (buildable : Semantics.Buildable source) (table : ExactTable source) :
    Except String (Sample source resultType) := do
  let ⟨normalized, found, decoder⟩ ← decodeExact data table
  return {
    normalized
    decoder
    delivers := rfl
    answer := {
      exhibit := ⟨decoder.chain.code, decoder.runnable⟩
      ledger := .nil
      holds := (normalizeCode_interpreted resultType buildable table.property
          (Finite.Table.normalize?_spec found).1).elim fun interpretation =>
        Continuous.law_holds_of interpretation ⟨decoder.witness, by
            show ⟦interpretation⟧ () = _
            exact sampled interpretation found decoder.kept decoder.chain decoder.actual,
          decoder.actual⟩ } }

/-- Derive a closed program's sampler from the term evaluator's table. -/
@[trust_claim] def deriveSample {grade : Grade} {result : Ty} (data : Data result)
    (source : Code [] grade result) (resultType : FirstOrder result := by first_order)
    (buildable : Semantics.Buildable source := by rfl) :
    Except String (Sample source resultType) := do
  let table ← reflectExact source
  sampleExactTable data resultType source buildable table

end RePPL.Ag
