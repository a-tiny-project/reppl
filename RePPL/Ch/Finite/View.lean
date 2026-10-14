import RePPL.Ch.Finite.Read
import RePPL.Ch.Finite.Sound
import Trust.Claim

/-! # The rational view of the evaluator

A table whose weights are all rational literals is a rational table read as
terms. Where a program's table is one, `rationalTable?` reads it back as the
`FiniteMeasure` it is, and `RationalOut` states that the evaluator returns a
given rational table read as terms. Answers that compute with rational
weights, such as an exact mass, a density or a decoder's thresholds, read this
view of the one evaluator over reals.

Each constructor rule below is the corresponding rule of `Out` at a rational
table: the term operations fold rational literals exactly as `FiniteMeasure`
computes them, so a rational table read as terms stays one.
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite

open RePPL.Ch.Semantics
open Problib.Measure Problib.Probability

/-! ### Rational weights read as terms -/

namespace NNTerm

theorem add_ofNNRat (left right : NNRat) :
    add (ofNNRat left) (ofNNRat right) = ofNNRat (left + right) := rfl

theorem mul_ofNNRat (left right : NNRat) :
    mul (ofNNRat left) (ofNNRat right) = ofNNRat (left * right) := rfl

theorem positive?_ofNNRat {value : NNRat} (nonzero : value ≠ 0) :
    (ofNNRat value).positive? = some true := by
  show some (decide (0 < value.val)) = some true
  rw [decide_eq_true (Rat.lt_of_le_of_ne value.nonnegative
    (fun zero => NNRat.val_ne_zero_of_ne_zero nonzero zero.symm))]

theorem div_ofNNRat (value : NNRat) {divisor : NNRat} (nonzero : divisor ≠ 0) :
    div (ofNNRat value) (ofNNRat divisor) =
      ofNNRat (NNRat.inverse divisor nonzero * value) := by
  apply Subtype.ext
  show Term.rat (value.val / divisor.val) = Term.rat (divisor.val⁻¹ * value.val)
  rw [Rat.div_def, Rat.mul_comm]

end NNTerm

namespace Table

variable {α β : Type}

theorem ofFinite_dirac (value : α) :
    ofFinite (FiniteMeasure.dirac value) = dirac value := rfl

theorem ofFinite_add (left right : FiniteMeasure α) :
    ofFinite (left + right) = ofFinite left + ofFinite right := by
  show Table.mk ((left.weights ++ right.weights).map _) =
    Table.mk ((left.weights.map _) ++ (right.weights.map _))
  rw [List.map_append]

private theorem scale_cons (factor : NNRat) (value : α) (weight : NNRat)
    (rest : List (α × NNRat)) :
    FiniteMeasure.scale factor ⟨(value, weight) :: rest⟩ =
      ⟨(value, factor * weight) :: (FiniteMeasure.scale factor ⟨rest⟩).weights⟩ := rfl

private theorem bind_cons (kernel : α → FiniteMeasure β) (value : α) (weight : NNRat)
    (rest : List (α × NNRat)) :
    FiniteMeasure.bind ⟨(value, weight) :: rest⟩ kernel =
      ⟨(FiniteMeasure.scale weight (kernel value)).weights ++
        (FiniteMeasure.bind ⟨rest⟩ kernel).weights⟩ := rfl

private theorem total_cons (value : α) (weight : NNRat) (rest : List (α × NNRat)) :
    FiniteMeasure.total ⟨(value, weight) :: rest⟩ = weight + FiniteMeasure.total ⟨rest⟩ := rfl

theorem ofFinite_scale (factor : NNRat) (measure : FiniteMeasure α) :
    ofFinite (measure.scale factor) = (ofFinite measure).scale (NNTerm.ofNNRat factor) := by
  cases measure with
  | mk rows =>
    induction rows with
    | nil => rfl
    | cons row rest induction =>
      obtain ⟨value, weight⟩ := row
      rw [scale_cons]
      have tail := congrArg Table.weights induction
      exact congrArg (fun rows => Table.mk ((value, NNTerm.ofNNRat (factor * weight)) :: rows)) tail

@[trust_claim] theorem ofFinite_bind (measure : FiniteMeasure α) (kernel : α → FiniteMeasure β) :
    (ofFinite measure).bind (fun value => ofFinite (kernel value)) =
      ofFinite (measure.bind kernel) := by
  cases measure with
  | mk rows =>
    induction rows with
    | nil => rfl
    | cons row rest induction =>
      obtain ⟨value, weight⟩ := row
      rw [bind_cons]
      have tail := congrArg Table.weights induction
      show Table.mk (((ofFinite (kernel value)).scale (NNTerm.ofNNRat weight)).weights ++
          (Table.bind (ofFinite ⟨rest⟩) fun value => ofFinite (kernel value)).weights) = _
      rw [tail, ← ofFinite_scale]
      show Table.mk (List.map _ _ ++ List.map _ _) = Table.mk (List.map _ (_ ++ _))
      rw [List.map_append]

theorem total_ofFinite (measure : FiniteMeasure α) :
    (ofFinite measure).total = NNTerm.ofNNRat measure.total := by
  cases measure with
  | mk rows =>
    induction rows with
    | nil => rfl
    | cons row rest induction =>
      obtain ⟨value, weight⟩ := row
      rw [total_cons]
      show NNTerm.add (NNTerm.ofNNRat weight) (ofFinite ⟨rest⟩).total = _
      rw [induction]
      rfl

theorem divide_ofFinite (measure : FiniteMeasure α) {divisor : NNRat} (nonzero : divisor ≠ 0) :
    (ofFinite measure).divide (NNTerm.ofNNRat divisor) =
      ofFinite (measure.scale (NNRat.inverse divisor nonzero)) := by
  rw [ofFinite_scale]
  cases measure with
  | mk rows =>
    show Table.mk ((rows.map _).map _) = Table.mk ((rows.map _).map _)
    rw [List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro entry _
    show (entry.1, NNTerm.div (NNTerm.ofNNRat entry.2) (NNTerm.ofNNRat divisor)) =
      (entry.1, NNTerm.mul (NNTerm.ofNNRat _) (NNTerm.ofNNRat entry.2))
    rw [NNTerm.div_ofNNRat entry.2 nonzero, NNTerm.mul_ofNNRat]

@[trust_claim] theorem normalize?_ofFinite (measure : FiniteMeasure α) (nonzero : measure.total ≠ 0) :
    (ofFinite measure).normalize? =
      some (ofFinite (FinitePMF.normalize measure nonzero).measure) := by
  unfold normalize?
  rw [total_ofFinite, NNTerm.positive?_ofNNRat nonzero]
  exact congrArg some (divide_ofFinite measure nonzero)

end Table

/-! ### The view -/

/-- The evaluator's table read as the rational table it is, where every weight
is a rational literal. -/
def rationalTable? {context : Ctx} {grade : Grade} {result : Ty}
    (code : Code context grade result) (environment : Env base context) :
    Option (FiniteMeasure (result.denote base)) :=
  (table? code environment : Option (Table _)).bind Table.rational?

/-- The evaluator returns the rational table read as terms. -/
def RationalOut {context : Ctx} {grade : Grade} {result : Ty}
    (code : Code context grade result) (environment : Env base context)
    (measure : FiniteMeasure (result.denote base)) : Prop :=
  Out code environment (Table.ofFinite measure)

theorem RationalOut.of_rationalTable? {context : Ctx} {grade : Grade} {result : Ty}
    {code : Code context grade result} {environment : Env base context}
    {measure : FiniteMeasure (result.denote base)}
    (found : rationalTable? code environment = some measure) :
    RationalOut code environment measure := by
  unfold rationalTable? at found
  cases table : (table? code environment : Option (Table _)) with
  | none => rw [table] at found; cases found
  | some computed =>
    rw [table] at found
    rw [RationalOut, Out, table, Table.rational?_spec found]

theorem RationalOut.rationalTable? {context : Ctx} {grade : Grade} {result : Ty}
    {code : Code context grade result} {environment : Env base context}
    {measure : FiniteMeasure (result.denote base)}
    (out : RationalOut code environment measure) :
    Finite.rationalTable? code environment = some measure := by
  unfold Finite.rationalTable?
  rw [show (table? code environment : Option (Table _)) = some (Table.ofFinite measure) from out]
  exact Table.rational?_ofFinite measure

@[trust_claim] theorem RationalOut.functional {context : Ctx} {grade : Grade} {result : Ty}
    {code : Code context grade result} {environment : Env base context}
    {left right : FiniteMeasure (result.denote base)}
    (leftOut : RationalOut code environment left)
    (rightOut : RationalOut code environment right) : left = right :=
  Option.some.inj (leftOut.rationalTable?.symm.trans rightOut.rationalTable?)

/-- The measure a rational table represents. -/
noncomputable def embedMeasure {ty : Ty} (evidence : FirstOrder ty)
    (measure : FiniteMeasure (ty.denote base)) : Measure evidence.space :=
  (measure.map (embed evidence)).toMeasure evidence.space

@[trust_claim] theorem embedMeasure_apply {ty : Ty} (evidence : FirstOrder ty)
    (measure : FiniteMeasure (ty.denote base)) {region : Set (ty.denote Semantics.base)}
    (measurable : evidence.space.Measurable region) :
    embedMeasure evidence measure region =
      (measure.integral fun value => regionWeight region (embed evidence value)).toENNReal := by
  rw [embedMeasure, ← embedTable_ofFinite]
  exact embedTable_ofFinite_apply evidence measure measurable

/-- A normalized rational table represents the normalization of the measure
the table represents. Pushing a table forward keeps its total, so the two
normalizing constants are one number. -/
@[trust_claim] theorem embedMeasure_normalize {ty : Ty} (evidence : FirstOrder ty)
    (measure : FiniteMeasure (ty.denote base)) (nonzero : measure.total ≠ 0) :
    embedMeasure evidence (FinitePMF.normalize measure nonzero).measure =
      Measure.normalize (embedMeasure evidence measure)
        ((measure.map (embed evidence)).toMeasure_isNormalizable evidence.space
          (by rw [FiniteMeasure.total_map]; exact nonzero)) :=
  FiniteMeasure.toMeasure_normalize_map evidence.space measure (embed evidence) nonzero

/-- The evaluator is sound at a rational table. -/
@[trust_claim] theorem rationalSound {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {code : Code context grade ty} (interpretation : Interpretation environment result code)
    {exact : Env base context} {measure : FiniteMeasure (ty.denote base)}
    (out : RationalOut code exact measure) :
    ⟦interpretation⟧ (embedEnv environment exact) = embedMeasure result measure :=
  (sound interpretation out).trans (embedTable_ofFinite result measure)

/-- A rational table of nonzero total mass has a normalizable kernel. -/
@[trust_claim] theorem rationalNormalizable {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {code : Code context grade ty} (interpretation : Interpretation environment result code)
    {exact : Env base context} {measure : FiniteMeasure (ty.denote base)}
    (out : RationalOut code exact measure) (nonzero : measure.total ≠ 0) :
    Measure.IsNormalizable (⟦interpretation⟧ (embedEnv environment exact)) :=
  normalizable interpretation out (by
    rw [Table.total_ofFinite]
    exact (NNTerm.positive?_sound (NNTerm.positive?_ofNNRat nonzero)).mp rfl)

/-! ### Products and sums of rational tables -/

/-- The independent product of one rational table per coordinate of an
extent. -/
def finProductMeasure {α : Type} (extent : Nat) (family : Fin extent → FiniteMeasure α) :
    FiniteMeasure (Fin extent → α) :=
  Shape.finProduct FiniteMeasure.dirac FiniteMeasure.bind extent family

/-- The independent product of one rational table per index of a shape. -/
def productMeasure {α : Type} (shape : Shape)
    (family : Shape.Index shape → FiniteMeasure α) :
    FiniteMeasure (Shape.Index shape → α) :=
  Shape.product FiniteMeasure.dirac FiniteMeasure.bind shape family

theorem finProductMeasure_zero {α : Type} (family : Fin 0 → FiniteMeasure α) :
    finProductMeasure 0 family = FiniteMeasure.dirac fun coordinate => coordinate.elim0 :=
  rfl

theorem finProductMeasure_succ {α : Type} (extent : Nat)
    (family : Fin (extent + 1) → FiniteMeasure α) :
    finProductMeasure (extent + 1) family =
      (family 0).bind fun head =>
        (finProductMeasure extent fun coordinate => family coordinate.succ).bind fun tail =>
          FiniteMeasure.dirac (Fin.cases (motive := fun _ => α) head tail) :=
  rfl

theorem productMeasure_nil {α : Type} (family : Shape.Index [] → FiniteMeasure α) :
    productMeasure [] family =
      (family ()).bind fun value => FiniteMeasure.dirac fun _ => value :=
  rfl

theorem productMeasure_cons {α : Type} (extent : Nat) (rest : Shape)
    (family : Shape.Index (extent :: rest) → FiniteMeasure α) :
    productMeasure (extent :: rest) family =
      (finProductMeasure extent fun coordinate =>
          productMeasure rest fun index => family (coordinate, index)).bind
        fun table => FiniteMeasure.dirac fun index => table index.1 index.2 :=
  rfl

/-- A product whose factors are pointwise a mapped source is the mapped
product. -/
theorem finProductMeasure_mapped {α β : Type} (function : α → β) :
    (extent : Nat) → (source : Fin extent → FiniteMeasure α) →
      (target : Fin extent → FiniteMeasure β) →
      (∀ coordinate, target coordinate ≈ₘ (source coordinate).map function) →
      finProductMeasure extent target ≈ₘ
        (finProductMeasure extent source).map fun table coordinate => function (table coordinate)
  | 0, source, target, _ => by
      rw [finProductMeasure_zero, finProductMeasure_zero,
        show ((FiniteMeasure.dirac fun coordinate : Fin 0 => coordinate.elim0).map
            fun table coordinate => function (table coordinate)) =
          FiniteMeasure.dirac (fun coordinate : Fin 0 => coordinate.elim0) from
          congrArg FiniteMeasure.dirac (funext fun coordinate => coordinate.elim0)]
      exact FiniteMeasure.Equivalent.refl _
  | extent + 1, source, target, rows => by
      rw [finProductMeasure_succ, finProductMeasure_succ]
      rw [FiniteMeasure.map_bind_eq]
      refine FiniteMeasure.Equivalent.bind_mapped_source function (rows 0) fun head => ?_
      rw [FiniteMeasure.map_bind_eq]
      refine FiniteMeasure.Equivalent.bind_mapped_source
        (fun table coordinate => function (table coordinate))
        (finProductMeasure_mapped function extent (fun coordinate => source coordinate.succ)
          (fun coordinate => target coordinate.succ) fun coordinate => rows coordinate.succ)
        fun tail => ?_
      rw [show (FiniteMeasure.dirac (Fin.cases (motive := fun _ => β) (function head)
            fun coordinate => function (tail coordinate))) =
          (FiniteMeasure.dirac fun coordinate =>
            function (Fin.cases (motive := fun _ => α) head tail coordinate)) from
          congrArg FiniteMeasure.dirac (funext fun coordinate => by
            cases coordinate using Fin.cases <;> rfl)]
      exact FiniteMeasure.Equivalent.refl _

/-- The shape product reads its factors through a pointwise map, as the
extent product does. -/
@[trust_claim] theorem productMeasure_mapped {α β : Type} (function : α → β) :
    (shape : Shape) → (source : Shape.Index shape → FiniteMeasure α) →
      (target : Shape.Index shape → FiniteMeasure β) →
      (∀ index, target index ≈ₘ (source index).map function) →
      productMeasure shape target ≈ₘ
        (productMeasure shape source).map fun table index => function (table index)
  | [], source, target, rows => by
      rw [productMeasure_nil, productMeasure_nil]
      rw [FiniteMeasure.map_bind_eq]
      exact FiniteMeasure.Equivalent.bind_mapped_source function (rows ())
        fun _ => FiniteMeasure.Equivalent.refl _
  | extent :: rest, source, target, rows => by
      rw [productMeasure_cons, productMeasure_cons]
      rw [FiniteMeasure.map_bind_eq]
      exact FiniteMeasure.Equivalent.bind_mapped_source
        (fun table coordinate index => function (table coordinate index))
        (finProductMeasure_mapped (fun row index => function (row index)) extent
          (fun coordinate => productMeasure rest fun index => source (coordinate, index))
          (fun coordinate => productMeasure rest fun index => target (coordinate, index))
          fun coordinate => productMeasure_mapped function rest
            (fun index => source (coordinate, index)) (fun index => target (coordinate, index))
            fun index => rows (coordinate, index))
        fun _ => FiniteMeasure.Equivalent.refl _

/-- The sum of one rational table per listed value. A one-element list is the
body's own table, with no empty table appended. -/
def superposeMeasure {α β : Type} (family : β → FiniteMeasure α) :
    List β → FiniteMeasure α
  | [] => 0
  | [value] => family value
  | value :: rest => family value + superposeMeasure family rest

/-- The term product of rational tables is the rational product read as
terms. -/
@[trust_claim] theorem Table.ofFinite_product {α : Type} (shape : Shape)
    (family : Shape.Index shape → FiniteMeasure α) :
    productTable shape (fun index => Table.ofFinite (family index)) =
      Table.ofFinite (productMeasure shape family) :=
  (Shape.product_map (effect := FiniteMeasure) (other := Table) Table.ofFinite
    (fun value => Table.ofFinite_dirac value)
    (fun source body => (Table.ofFinite_bind source body).symm)
    shape family).symm

/-- The term sum of rational tables is the rational sum read as terms. -/
@[trust_claim] theorem Table.ofFinite_superpose {α β : Type} (family : β → FiniteMeasure α) :
    (values : List β) →
      superposeTable (fun value => Table.ofFinite (family value)) values =
        Table.ofFinite (superposeMeasure family values)
  | [] => rfl
  | [_] => rfl
  | value :: next :: rest => by
      show Table.ofFinite (family value) +
          superposeTable (fun value => Table.ofFinite (family value)) (next :: rest) =
        Table.ofFinite (family value + superposeMeasure family (next :: rest))
      rw [Table.ofFinite_add, Table.ofFinite_superpose family (next :: rest)]

/-! ### Constructor rules -/

namespace RationalOut

variable {context : Ctx}

theorem ret {result : Ty} (value : context ⊢ result) (pure : Pure value)
    (environment : Env base context) (accepted : accepts value pure environment = true) :
    RationalOut (Code.ret value) environment
      (FiniteMeasure.dirac (value.eval base pure environment)) :=
  Out.ret value pure environment accepted

theorem uniform_threshold (literal : IntervalLiteral) (environment : Env base context) :
    RationalOut (Code.flip literal) environment (thresholdMeasure literal) :=
  table?_uniform_threshold literal environment

theorem lift {result : Ty} {body : context ⊢ Prob result} {environment : Env base context}
    {measure : FiniteMeasure (result.denote base)} (out : RationalOut body environment measure) :
    RationalOut (Code.lift body) environment measure :=
  out

theorem bind_rows {first result : Ty} {left right : Grade} {source : Code context left first}
    {continuation : Code (first :: context) right result} {environment : Env base context}
    {sourceMeasure : FiniteMeasure (first.denote base)}
    {kernel : first.denote base → FiniteMeasure (result.denote base)}
    (sourceOut : RationalOut source environment sourceMeasure)
    (continuationOut : ∀ row ∈ sourceMeasure.weights,
      RationalOut continuation (row.1, environment) (kernel row.1)) :
    RationalOut (Code.bind source continuation) environment (sourceMeasure.bind kernel) := by
  unfold RationalOut
  rw [← Table.ofFinite_bind]
  refine Out.bind_rows sourceOut fun row member => ?_
  obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp member
  exact continuationOut entry entryMember

theorem bind {first result : Ty} {left right : Grade} {source : Code context left first}
    {continuation : Code (first :: context) right result} {environment : Env base context}
    {sourceMeasure : FiniteMeasure (first.denote base)}
    {kernel : first.denote base → FiniteMeasure (result.denote base)}
    (sourceOut : RationalOut source environment sourceMeasure)
    (continuationOut : ∀ value, RationalOut continuation (value, environment) (kernel value)) :
    RationalOut (Code.bind source continuation) environment (sourceMeasure.bind kernel) :=
  bind_rows sourceOut fun row _ => continuationOut row.1

theorem score (weight : context ⊢ ℝ≥0) (pure : Pure weight) (environment : Env base context)
    (accepted : accepts weight pure environment = true) {value : NNRat}
    (evaluated : weight.eval base pure environment = NNTerm.ofNNRat value) :
    RationalOut (Code.score weight) environment
      (FiniteMeasure.scale value (FiniteMeasure.dirac ())) := by
  unfold RationalOut
  rw [Table.ofFinite_scale]
  have out := Out.score weight pure environment accepted
  rw [evaluated] at out
  exact out

theorem normalize {result : Ty} {body : context ⊢ Measure result}
    {environment : Env base context} {measure : FiniteMeasure (result.denote base)}
    (out : RationalOut body environment measure) (nonzero : measure.total ≠ 0) :
    RationalOut (Code.normalize body) environment
      (FinitePMF.normalize measure nonzero).measure :=
  Out.normalize out (Table.normalize?_ofFinite measure nonzero)

theorem sumCases {left right result : Ty} {grade : Grade}
    {scrutinee : context ⊢ left ⊕ right}
    {onLeft : Code (left :: context) grade result}
    {onRight : Code (right :: context) grade result}
    {environment : Env base context}
    {leftMeasure : left.denote base → FiniteMeasure (result.denote base)}
    {rightMeasure : right.denote base → FiniteMeasure (result.denote base)}
    (pure : Pure scrutinee) (accepted : accepts scrutinee pure environment = true)
    (leftOut : ∀ value, RationalOut onLeft (value, environment) (leftMeasure value))
    (rightOut : ∀ value, RationalOut onRight (value, environment) (rightMeasure value)) :
    RationalOut (Code.sumCases scrutinee onLeft onRight) environment
      (Sum.elim leftMeasure rightMeasure (scrutinee.eval base pure environment)) := by
  have out := Out.sumCases (leftTable := fun value => Table.ofFinite (leftMeasure value))
    (rightTable := fun value => Table.ofFinite (rightMeasure value)) pure accepted leftOut rightOut
  unfold RationalOut
  cases selected : scrutinee.eval base pure environment with
  | inl value => rw [selected] at out; exact out
  | inr value => rw [selected] at out; exact out

theorem superpose_bool {result : Ty} {body : (context, 𝔹) ⊢ Measure result}
    {environment : Env base context} {onFalse onTrue : FiniteMeasure (result.denote base)}
    (falseOut : RationalOut body (false, environment) onFalse)
    (trueOut : RationalOut body (true, environment) onTrue) :
    RationalOut (Code.superpose .bool body) environment (onFalse + onTrue) := by
  unfold RationalOut
  rw [Table.ofFinite_add]
  exact Out.superpose_bool falseOut trueOut

@[trust_claim] theorem superpose_finite {index result : Ty} {countable : Countable index}
    {body : (context, index) ⊢ Measure result} {environment : Env base context}
    {values : List (index.denote base)}
    {kernel : index.denote base → FiniteMeasure (result.denote base)}
    (listed : enumerate countable = some values)
    (bodyOut : ∀ value ∈ values, RationalOut body (value, environment) (kernel value)) :
    RationalOut (Code.superpose countable body) environment (superposeMeasure kernel values) := by
  unfold RationalOut
  rw [← Table.ofFinite_superpose]
  exact Out.superpose_finite listed bodyOut

@[trust_claim] theorem vmap {shape : Shape} {argument result : Ty} {grade : Grade}
    {values : context ⊢ argument^shape} {body : Code (argument :: context) grade result}
    {environment : Env base context}
    {kernel : Shape.Index shape → FiniteMeasure (result.denote base)}
    (pure : Pure values) (accepted : accepts values pure environment = true)
    (bodyOut : ∀ index,
      RationalOut body (values.eval base pure environment index, environment) (kernel index)) :
    RationalOut (Code.vmap values body) environment (productMeasure shape kernel) := by
  unfold RationalOut
  rw [← Table.ofFinite_product]
  exact Out.vmap pure accepted bodyOut

end RationalOut

end RePPL.Ch.Finite
