import RePPL.Ch.Finite.Check
import RePPL.Distributions.Categorical.Code
import RePPL.Ch.Shape
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! # The finite output graph

`table?` computes the table of a finite program over exact real terms. It
carries sum cases, superposition over a finite index, vectorization, a bind
that needs its continuation only at the source's rows, a Uniform draw read by
comparisons against thresholds, and the categorical call, read whole. It reads a value only where the checker
accepts it (`accepts`), so every comparison a table depends on is a decided
fact about the reals, and it refuses wherever one is not.

A library call is exact here: `exp`, `log`, `sqrt` and `π` return the term
that names their value, so a table may weigh its rows by exponentials.
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite

open Problib.Probability

/-! ### Library calls -/

/-- The term a library call returns. -/
def RealFunction.term : RealFunction → Term → Term
  | .exp => Term.exponential
  | .log => Term.logarithm
  | .sqrt => Term.root
  | .pi => fun _ => Term.pi

/-! ### The categorical draw -/

/-- Every lane of a one-axis index at its weight, in enumeration order. -/
def laneRows (count : Nat) (weights : Shape.Index [count] → NNTerm) :
    Table (Shape.Index [count]) :=
  ⟨(Shape.enumerate [count]).map fun lane => (lane, weights lane)⟩

/-- The table of `Code.categorical` at evaluated weights: every lane at its
share `w_i / W` when `W.positive?` decides the total positive, and at the
reciprocal count `1 / count` when it decides the total is not positive, which
is the uniform law the primitive falls back to. A total whose sign
`positive?` does not decide refuses. -/
def categoricalTable? (count : Nat) (weights : Shape.Index [count] → NNTerm) :
    Option (Table (Shape.Index [count])) :=
  match (laneRows count weights).total.positive? with
  | some true => some ((laneRows count weights).divide (laneRows count weights).total)
  | some false => some (laneRows count fun _ => NNTerm.ofNNRat (Shape.reciprocalCount [count]))
  | none => none

/-- The table of a primitive application. The categorical draw has the table
of its weights' shares where the checker accepts the weights. A standalone
Uniform draw has none: the evaluator reads it only through thresholds at a
bind. -/
def primTable? {context : Ctx} : (primitive : Prim) → Args context primitive.parameters →
    Env base context → Option (Table (primitive.result.denote base))
  | .categorical count _ _, .argsCons weights .argsNil, environment =>
      if readable : Pure weights then
        if accepts weights readable environment then
          categoricalTable? count (weights.eval base readable environment)
        else
          none
      else
        none
  | .uniform, _, _ => none

/-! ### The categorical call -/

/-- The table of a categorical call at the weights the view recovers: the
primitive's table, under the primitive's reading of the weights. -/
def callRows {context : Ctx} {grade : Grade} {result : Ty} {phrase : Code context grade result}
    (call : Distributions.Categorical.Call phrase) (environment : Env base context) :
    Option (Table (result.denote base)) := by
  obtain ⟨count, _, weights, sameJudgment, _⟩ := call
  cases sameJudgment
  exact if readable : Pure weights then
      if accepts weights readable environment then
        categoricalTable? count (weights.eval base readable environment)
      else none
    else none

/-- The table of a phrase the call view reads. Any other phrase has none. -/
def categoricalCall? {context : Ctx} {grade : Grade} {result : Ty} (phrase : Code context grade result)
    (environment : Env base context) : Option (Table (result.denote base)) :=
  (Distributions.Categorical.call? phrase).bind fun call => callRows call environment

theorem categoricalCall?_of_miss {context : Ctx} {grade : Grade} {result : Ty}
    (phrase : Code context grade result) (environment : Env base context)
    (miss : Distributions.Categorical.call? phrase = none) :
    categoricalCall? phrase environment = none := by
  unfold categoricalCall?
  rw [miss]
  rfl

/-! ### Uniform threshold decoders -/

/-- Where on the unit interval a condition on the Uniform draw holds. The draw
fragment refines an interval only at such a split. -/
inductive HeadSplit where
  /-- The condition holds below the threshold and fails at or above it. -/
  | below (threshold : Term)
  /-- The condition fails below the threshold and holds above it. At the
  threshold itself it may do either: that point has no uniform mass. -/
  | above (threshold : Term)
  /-- The condition does not read the draw. -/
  | constant (holds : Bool)

/-- The split of `u · scale < bound`. A positive scale holds below
`bound / scale` and a negative one above it. A zero scale compares `0 < bound`,
so no division by zero is read. A scale or a bound whose sign is not decided
refuses. -/
def scaledSplit? (scale bound : Term) : Option HeadSplit := do
  if ← Term.lt? (.rat 0) scale then return .below (Term.quotient bound scale)
  if ← Term.lt? scale (.rat 0) then return .above (Term.quotient bound scale)
  return .constant (← Term.lt? (.rat 0) bound)

/-- The split of `bound < u · scale`, the mirror of `scaledSplit?`. -/
def reversedSplit? (scale bound : Term) : Option HeadSplit := do
  if ← Term.lt? (.rat 0) scale then return .above (Term.quotient bound scale)
  if ← Term.lt? scale (.rat 0) then return .below (Term.quotient bound scale)
  return .constant (← Term.lt? bound (.rat 0))

/-- The reader a decoder table uses for values that do not mention the draw. -/
abbrev DrawFreeReader (context : Ctx) : Type :=
  {ty : Ty} → (context ⊢ ty) → Option (ty.denote base)

/-- The split a Boolean makes of the unit interval, when it compares the draw
against a literal or compares the draw times a draw-free real with a draw-free
real. Draw-free operands are read exactly through `read`. -/
def headSplit? {context : Ctx} (read : DrawFreeReader context) :
    (context ⊢ 𝔹) → Option HeadSplit
  | .binary op left right => match op, left, right with
    | .intervalLt, .var .head, .interval threshold =>
        some (.below (.rat threshold.value.val))
    | .realLt, left, right =>
        match drawScale? left, drawScale? right with
        | some scale, _ => do scaledSplit? (← read scale) (← read right)
        | none, some scale => do reversedSplit? (← read scale) (← read left)
        | none, none => none
    | _, _, _ => none
  | _ => none

/-- The width of a band, which is nonnegative because the band is not empty. -/
def bandWidth (lower upper : Term) (nonempty : Term.le? upper lower = some false) : NNTerm :=
  ⟨Term.difference upper lower, by
    rw [Term.denote_difference]
    have below := fun ordered => Bool.false_ne_true ((Term.le?_sound nonempty).mpr ordered)
    exact Problib.Real.Construction.Dedekind.le_of_lt
      (Problib.Real.Construction.Dedekind.sub_positive_iff.mpr
        (Problib.Real.Construction.Dedekind.lt_of_not_le below))⟩

/-- The decoder table a value judgment receives: a draw-free reader and a band
of the unit interval. Other judgments carry no decoder table. -/
def DecoderTable (context : Ctx) : Judgment → Type
  | .val result =>
      DrawFreeReader context → Term → Term → Option (Table (result.denote base))
  | .code _ _ => PUnit
  | .args _ => PUnit

/-- One leaf of mass `upper - lower`, after the empty-band check. A band whose
emptiness is not decided refuses. -/
def decoderLeaf : {context : Ctx} → {judgment : Judgment} →
    Phrase context judgment → DecoderTable context judgment
  | _, .val _, value => fun read lower upper =>
      match empty : Term.le? upper lower with
      | some true => some 0
      | some false => (read value).map fun output => ⟨[(output, bandWidth lower upper empty)]⟩
      | none => none
  | _, .code _ _, _ => ⟨⟩
  | _, .args _, _ => ⟨⟩

/-- The smaller of two terms, where their order is decided. -/
def Term.min? (left right : Term) : Option Term :=
  (Term.lt? left right).map fun less => if less then left else right

/-- The larger of two terms, where their order is decided. -/
def Term.max? (left right : Term) : Option Term :=
  (Term.lt? left right).map fun less => if less then right else left

/-- Integrate interval branches and deterministic leaves exactly. An
unresolved dependency on the Uniform value leaves the finite domain, and so
does a band or a threshold whose order is not decided. -/
def uniformValueTable? : {context : Ctx} → {judgment : Judgment} →
    Phrase context judgment → DecoderTable context judgment
  | _, _, .ite condition left right => fun read lower upper => do
      if ← Term.le? upper lower then
        return 0
      match headSplit? read condition with
      | some (.below threshold) =>
          let below ← uniformValueTable? left read lower (← Term.min? upper threshold)
          let above ← uniformValueTable? right read (← Term.max? lower threshold) upper
          return below + above
      | some (.above threshold) =>
          let below ← uniformValueTable? right read lower (← Term.min? upper threshold)
          let above ← uniformValueTable? left read (← Term.max? lower threshold) upper
          return below + above
      | some (.constant true) => uniformValueTable? left read lower upper
      | some (.constant false) => uniformValueTable? right read lower upper
      | none => decoderLeaf (Phrase.ite condition left right) read lower upper
  | _, _, value => decoderLeaf value
termination_by structural _ _ phrase => phrase

/-- An `ite` table splits at its condition's head comparison. Proofs rewrite
with this equation rather than unfold the definition: Lean's generated
unfolding equation splits the catch-all arm one `Phrase` constructor at a time
and exhausts its heartbeat budget. -/
theorem uniformValueTable?_ite {context : Ctx} {result : Ty}
    (condition : Phrase context (.val .bool)) (left right : Phrase context (.val result)) :
    uniformValueTable? (.ite condition left right) = (fun read lower upper => do
      if ← Term.le? upper lower then
        return 0
      match headSplit? read condition with
      | some (.below threshold) =>
          let below ← uniformValueTable? left read lower (← Term.min? upper threshold)
          let above ← uniformValueTable? right read (← Term.max? lower threshold) upper
          return below + above
      | some (.above threshold) =>
          let below ← uniformValueTable? right read lower (← Term.min? upper threshold)
          let above ← uniformValueTable? left read (← Term.max? lower threshold) upper
          return below + above
      | some (.constant true) => uniformValueTable? left read lower upper
      | some (.constant false) => uniformValueTable? right read lower upper
      | none => decoderLeaf (Phrase.ite condition left right) read lower upper) :=
  rfl

/-- Read a leaf that does not depend on the Uniform draw, where the checker
accepts it. -/
def uniformLeaf {context : Ctx} {result : Ty} (environment : Env base context)
    (leaf : (context, 𝕀) ⊢ result) : Option (result.denote base) := do
  let value ← dropHead? leaf
  if readable : Pure value then
    if accepts value readable environment then
      some (value.eval base readable environment)
    else
      none
  else
    none

/-- The table a Uniform bind denotes, when the draw is consumed only by
comparisons that split the unit interval at decided thresholds. `none` says
the bind is outside the finite fragment, not that it has no meaning. -/
def uniformBindTable? : {context : Ctx} → {left right : Grade} →
    {first result : Ty} → Code context left first →
      Code (first :: context) right result →
        Env base context → Option (Table (result.denote base))
  | _, _, _, _, _, .prim .uniform .argsNil,
      .ret (.intervalLt (.var .head) (.interval literal)), _ =>
      some (Table.ofFinite (thresholdMeasure literal))
  | _, _, _, _, _, .prim .uniform .argsNil, .ret value, environment =>
      uniformValueTable? value (uniformLeaf environment) (.rat 0) (.rat 1)
  | _, _, _, _, _, _, _, _ => none

/-! ### Products and sums over a finite index -/

/-- The partial table a vectorized clause computes. `tableReturn` and
`tableBind` are its `pure` and `bind`, so `Shape.product` builds the product of
a tensor's rows in it. -/
def tableReturn {α : Type} (value : α) : Option (Table α) :=
  some (Table.dirac value)

/-- Bind a partial table into a partial table. An undefined row leaves the
finite domain, exactly as `bindTable?` does at a bind. -/
def tableBind {α β : Type} (source : Option (Table α))
    (continuation : α → Option (Table β)) : Option (Table β) :=
  source.bind fun table => bindTable? table continuation

/-- The independent product of one table per coordinate of an extent. -/
def finProductTable {α : Type} (extent : Nat) (family : Fin extent → Table α) :
    Table (Fin extent → α) :=
  Shape.finProduct Table.dirac Table.bind extent family

/-- The independent product of one table per index of a shape. -/
def productTable {α : Type} (shape : Shape) (family : Shape.Index shape → Table α) :
    Table (Shape.Index shape → α) :=
  Shape.product Table.dirac Table.bind shape family

theorem finProductTable_zero {α : Type} (family : Fin 0 → Table α) :
    finProductTable 0 family = Table.dirac fun coordinate => coordinate.elim0 :=
  rfl

theorem finProductTable_succ {α : Type} (extent : Nat) (family : Fin (extent + 1) → Table α) :
    finProductTable (extent + 1) family =
      (family 0).bind fun head =>
        (finProductTable extent fun coordinate => family coordinate.succ).bind fun tail =>
          Table.dirac (Fin.cases (motive := fun _ => α) head tail) :=
  rfl

theorem productTable_nil {α : Type} (family : Shape.Index [] → Table α) :
    productTable [] family = (family ()).bind fun value => Table.dirac fun _ => value :=
  rfl

theorem productTable_cons {α : Type} (extent : Nat) (rest : Shape)
    (family : Shape.Index (extent :: rest) → Table α) :
    productTable (extent :: rest) family =
      (finProductTable extent fun coordinate =>
          productTable rest fun index => family (coordinate, index)).bind
        fun table => Table.dirac fun index => table index.1 index.2 :=
  rfl

/-- A total product of defined rows is the defined product. -/
@[trust_claim] theorem productTable_some {α : Type} (shape : Shape) (family : Shape.Index shape → Table α) :
    Shape.product tableReturn tableBind shape (fun index => some (family index)) =
      some (productTable shape family) :=
  (Shape.product_map (effect := Table) (other := fun β => Option (Table β))
    (fun table => some table) (fun _ => rfl)
    (fun source body => (bindTable?_of_rows source body
      (fun value => some (body value)) fun _ _ => rfl).symm)
    shape family).symm

/-- The sum of one table per listed value. A one-element list is the body's own
table, with no empty table appended, so a superposition over a one-element
index is the body. -/
def superposeTable {α β : Type} (family : β → Table α) : List β → Table α
  | [] => 0
  | [value] => family value
  | value :: rest => family value + superposeTable family rest

/-- The partial sum of one table per listed value. -/
def superposeTable? {α β : Type} (family : β → Option (Table α)) : List β → Option (Table α)
  | [] => some 0
  | [value] => family value
  | value :: rest =>
      (family value).bind fun head =>
        (superposeTable? family rest).map fun tail => head + tail

/-- A partial sum is defined where its listed rows are, and needs no evidence
away from the list. -/
@[trust_claim] theorem superposeTable?_of_rows {α β : Type} (family : β → Option (Table α))
    (kernel : β → Table α) :
    (values : List β) → (∀ value ∈ values, family value = some (kernel value)) →
      superposeTable? family values = some (superposeTable kernel values)
  | [], _ => rfl
  | [value], defined => defined value (List.Mem.head _)
  | value :: next :: rest, defined => by
      simp only [superposeTable?, defined value (List.Mem.head _), Option.bind_some,
        superposeTable?_of_rows family kernel (next :: rest)
          (fun inner member => defined inner (List.Mem.tail _ member)),
        Option.map_some]
      rfl

/-! ### The output graph -/

/-- The finite table a judgment receives. Only code has one. -/
@[implicit_reducible] def JTable : Judgment → Type
  | .code _ result => Option (Table (result.denote base))
  | .val _ => PUnit
  | .args _ => PUnit

/-- The table of a finite program.

Superposition sums the body's table over the enumeration of its index, so every
finite countable index is inside the graph and `.nat` is not. Vectorization is
the independent product of the body's tables over the shape, read at the tensor
the values evaluate to. A library call is a Dirac table at the term it
returns. Standalone `Uniform`, memoization, forcing, and recursion remain
outside. The canonical Uniform-threshold expansion is handled exactly. A value
is read only where the checker accepts it.
-/
def table? : {context : Ctx} → {judgment : Judgment} → Phrase context judgment →
    Env base context → JTable judgment
  | _, _, .ret value, environment =>
      if readable : Pure value then
        if accepts value readable environment then
          some (Table.dirac (value.eval base readable environment))
        else
          none
      else
        none
  | _, _, .realFn function argument, environment =>
      if readable : Pure argument then
        if accepts argument readable environment then
          some (Table.dirac (RealFunction.term function (argument.eval base readable environment)))
        else
          none
      else
        none
  | _, _, .prim primitive arguments, environment => primTable? primitive arguments environment
  | _, _, .lift body, environment => (table? body environment : Option _)
  | _, _, .bind source continuation, environment =>
      (match (table? source environment : Option _) with
        | some sourceTable =>
            bindTable? sourceTable fun value => table? continuation (value, environment)
        | none => uniformBindTable? source continuation environment).or
        (categoricalCall? (.bind source continuation) environment)
  | _, _, .score weight, environment =>
      if readable : Pure weight then
        if accepts weight readable environment then
          some ((Table.dirac ()).scale (weight.eval base readable environment))
        else
          none
      else
        none
  | _, _, .normalize body, environment => do
      let table ← (table? body environment : Option _)
      table.normalize?
  | _, _, .sumCases scrutinee left right, environment =>
      if readable : Pure scrutinee then
        if accepts scrutinee readable environment then
          match scrutinee.eval base readable environment with
          | .inl value => table? left (value, environment)
          | .inr value => table? right (value, environment)
        else
          none
      else
        none
  | _, _, .superpose countable body, environment =>
      (enumerate countable).bind fun values =>
        superposeTable? (fun value => (table? body (value, environment) : Option _)) values
  | _, _, .mem _ _, _ => none
  | _, _, .vmap (shape := shape) values body, environment =>
      if readable : Pure values then
        if accepts values readable environment then
          Shape.product tableReturn tableBind shape fun index =>
            (table? body (values.eval base readable environment index, environment) :
              Option _)
        else
          none
      else
        none
  | _, _, .force _, _ => none
  | _, _, .recur _, _ => none
  | _, _, .var _, _ => ⟨⟩
  | _, _, .unit, _ => ⟨⟩
  | _, _, .bool _, _ => ⟨⟩
  | _, _, .atom _, _ => ⟨⟩
  | _, _, .atomEq _ _, _ => ⟨⟩
  | _, _, .indexEq _ _, _ => ⟨⟩
  | _, _, .indexArith _ _ _, _ => ⟨⟩
  | _, _, .nat _, _ => ⟨⟩
  | _, _, .real _, _ => ⟨⟩
  | _, _, .nnrat _, _ => ⟨⟩
  | _, _, .positive _, _ => ⟨⟩
  | _, _, .interval _, _ => ⟨⟩
  | _, _, .literal _ _, _ => ⟨⟩
  | _, _, .pair _ _, _ => ⟨⟩
  | _, _, .projectFirst _, _ => ⟨⟩
  | _, _, .projectSecond _, _ => ⟨⟩
  | _, _, .inl _, _ => ⟨⟩
  | _, _, .inr _, _ => ⟨⟩
  | _, _, .valueSumCases _ _ _, _ => ⟨⟩
  | _, _, .lam _, _ => ⟨⟩
  | _, _, .app _ _, _ => ⟨⟩
  | _, _, .ite _ _ _, _ => ⟨⟩
  | _, _, .binary _ _ _, _ => ⟨⟩
  | _, _, .nullary _, _ => ⟨⟩
  | _, _, .unary _ _, _ => ⟨⟩
  | _, _, .reduce _ _ _, _ => ⟨⟩
  | _, _, .tabulate _, _ => ⟨⟩
  | _, _, .tensorIndex _ _, _ => ⟨⟩
  | _, _, .thunk _, _ => ⟨⟩
  | _, _, .listNil, _ => ⟨⟩
  | _, _, .listCons _ _, _ => ⟨⟩
  | _, _, .listView _, _ => ⟨⟩
  | _, _, .listFold _ _ _, _ => ⟨⟩
  | _, _, .argsNil, _ => ⟨⟩
  | _, _, .argsCons _ _, _ => ⟨⟩
termination_by structural _ _ phrase => phrase

arm_equations table?

/-- The paper's independently computed output graph for the finite fragment. -/
def Out {context : Ctx} {grade : Grade} {result : Ty}
    (code : Code context grade result) (environment : Env base context)
    (table : Table (result.denote base)) : Prop :=
  table? code environment = some table

@[trust_claim] theorem Out.functional {context : Ctx} {grade : Grade} {result : Ty}
    {code : Code context grade result} {environment : Env base context}
    {left right : Table (result.denote base)}
    (leftOut : Out code environment left) (rightOut : Out code environment right) :
    left = right :=
  Option.some.inj (leftOut.symm.trans rightOut)

@[trust_claim] theorem table?_ret {context : Ctx} {result : Ty}
    (value : context ⊢ result) (pure : Pure value) (environment : Env base context)
    (accepted : accepts value pure environment = true) :
    table? (Code.ret value) environment =
      some (Table.dirac (value.eval base pure environment)) := by
  simp only [table?, dite_eq_left pure, accepted, if_true]

/-- A return whose value the checker refuses has no table. -/
theorem table?_ret_of_refused {context : Ctx} {result : Ty}
    (value : context ⊢ result) (pure : Pure value) (environment : Env base context)
    (refused : accepts value pure environment = false) :
    table? (Code.ret value) environment = none := by
  simp only [table?, dite_eq_left pure, refused]
  rfl

/-- A library call is the Dirac table at the term it returns. -/
@[trust_claim] theorem table?_realFn {context : Ctx} (function : RealFunction)
    (argument : context ⊢ ℝ) (pure : Pure argument) (environment : Env base context)
    (accepted : accepts argument pure environment = true) :
    table? (Code.realFn function argument) environment =
      some (Table.dirac (RealFunction.term function (argument.eval base pure environment))) := by
  simp only [table?, dite_eq_left pure, accepted, if_true]

/-- A library call whose argument the checker refuses has no table. -/
@[trust_claim] theorem table?_realFn_of_refused {context : Ctx} (function : RealFunction)
    (argument : context ⊢ ℝ) (pure : Pure argument) (environment : Env base context)
    (refused : accepts argument pure environment = false) :
    table? (Code.realFn function argument) environment = none := by
  simp only [table?, dite_eq_left pure, refused]
  rfl

/-- The categorical draw is the table of its weights' shares. -/
theorem table?_categorical {context : Ctx} {count : Nat} [NeZero count] {positive : Bool}
    (weights : context ⊢ ℝ≥0^[count]) (pure : Pure weights) (environment : Env base context)
    (accepted : accepts weights pure environment = true) :
    table? (Code.categorical weights positive) environment =
      categoricalTable? count (weights.eval base pure environment) := by
  show primTable? (.categorical count ‹_› positive) (.argsCons weights .argsNil) environment = _
  simp only [primTable?, dite_eq_left pure, accepted, ite_true]

/-- A categorical draw whose weights the checker refuses has no table. -/
theorem table?_categorical_of_refused {context : Ctx} {count : Nat} [NeZero count]
    {positive : Bool} (weights : context ⊢ ℝ≥0^[count]) (pure : Pure weights)
    (environment : Env base context) (refused : accepts weights pure environment = false) :
    table? (Code.categorical weights positive) environment = none := by
  show primTable? (.categorical count ‹_› positive) (.argsCons weights .argsNil) environment = _
  simp only [primTable?, dite_eq_left pure, refused]
  rfl

/-- A score whose weight the checker refuses has no table. -/
@[trust_claim] theorem table?_score_of_refused {context : Ctx}
    (weight : context ⊢ ℝ≥0) (pure : Pure weight) (environment : Env base context)
    (refused : accepts weight pure environment = false) :
    table? (Code.score weight) environment = none := by
  simp only [table?, dite_eq_left pure, refused]
  rfl

/-- Sum cases whose scrutinee the checker refuses have no table. -/
@[trust_claim] theorem table?_sumCases_of_refused {context : Ctx} {left right result : Ty} {grade : Grade}
    (scrutinee : context ⊢ left ⊕ right)
    (onLeft : Code (left :: context) grade result)
    (onRight : Code (right :: context) grade result)
    (pure : Pure scrutinee) (environment : Env base context)
    (refused : accepts scrutinee pure environment = false) :
    (table? (Code.sumCases scrutinee onLeft onRight) environment : Option _) = none := by
  simp only [table?, dite_eq_left pure, refused]
  rfl

/-- Vectorization over values the checker refuses has no table. -/
@[trust_claim] theorem table?_vmap_of_refused {context : Ctx} {shape : Shape} {argument result : Ty}
    {grade : Grade} (values : context ⊢ argument^shape) (pure : Pure values)
    (body : Code (argument :: context) grade result) (environment : Env base context)
    (refused : accepts values pure environment = false) :
    table? (Code.vmap values body) environment = none := by
  simp only [table?, dite_eq_left pure, refused]
  rfl

/-! A bind's table, in the equations a compiler correctness proof consumes.

The compositional table is tried first: the source's own table bound into the
continuation's, or the Uniform fragment for a source that has none. The
categorical call's table answers a bind that has no compositional one. -/

/-- The compositional table of a bind. -/
def composedTable? {context : Ctx} {left right : Grade} {first result : Ty}
    (source : Code context left first) (continuation : Code (first :: context) right result)
    (environment : Env base context) : Option (Table (result.denote base)) :=
  match (table? source environment : Option _) with
  | some sourceTable => bindTable? sourceTable fun value => table? continuation (value, environment)
  | none => uniformBindTable? source continuation environment

theorem composedTable?_of_source {context : Ctx} {left right : Grade} {first result : Ty}
    (source : Code context left first) (continuation : Code (first :: context) right result)
    (environment : Env base context) {sourceTable : Table (first.denote base)}
    (found : (table? source environment : Option _) = some sourceTable) :
    composedTable? source continuation environment =
      bindTable? sourceTable fun value => table? continuation (value, environment) := by
  simp only [composedTable?, found]

theorem composedTable?_of_uniform {context : Ctx} {left right : Grade} {first result : Ty}
    (source : Code context left first) (continuation : Code (first :: context) right result)
    (environment : Env base context)
    (missing : (table? source environment : Option _) = none) :
    composedTable? source continuation environment =
      uniformBindTable? source continuation environment := by
  simp only [composedTable?, missing]

/-- A bind's table is its compositional table, and the categorical call's
table where it has no compositional one. -/
theorem table?_bind {context : Ctx} {left right : Grade} {first result : Ty}
    (source : Code context left first) (continuation : Code (first :: context) right result)
    (environment : Env base context) :
    (table? (Code.bind source continuation) environment : Option _) =
      (composedTable? source continuation environment).or
        (categoricalCall? (Code.bind source continuation) environment) := by
  simp only [table?, composedTable?]
  cases (table? source environment : Option _) <;> rfl

/-- Binds with equal source tables, equal continuation tables at every value
and equal answers from both fallbacks have equal tables. -/
theorem table?_bind_congr {context : Ctx} {left right : Grade} {first result : Ty}
    {source source' : Code context left first}
    {continuation continuation' : Code (first :: context) right result}
    (environment : Env base context)
    (sameSource : (table? source environment : Option _) = table? source' environment)
    (sameContinuation : ∀ value, (table? continuation (value, environment) : Option _) =
      table? continuation' (value, environment))
    (sameUniform : uniformBindTable? source continuation environment =
      uniformBindTable? source' continuation' environment)
    (sameCall : categoricalCall? (Code.bind source continuation) environment =
      categoricalCall? (Code.bind source' continuation') environment) :
    (table? (Code.bind source continuation) environment : Option _) =
      table? (Code.bind source' continuation') environment := by
  rw [table?_bind, table?_bind, sameCall]
  refine congrArg (fun composed => Option.or composed _) ?_
  simp only [composedTable?, sameSource, sameUniform, sameContinuation]

/-- A bind the call view does not read has its compositional table. -/
theorem table?_bind_of_miss {context : Ctx} {left right : Grade} {first result : Ty}
    (source : Code context left first) (continuation : Code (first :: context) right result)
    (environment : Env base context)
    (miss : Distributions.Categorical.call? (Code.bind source continuation) = none) :
    (table? (Code.bind source continuation) environment : Option _) =
      composedTable? source continuation environment := by
  rw [table?_bind, categoricalCall?_of_miss _ _ miss, Option.or_none]

/-- A bind whose source has a table, and whose continuation has one at each
row, is the source's table bound into the continuation's. -/
theorem table?_bind_of_source {context : Ctx} {left right : Grade} {first result : Ty}
    (source : Code context left first)
    (continuation : Code (first :: context) right result)
    (environment : Env base context)
    {sourceTable : Table (first.denote base)} {table : Table (result.denote base)}
    (found : (table? source environment : Option _) = some sourceTable)
    (composed : (bindTable? sourceTable fun value => table? continuation (value, environment)) =
      some table) :
    (table? (Code.bind source continuation) environment : Option _) = some table := by
  rw [table?_bind, composedTable?_of_source _ _ _ found, composed]
  rfl

/-- The call's table reads its weights as a return of them does, so a source
without a table leaves the call without one. -/
theorem categoricalCall?_of_uniform {context : Ctx} {left right : Grade} {first result : Ty}
    (source : Code context left first)
    (continuation : Code (first :: context) right result)
    (environment : Env base context)
    (missing : (table? source environment : Option _) = none) :
    categoricalCall? (Code.bind source continuation) environment = none := by
  cases source with
  | ret weights =>
      show ((Distributions.Categorical.tail? continuation).map
        (Distributions.Categorical.Call.ofTail weights)).bind _ = none
      cases Distributions.Categorical.tail? continuation with
      | none => rfl
      | some tail =>
          obtain ⟨count, nonzero, rfl, rfl, rfl, same⟩ := tail
          obtain rfl := eq_of_heq same
          show (if readable : Pure weights then
              if accepts weights readable environment then
                categoricalTable? count (weights.eval base readable environment)
              else none
            else none) = none
          by_cases readable : Pure weights
          · cases accepted : accepts weights readable environment
            · simp only [dite_eq_left readable, accepted]
              rfl
            · rw [table?_ret weights readable environment accepted] at missing
              cases missing
          · rw [dite_eq_right readable]
  | _ => (try cases ‹Prim›) <;> repeat' (first | rfl | cases ‹Grade›)

/-- A bind whose source has no table is the Uniform fragment, or nothing. -/
theorem table?_bind_of_uniform {context : Ctx} {left right : Grade} {first result : Ty}
    (source : Code context left first)
    (continuation : Code (first :: context) right result)
    (environment : Env base context)
    (missing : (table? source environment : Option _) = none) :
    (table? (Code.bind source continuation) environment : Option _) =
      uniformBindTable? source continuation environment := by
  rw [table?_bind, composedTable?_of_uniform _ _ _ missing,
    categoricalCall?_of_uniform _ _ _ missing, Option.or_none]

/-! ### The categorical call's table -/

/-- At the code, the call's table is the primitive's table at the same weights. -/
theorem categoricalCall?_code {context : Ctx} {count : Nat} [NeZero count]
    (weights : Val context (.tensor [count] .nnreal)) (environment : Env base context) :
    categoricalCall? (Distributions.Categorical.code count weights) environment =
      (table? (Code.categorical weights) environment : Option _) := by
  unfold categoricalCall?
  cases called : Distributions.Categorical.call? (Distributions.Categorical.code count weights) with
  | none =>
      have read := Distributions.Categorical.call?_code weights
      rw [called] at read
      cases read
  | some call =>
      obtain ⟨found, nonzero, read, sameJudgment, same⟩ := call
      cases sameJudgment
      have viewed := (Distributions.Categorical.view?_of_eq (eq_of_heq same)).symm.trans
        (Distributions.Categorical.view?_of_eq rfl)
      injection viewed with viewed
      injection viewed with sameWeights
      subst sameWeights
      rfl

/-- A table the call gives is the primitive's table at the weights of a call
the view reads. -/
theorem categoricalCall?_some {context : Ctx} {grade : Grade} {result : Ty}
    {phrase : Code context grade result} {environment : Env base context}
    {table : Table (result.denote base)} (found : categoricalCall? phrase environment = some table) :
    ∃ (count : Nat) (_ : NeZero count) (weights : Val context (.tensor [count] .nnreal))
      (sameResult : result = .index [count]) (_ : grade = .prob),
      HEq phrase (Distributions.Categorical.code count weights) ∧
        (table? (Code.categorical weights) environment : Option _) = some (sameResult ▸ table) := by
  unfold categoricalCall? at found
  cases called : Distributions.Categorical.call? phrase with
  | none =>
      rw [called] at found
      cases found
  | some call =>
      rw [called] at found
      obtain ⟨count, nonzero, weights, sameJudgment, same⟩ := call
      cases sameJudgment
      exact ⟨count, nonzero, weights, rfl, rfl, same, found⟩

/-- The code beneath a call's weights has no table: its decoder reads the
draw outside every comparison, and it is not itself a call. -/
theorem table?_categorical_beneath {context : Ctx} {count : Nat} [NeZero count]
    (environment : Env base (.tensor [count] .nnreal :: context)) :
    (table? (Distributions.Categorical.beneath (count := count)) environment : Option _) = none := by
  have unread : uniformLeaf environment (Distributions.Categorical.decoder (count := count)) =
      none := by
    unfold uniformLeaf
    rw [Distributions.Categorical.dropHead?_decoder]
    rfl
  rw [table?_bind_of_uniform _ _ _ rfl]
  show (uniformLeaf environment Distributions.Categorical.decoder).map _ = none
  rw [unread]
  rfl

/-- The categorical call has the primitive's table at the same weights, and
refuses exactly where the primitive does. -/
@[trust_claim] theorem table?_call {context : Ctx} {count : Nat} [NeZero count]
    (weights : Val context (.tensor [count] .nnreal)) (environment : Env base context) :
    (table? (Distributions.Categorical.code count weights) environment : Option _) =
      table? (Code.categorical weights) environment := by
  have composed : composedTable? (Code.ret weights)
      (Distributions.Categorical.beneath (count := count)) environment = none := by
    cases found : (table? (Code.ret weights) environment : Option _) with
    | none =>
        rw [composedTable?_of_uniform _ _ _ found]
        rfl
    | some sourceTable =>
        rw [composedTable?_of_source _ _ _ found,
          show (fun value => (table? (Distributions.Categorical.beneath (count := count))
            (value, environment) : Option _)) = fun _ => none from
            funext fun value => table?_categorical_beneath (value, environment)]
        by_cases readable : Pure weights
        · cases accepted : accepts weights readable environment
          · rw [table?_ret_of_refused weights readable environment accepted] at found
            cases found
          · rw [table?_ret weights readable environment accepted] at found
            cases found
            rfl
        · simp only [table?, dite_eq_right readable] at found
          cases found
  show (table? (Code.bind (Code.ret weights) Distributions.Categorical.beneath) environment :
    Option _) = _
  rw [table?_bind, composed, Option.none_or]
  exact categoricalCall?_code weights environment

@[simp, trust_claim] theorem table?_uniform_threshold {context : Ctx}
    (literal : IntervalLiteral) (environment : Env base context) :
    table? (Code.flip literal) environment = some (Table.ofFinite (thresholdMeasure literal)) :=
  rfl

@[trust_claim] theorem table?_score {context : Ctx}
    (weight : context ⊢ ℝ≥0) (pure : Pure weight) (environment : Env base context)
    (accepted : accepts weight pure environment = true) :
    table? (Code.score weight) environment =
      some ((Table.dirac ()).scale (weight.eval base pure environment)) := by
  simp only [table?, dite_eq_left pure, accepted, if_true]

/-- Boolean superposition appends the table at `false` to the table at `true`. -/
@[trust_claim] theorem table?_superpose_bool {context : Ctx} {result : Ty}
    (body : (context, 𝔹) ⊢ Measure result) (environment : Env base context) :
    table? (Code.superpose .bool body) environment =
      ((table? body (false, environment) : Option _).bind fun onFalse =>
        (table? body (true, environment) : Option _).map fun onTrue => onFalse + onTrue) :=
  rfl

@[trust_claim] theorem Out.ret {context : Ctx} {result : Ty}
    (value : context ⊢ result) (pure : Pure value) (environment : Env base context)
    (accepted : accepts value pure environment = true) :
    Out (Code.ret value) environment (Table.dirac (value.eval base pure environment)) :=
  table?_ret value pure environment accepted

@[trust_claim] theorem Out.uniform_threshold {context : Ctx} (literal : IntervalLiteral)
    (environment : Env base context) :
    Out (Code.flip literal) environment (Table.ofFinite (thresholdMeasure literal)) :=
  rfl

@[trust_claim] theorem Out.lift {context : Ctx} {result : Ty}
    {body : context ⊢ Prob result} {environment : Env base context}
    {table : Table (result.denote base)} (out : Out body environment table) :
    Out (Code.lift body) environment table :=
  out

/-- Bind with continuation evidence at the source rows only. -/
@[trust_claim] theorem Out.bind_rows {context : Ctx} {first result : Ty}
    {left right : Grade} {source : Code context left first}
    {continuation : Code (first :: context) right result}
    {environment : Env base context}
    {sourceTable : Table (first.denote base)}
    {kernel : first.denote base → Table (result.denote base)}
    (sourceOut : Out source environment sourceTable)
    (continuationOut : ∀ row ∈ sourceTable.weights,
      Out continuation (row.1, environment) (kernel row.1)) :
    Out (Code.bind source continuation) environment (sourceTable.bind kernel) := by
  exact table?_bind_of_source source continuation environment sourceOut
    (bindTable?_of_rows sourceTable kernel
      (fun value => table? continuation (value, environment)) continuationOut)

@[trust_claim] theorem Out.bind {context : Ctx} {first result : Ty}
    {left right : Grade} {source : Code context left first}
    {continuation : Code (first :: context) right result}
    {environment : Env base context}
    {sourceTable : Table (first.denote base)}
    {kernel : first.denote base → Table (result.denote base)}
    (sourceOut : Out source environment sourceTable)
    (continuationOut : ∀ value, Out continuation (value, environment) (kernel value)) :
    Out (Code.bind source continuation) environment (sourceTable.bind kernel) :=
  Out.bind_rows sourceOut fun row _ => continuationOut row.1

@[trust_claim] theorem Out.score {context : Ctx} (weight : context ⊢ ℝ≥0) (pure : Pure weight)
    (environment : Env base context) (accepted : accepts weight pure environment = true) :
    Out (Code.score weight) environment
      ((Table.dirac ()).scale (weight.eval base pure environment)) :=
  table?_score weight pure environment accepted

@[trust_claim] theorem Out.normalize {context : Ctx} {result : Ty}
    {body : context ⊢ Measure result} {environment : Env base context}
    {table normalized : Table (result.denote base)}
    (out : Out body environment table) (found : table.normalize? = some normalized) :
    Out (Code.normalize body) environment normalized := by
  change (table? body environment : Option _) = some table at out
  simp only [Out, table?]
  rw [out]
  exact found

/-- Sum cases select the branch table at the evaluated scrutinee. -/
@[trust_claim] theorem Out.sumCases {context : Ctx} {left right result : Ty} {grade : Grade}
    {scrutinee : context ⊢ left ⊕ right}
    {onLeft : Code (left :: context) grade result}
    {onRight : Code (right :: context) grade result}
    {environment : Env base context}
    {leftTable : left.denote base → Table (result.denote base)}
    {rightTable : right.denote base → Table (result.denote base)}
    (pure : Pure scrutinee) (accepted : accepts scrutinee pure environment = true)
    (leftOut : ∀ value, Out onLeft (value, environment) (leftTable value))
    (rightOut : ∀ value, Out onRight (value, environment) (rightTable value)) :
    Out (Code.sumCases scrutinee onLeft onRight) environment
      (Sum.elim leftTable rightTable (scrutinee.eval base pure environment)) := by
  simp only [Out, table?, dite_eq_left pure, accepted, if_true]
  cases scrutinee.eval base pure environment with
  | inl value => exact leftOut value
  | inr value => exact rightOut value

/-- Boolean superposition is a two-row append at grade `s`. -/
@[trust_claim] theorem Out.superpose_bool {context : Ctx} {result : Ty}
    {body : (context, 𝔹) ⊢ Measure result} {environment : Env base context}
    {onFalse onTrue : Table (result.denote base)}
    (falseOut : Out body (false, environment) onFalse)
    (trueOut : Out body (true, environment) onTrue) :
    Out (Code.superpose .bool body) environment (onFalse + onTrue) := by
  change (table? body (false, environment) : Option _) = some onFalse at falseOut
  change (table? body (true, environment) : Option _) = some onTrue at trueOut
  simp only [Out, table?_superpose_bool, falseOut, trueOut]
  rfl

/-- A superposition over a finite index sums its body's tables over the
enumeration of that index. -/
@[trust_claim] theorem Out.superpose_finite {context : Ctx} {index result : Ty}
    {countable : Countable index} {body : (context, index) ⊢ Measure result}
    {environment : Env base context}
    {values : List (index.denote base)}
    {kernel : index.denote base → Table (result.denote base)}
    (listed : enumerate countable = some values)
    (bodyOut : ∀ value ∈ values, Out body (value, environment) (kernel value)) :
    Out (Code.superpose countable body) environment (superposeTable kernel values) := by
  simp only [Out, table?, listed, Option.bind_some]
  exact superposeTable?_of_rows _ kernel values bodyOut

/-- Vectorization reads the tensor the values evaluate to and takes the
independent product of the body's tables, one per index of the shape. -/
@[trust_claim] theorem table?_vmap {context : Ctx} {shape : Shape} {argument result : Ty} {grade : Grade}
    (values : context ⊢ argument^shape) (pure : Pure values)
    (body : Code (argument :: context) grade result) (environment : Env base context)
    (accepted : accepts values pure environment = true) :
    table? (Code.vmap values body) environment =
      Shape.product tableReturn tableBind shape fun index =>
        (table? body (values.eval base pure environment index, environment) : Option _) := by
  simp only [table?, dite_eq_left pure, accepted, if_true]

/-- Vectorization is the product of the body's outputs over the shape. -/
@[trust_claim] theorem Out.vmap {context : Ctx} {shape : Shape} {argument result : Ty} {grade : Grade}
    {values : context ⊢ argument^shape}
    {body : Code (argument :: context) grade result}
    {environment : Env base context}
    {kernel : Shape.Index shape → Table (result.denote base)}
    (pure : Pure values) (accepted : accepts values pure environment = true)
    (bodyOut : ∀ index,
      Out body (values.eval base pure environment index, environment) (kernel index)) :
    Out (Code.vmap values body) environment (productTable shape kernel) := by
  simp only [Out, table?_vmap values pure body environment accepted]
  rw [show (fun index =>
        (table? body (values.eval base pure environment index, environment) : Option _)) =
      fun index => some (kernel index) from funext bodyOut]
  exact productTable_some shape kernel

end RePPL.Ch.Finite
