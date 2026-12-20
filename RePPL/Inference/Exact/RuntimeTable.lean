module
public import RePPL.Api
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Distributions.Categorical.Runtime.Call
public import RePPL.Ch.Meaning.Measurable.Evidence
public import Probability.Real.Grind.Basic
import Probability.Real.Grind
public import RePPL.Inference.Exact.Plan
public import RePPL.Inference.Exact.Encoded
public import RePPL.Inference.Exact.Measurable
public import Probability.Inference.FiniteBlock
public import RePPL.Ch.Syntax.Core
public import RePPL.Ch.Meaning.Space.Relation.List
public import RePPL.Ch.Meaning.Safe.Rules
public import RePPL.Ch.Meaning.Safe.Values
import RePPL.Ch.Meaning.Safe.Tactic
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! Exact rows enumerated by fixed code at run time. A table law counts every
listed occurrence, so duplicate outcomes add mass rather than disappear. Empty
tables use an explicit fallback. Empty and zero-mass tables deliver weight zero. -/

set_option autoImplicit false

namespace RePPL.Inference.Exact.RuntimeTable

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Exact.Plan Exact.Encoded Probability.Measure Probability.Real Probability.Analysis
open Probability.Inference

universe u

abbrev Entry (ty : Ty) : Ty := ty% {value : ty, weight : ℝ≥0}

/-- A run-time row carries an outcome and its nonnegative finite weight. -/
abbrev Entries (ty : Ty) : Ty := ty% List (Entry ty)

/-- The unnormalized measure represented by a list, with multiplicity.

Each row `(value, weight)` contributes `weight` times the Dirac point mass
at `value`. Weights are finite nonnegative reals (`NNReal`), embedded into the
extended nonnegative reals by `ENNReal.finite`. Repeated values contribute once
per occurrence, and the empty list represents the zero measure. No distinctness
or positive-total assumption is required. -/
noncomputable def measure {β : Type u} (space : Space β) (rows : List (β × NNReal)) : Measure space :=
  Measure.listSum
    (rows.map fun row => Measure.smul (ENNReal.finite row.2) (Measure.dirac space row.1))

/-- The finite total, computed by addition over the list. -/
noncomputable def mass {β : Type u} (rows : List (β × NNReal)) : NNReal :=
  NNReal.additiveLaws.listSum (rows.map Prod.snd)

theorem measure_apply {β : Type u} {space : Space β} (rows : List (β × NNReal))
    {region : Set β} (measurable : space.Measurable region) (member : β → Bool)
    (correct : ∀ row ∈ rows, row.2 ≠ NNReal.zero → (member row.1 = true ↔ region row.1)) :
    measure space rows region = ENNReal.finite (NNReal.additiveLaws.listSum
      (rows.map fun row => if member row.1 then row.2 else NNReal.zero)) := by
  rw [measure, Measure.listSum_apply _ measurable, List.map_map,
    NNReal.additiveLaws.listSum_map_hom ENNReal.additiveLaws ENNReal.finite rfl (fun _ _ => rfl)]
  refine congrArg ENNReal.additiveLaws.listSum (List.map_congr_left fun row listed => ?_)
  change Measure.smul _ (Measure.dirac _ row.1) region = _
  rw [Measure.smul_apply_measurable _ _ measurable]
  by_cases zero : row.2 = NNReal.zero
  · rw [zero, show ENNReal.finite NNReal.zero = ENNReal.zero from rfl, ENNReal.zero_mul]
    cases member row.1 <;> rfl
  · cases h : member row.1 with
    | true =>
      rw [Measure.dirac_apply_of_mem _ _ measurable ((correct row listed zero).1 h), ENNReal.mul_one]
      rfl
    | false =>
      rw [Measure.dirac_apply_of_not_mem _ _ measurable
        (fun inside => Bool.eq_false_iff.mp h ((correct row listed zero).2 inside)), ENNReal.mul_zero]
      rfl

/-- The table's total is exactly the sum of its weights.

`Set.univ` is the whole outcome space, so the left side is the total mass
of the weighted-point measure `measure`. `mass rows` adds the finite
nonnegative row weights, including repeated outcomes. The equality embeds
that finite sum into the extended nonnegative reals and applies to empty and
zero-weight tables as well. -/
theorem measure_univ {β : Type u} (space : Space β) (rows : List (β × NNReal)) :
    measure space rows Set.univ = ENNReal.finite (mass rows) := by
  exact measure_apply rows space.univ (fun _ => true) fun _ _ _ => ⟨fun _ => trivial, fun _ => rfl⟩

theorem integral_of_dirac {β : Type u} (space : Space β) (rows : List (β × NNReal))
    (test : β → ENNReal)
    (reads : ∀ row ∈ rows, row.2 ≠ NNReal.zero →
      lintegral (Measure.dirac space row.1) test = test row.1) :
    lintegral (measure space rows) test =
      ENNReal.additiveLaws.listSum
        (rows.map fun row => ENNReal.mul (ENNReal.finite row.2) (test row.1)) := by
  rw [measure, lintegral_listSum, List.map_map]
  apply congrArg ENNReal.additiveLaws.listSum
  refine List.map_congr_left fun row member => ?_
  change lintegral (Measure.smul _ _) test = _
  rw [lintegral_smul_measure]
  by_cases zero : row.2 = NNReal.zero
  · rw [zero, show ENNReal.finite NNReal.zero = ENNReal.zero from rfl, ENNReal.zero_mul,
      ENNReal.zero_mul]
  · rw [reads row member zero]

/-- A table is an exact integration rule for every nonnegative measurable test. -/
theorem integral {β : Type u} (space : Space β) (rows : List (β × NNReal)) (test : β → ENNReal)
    (measurable : ENNRealMeasurable space test) :
    lintegral (measure space rows) test =
      ENNReal.additiveLaws.listSum
        (rows.map fun row => ENNReal.mul (ENNReal.finite row.2) (test row.1)) :=
  integral_of_dirac space rows test fun row _ _ => lintegral_dirac space row.1 measurable

private theorem consValue_admitted {context : Ctx} {element : Ty} (head : Val context element)
    (tail : Val context (.list element)) :
    (Surface.Derived.List.consValue head tail).admitted = (head.admitted && tail.admitted) :=
  Bool.eq_iff_iff.mpr
    ((Surface.Derived.List.consValue_pure_iff head tail).trans Bool.and_eq_true_iff.symm)

/-- Total decoding: a missing position returns the supplied fallback. -/
noncomputable def decode {β : Type} (rows : List (β × NNReal)) (fallback : β) (position : Nat) :
    β :=
  (rows.map Prod.fst).getD position fallback

/-- The categorical law, decoded against the original rows, reconstructs the
whole table when multiplied by its mass. No support is truncated or deduplicated. -/
theorem reconstruct {β : Type} (space : Space β) (rows : List (β × NNReal)) (fallback : β)
    (positive : mass rows ≠ NNReal.zero) :
    Measure.smul (ENNReal.finite (mass rows))
        ((Distributions.Categorical.Runtime.Code.law (rows.map Prod.snd)).map (decode rows fallback)
          (MeasurableMap.from_discrete space _)) = measure space rows := by
  let weights := rows.map Prod.snd
  have nonempty : weights ≠ [] := by
    intro empty
    apply positive
    change Distributions.Categorical.Runtime.Code.total weights = NNReal.zero
    rw [empty]
    rfl
  have read : Distributions.Categorical.Runtime.Code.readAt weights =
      fun position => weights.getD position NNReal.zero := by
    funext position
    exact ite_eq_right positive
  have enumerated : (List.range rows.length).map
        (fun position => (weights.getD position NNReal.zero, decode rows fallback position)) =
      rows.map (fun row => (row.2, row.1)) := by
    apply List.ext_getElem
    · simp
    · intro index left right
      simp only [List.length_map, List.length_range] at left right
      simp [weights, decode, List.getElem?_eq_getElem right]
  have total : NNReal.additiveLaws.listSum
        ((List.range weights.length).map fun position => weights.getD position NNReal.zero) =
      mass rows := by
    have same : (List.range weights.length).map
          (fun position => weights.getD position NNReal.zero) = weights := by
      apply List.ext_getElem
      · simp
      · intro index left right
        simp [List.getElem?_eq_getElem right]
    rw [same]
    rfl
  unfold Distributions.Categorical.Runtime.Code.law
  rw [ite_eq_right nonempty, read, categorical, Measure.listSum_map, Measure.smul_listSum, List.map_map,
    List.map_map]
  have each : ∀ position,
      Measure.smul (ENNReal.finite (mass rows))
          ((Measure.smul
              (categoricalShare (List.range weights.length)
                (fun index => weights.getD index NNReal.zero) position)
              (Measure.dirac _ position)).map
            (decode rows fallback) (MeasurableMap.from_discrete space _)) =
        Measure.smul (ENNReal.finite (weights.getD position NNReal.zero))
          (Measure.dirac space (decode rows fallback position)) := by
    intro position
    rw [Measure.map_smul, Measure.map_dirac, Measure.smul_smul]
    unfold categoricalShare
    rw [total, ENNReal.finite_mul_finite, NNReal.mul_div_cancel _ positive]
  simp only [Function.comp_def, List.length_map]
  refine Eq.trans
    (b := Measure.listSum ((List.range rows.length).map fun position =>
      Measure.smul (ENNReal.finite (weights.getD position NNReal.zero))
        (Measure.dirac space (decode rows fallback position))))
    ?_ ?_
  · apply congrArg Measure.listSum
    apply List.map_congr_left
    intro position _
    simpa only [weights, List.length_map] using each position
  · unfold measure
    have mapped := congrArg
      (List.map fun row : NNReal × β =>
        Measure.smul (ENNReal.finite row.1) (Measure.dirac space row.2))
      enumerated
    simp only [List.map_map, Function.comp_def] at mapped
    exact congrArg Measure.listSum mapped

/-- At positive mass the decoded sampler is the normalized table.

`IsNormalizable` requires the table measure to have finite nonzero total
mass. The categorical law chooses a row index according to its nonnegative
weight, and `decode` maps that index to the row's outcome. The supplied
`fallback` makes decoding total for missing indices. Under the normalizability
premise, the pushforward law is exactly the table measure divided by its mass,
including all occurrences of repeated outcomes. -/
theorem normalized {β : Type} (space : Space β) (rows : List (β × NNReal)) (fallback : β)
    (defined : Measure.IsNormalizable (measure space rows)) :
    (Distributions.Categorical.Runtime.Code.law (rows.map Prod.snd)).map (decode rows fallback)
        (MeasurableMap.from_discrete space _) = Measure.normalize (measure space rows) defined := by
  apply Eq.symm
  apply Measure.normalize_eq_of_smul_eq
  rw [measure_univ]
  exact reconstruct space rows fallback fun zero =>
    defined.nonzero ((measure_univ space rows).trans (congrArg ENNReal.finite zero))

abbrev PreparedEntry (ty : Ty) : Ty :=
  ty% {row : {value : ty, remaining : ℝ≥0}, weight : ℝ≥0}

/-- One prepared row retains its outcome, remaining total and original weight.
The table is one list, so preparation's fold never carries a product of lists. -/
abbrev Prepared (ty : Ty) : Ty := ty% List (PreparedEntry ty)

/-- The head carries the whole total; the empty table has total zero. -/
noncomputable def preparedMass {β : Type} : List ((β × NNReal) × NNReal) → NNReal
  | [] => NNReal.zero
  | row :: _ => row.1.2

/-- Prepare each row with the total of that row and all rows after it. -/
noncomputable def prepare {β : Type} : List (β × NNReal) → List ((β × NNReal) × NNReal)
  | [] => []
  | row :: rest =>
      let tail := prepare rest
      ((row.1, NNReal.add row.2 (preparedMass tail)), row.2) :: tail

theorem preparedMass_prepare {β : Type} (rows : List (β × NNReal)) :
    preparedMass (prepare rows) = mass rows := by
  induction rows with
  | nil => rfl
  | cons row rest previous =>
      change NNReal.add row.2 (preparedMass (prepare rest)) = NNReal.add row.2 (mass rest)
      rw [previous]

/-- Read the head's prepared total, including the empty case. -/
def preparedMassCode {context : Ctx} {ty : Ty} (rows : Val context (Prepared ty)) :
    Val context (.real .nonneg) :=
  ch% match listView rows with
    | none => 0
    | some head => head.1.row.remaining

theorem preparedMassCode_pure {context : Ctx} {ty : Ty} {rows : Val context (Prepared ty)}
    (total : ty.total = true) (pure : Core.Pure rows) : Core.Pure (preparedMassCode rows) := by
  have viewed := Surface.Derived.List.viewValue_pure pure
  simp only [preparedMassCode, Core.Pure, Phrase.admitted] at viewed ⊢
  simp [Ty.total_step, Fields.total_step, FieldList.total_step, total, viewed]

theorem preparedMassCode_eval {context : Ctx} {ty : Ty} {rows : Val context (Prepared ty)}
    (total : ty.total = true) (pure : Core.Pure rows) (input : Env base context) :
    (preparedMassCode rows).eval base (preparedMassCode_pure total pure) input =
      preparedMass (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base pure input)) := by
  simp only [preparedMassCode, phrase_eval, Var.get, Surface.Derived.ListLaw.eval_viewValue]
  cases Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base pure input) with
  | nil => exact NNReal.ofRat_zero
  | cons row rest => rfl

/-- Build the weighted table and its remaining totals in one runtime pass. -/
def prepareCode {context : Ctx} {ty : Ty} (rows : Val context (Entries ty)) :
    Val context (Prepared ty) :=
  ch% foldr (fun (row : Entry ty) => fun (prepared : Prepared ty) =>
      ((row.value, row.weight + preparedMassCode prepared), row.weight) :: prepared)
    [] rows

theorem prepareCode_pure {context : Ctx} {ty : Ty} {rows : Val context (Entries ty)}
    (total : ty.total = true) (pure : Core.Pure rows) : Core.Pure (prepareCode rows) := by
  have read :=
    preparedMassCode_pure (context := Prepared ty :: .product ty (.real .nonneg) :: context)
      (rows := .var .head) total
      (by
        simp [Core.Pure, Phrase.admitted, Ty.total_step, Fields.total_step, FieldList.total_step,
          total])
  exact Surface.Derived.List.foldValue_pure (by
      simp only [Core.Pure, Phrase.admitted] at read ⊢
      simp [Ty.total_step, Fields.total_step, FieldList.total_step, total, read, consValue_admitted,
        Phrase.admitted]) (Surface.Derived.List.nilValue_pure (by simp [Ty.total_step, total])) pure

theorem prepareCode_eval {context : Ctx} {ty : Ty} {rows : Val context (Entries ty)}
    (total : ty.total = true) (pure : Core.Pure rows) (input : Env base context) :
    (prepareCode rows).eval base (prepareCode_pure total pure) input =
      Surface.Derived.ListLaw.denoteEncode base
        (.product (.product ty (.real .nonneg)) (.real .nonneg))
        (prepare (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base pure input))) := by
  unfold prepareCode
  refine (Surface.Derived.ListLaw.eval_listFold base _ input).trans ?_
  simp only [phrase_eval, Ty.share]
  induction Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base pure input) with
  | nil => exact Surface.Derived.ListLaw.eval_nilValue base _ input
  | cons row rest previous =>
      rw [List.foldr_cons, previous]
      have read := preparedMassCode_eval
        (context := Prepared ty :: .product ty (.real .nonneg) :: context) (rows := .var .head)
        total
        (by
          simp [Core.Pure, Phrase.admitted, Ty.total_step, Fields.total_step, FieldList.total_step,
            total])
        (Surface.Derived.ListLaw.denoteEncode base
            (.product (.product ty (.real .nonneg)) (.real .nonneg)) (prepare rest),
          row, input)
      simp only [phrase_eval, Var.get,
        Surface.Derived.ListLaw.denoteDecode_encode base ((ty.product (.real .nonneg)).product (.real .nonneg)) (prepare rest)] at read
      simp only [Surface.Derived.ListLaw.eval_consValue, phrase_eval, Var.get, BinaryOp.eval, read,
        Surface.Derived.ListLaw.denoteDecode_encode base ((ty.product (.real .nonneg)).product (.real .nonneg)) (prepare rest)]
      rfl

/-- Coverage, multiplicity and mass are proved once for every encoded input.
Preparation delivers one table whose head carries its total. The parameter
space can be the space of admitted environments, without enumerating validity.

`preparation` is pure measurable code whose evaluated value must equal
`prepare (enumerate parameter)`: a list of outcomes, original weights, and
remaining totals. This equality is the `realizes` field. `fallback` is a pure
measurable outcome used when no weighted row is selected. `sourceMeaning`
gives the source a safe first-order kernel, and `tableLaw` equates that kernel
with the weighted point masses of `enumerate parameter`. `encoding` measurably
constructs the source's free-variable environment. The table length and
contents may depend on the parameter, and no positive-mass premise is needed. -/
structure Certificate {α : Type} {parameters : Space α} {context : Ctx}
    (environment : FirstOrderContext context) {ty : Ty} (result : FirstOrder ty)
    {grade : Grade} (source : Code context grade ty)
    (encoding : Encoding parameters environment) where
  preparation : ChurchValue environment (.list (.product (.product result (.real .nonneg)) (.real .nonneg)))
  fallback : ChurchValue environment result
  enumerate : α → List (ty.denote base × NNReal)
  realizes : ∀ parameter, preparation.eval (encoding.encode parameter) =
    Surface.Derived.ListLaw.denoteEncode base (.product (.product ty (.real .nonneg)) (.real .nonneg)) (prepare (enumerate parameter))
  sourceMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result source
  tableLaw : ∀ parameter, sourceMeaning.kernel (encoding.encode parameter) =
    measure result.space (enumerate parameter)

open Probability.Real.Construction Probability.Measure.Real

/-- The pick's state: the selected outcome and the next row's remaining total. -/
abbrev PickState (ty : Ty) : Ty := ty% {choice : ty, remaining : ℝ}

abbrev pickStepCode {context : Ctx} {ty : Ty} (rest : context ⊢ ℝ) :
    (context, PreparedEntry ty, PickState ty) ⊢ PickState ty :=
  ch% entry, state ⊢
    {choice := if state.remaining < rest then entry.row.value else state.choice,
     remaining := toReal entry.row.remaining}

/-- Return the first row whose remaining total after it, `r_{i+1}`, is below
`rest`, in one fold over the prepared table. The fold runs from the right and
carries the selected outcome with the total of the row it has just read,
starting from the fallback and `-1`, so the last row passes the test at any
nonnegative `rest` and the empty table returns the fallback. At `rest = T - u·T`
the test `r_{i+1} < rest` holds exactly when `u·T < c_{i+1}`, the cumulative
weight through row `i`, which is the test `pickLane` makes (`pick_decode`). -/
def pickCode {context : Ctx} {ty : Ty} (rows : Val context (Prepared ty))
    (fallback : Val context ty) (rest : Val context (.real .all)) : Val context ty :=
  let step := pickStepCode (ty := ty) rest
  ch% (foldr (fun entry state => step entry state)
    ({choice := fallback, remaining := -1} : PickState ty) rows).choice

/-- The level `T - u·T` at the drawn point `u` and the prepared table's total `T`. -/
def restCode {context : Ctx} {ty : Ty} : Val (.real .unitInterval :: Prepared ty :: context) (.real .all) :=
  ch% prepared, u ⊢
    toReal (preparedMassCode prepared) - toReal u * toReal (preparedMassCode prepared)

abbrev samplerReturn {context : Ctx} {ty : Ty} (fallback : context ⊢ ty) :
    (context, Prepared ty, 𝕀) ⊢ ty :=
  ch% prepared, u ⊢ pickCode prepared fallback (restCode prepared u)

/-- Draw a point and pick its row from the prepared table. At positive total
the pick is the categorical decoder's at every point (`pick_decode`), so the
draw is the table's categorical law; at zero total it returns the last row, and
the empty table returns the fallback. -/
def samplerCode {context : Ctx} {ty : Ty} (fallback : Val context ty) :
    Code (Prepared ty :: context) .prob ty :=
  let choose := samplerReturn fallback
  ch% prepared ⊢ do
    let u ← uniform
    return choose prepared u

theorem pickCode_pure {context : Ctx} {ty : Ty} {rows : Val context (Prepared ty)}
    {fallback : Val context ty} {rest : Val context (.real .all)} (total : ty.total = true)
    (rowsPure : Core.Pure rows) (fallbackPure : Core.Pure fallback) (restPure : Core.Pure rest) :
    Core.Pure (pickCode rows fallback rest) := by
  refine Bool.and_eq_true_iff.mpr ⟨?_, Bool.and_eq_true_iff.mpr ⟨rfl, ?_⟩⟩
  · simp [total]
  · exact Surface.Derived.List.foldValue_pure
      (by
        simp only [Core.Pure] at restPure
        simp [Core.Pure, Ty.total_step, Phrase.admitted, Phrase.admitted_rename,
          total, restPure])
      (by
        simp only [Core.Pure] at fallbackPure
        simp [Core.Pure, Phrase.admitted, fallbackPure])
      rowsPure

/-- A real of the `.all` domain, as code evaluates one. -/
abbrev AllReal : Type := (Ty.real .all).denote base

/-- One step of the pick's fold, as a function. -/
noncomputable def pickStep {β : Type} (rest : Carrier) (entry : (β × NNReal) × NNReal)
    (state : β × AllReal) : β × AllReal :=
  (bif base.lt state.2.val rest then entry.1.1 else state.1,
    ⟨NNReal.toReal entry.1.2, base.in_all _⟩)

/-- The pick's initial state, as a function. -/
noncomputable def pickStart {β : Type} (fallback : β) : β × AllReal :=
  (fallback, ⟨base.rat (-1), base.in_all _⟩)

/-- The pick evaluates to its fold over the decoded table. -/
theorem pickCode_eval {context : Ctx} {ty : Ty} {rows : Val context (Prepared ty)}
    {fallback : Val context ty} {rest : Val context (.real .all)} (total : ty.total = true)
    (rowsPure : Core.Pure rows) (fallbackPure : Core.Pure fallback) (restPure : Core.Pure rest)
    (input : Env base context) :
    (pickCode rows fallback rest).eval base
        (pickCode_pure total rowsPure fallbackPure restPure) input =
      ((Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsPure input)).foldr
        (pickStep (rest.eval base restPure input).val)
        (pickStart (fallback.eval base fallbackPure input))).1 := by
  unfold pickCode pickStepCode
  simp only [phrase_eval]
  rw [Surface.Derived.ListLaw.eval_listFold base _ input]
  refine congrArg Prod.fst (congrFun (congr (congrArg (fun f => List.foldr f) ?_) ?_) _)
  · funext entry state
    simp only [phrase_eval, Var.get, Phrase.eval_rename, JDen.comap, Renaming.eval_skip,
      Renaming.eval_weaken, UnaryOp.eval, BinaryOp.eval,
      ↓Val.eval_ite, pickStep, cond, Ty.share]
    rfl
  · simp only [phrase_eval, LiteralForm.denote, pickStart]



private theorem realLt_of_lt {left right : Carrier} (below : Dedekind.lt left right) :
    base.lt left right = true := by
  show boolIndicator (fun value => Dedekind.lt value right) left = true
  simp only [boolIndicator, decide_eq_true_eq]
  exact below

private theorem realLt_of_not_lt {left right : Carrier} (above : ¬Dedekind.lt left right) :
    base.lt left right = false := by
  show boolIndicator (fun value => Dedekind.lt value right) left = false
  simp only [boolIndicator, decide_eq_false_iff_not]
  exact above

private theorem pick_total {β : Type} (rest : Carrier) (start : β × AllReal) (row : β × NNReal)
    (tail : List (β × NNReal)) :
    ((prepare (row :: tail)).foldr (pickStep rest) start).2.val =
      NNReal.toReal (mass (row :: tail)) := by
  change NNReal.toReal (NNReal.add row.2 (preparedMass (prepare tail))) = _
  rw [preparedMass_prepare]
  rfl

open Classical in
private theorem pick_lane {β : Type} (rest level : Carrier) (fallback : β)
    (ahead : Dedekind.lt (base.rat (-1)) rest) :
    ∀ (rows : List (β × NNReal)) (offset : NNReal) (last : β × NNReal), rows ≠ [] →
      Dedekind.add rest level = Dedekind.add (NNReal.toReal offset) (NNReal.toReal (mass rows)) →
      ((prepare rows).foldr (pickStep rest) (pickStart fallback)).1 =
        (pickLane Prod.snd NNReal.toReal level offset rows last).1
  | [], _, _, nonempty, _ => absurd rfl nonempty
  | [row], _, _, _, _ => by
      show (bif base.lt (base.rat (-1)) rest then row.1 else fallback) = row.1
      rw [realLt_of_lt ahead]
      rfl
  | row :: next :: tail, offset, last, _, balance => by
      have nextBalance : Dedekind.add rest level =
          Dedekind.add (NNReal.toReal (NNReal.add offset row.2))
            (NNReal.toReal (mass (next :: tail))) := by
        rw [NNReal.toReal_add, Dedekind.add_assoc]
        exact balance
      have inner := pick_lane rest level fallback ahead (next :: tail) (NNReal.add offset row.2) last
        (List.cons_ne_nil _ _) nextBalance
      have reached := pick_total rest (pickStart fallback) next tail
      change (bif base.lt ((prepare (next :: tail)).foldr (pickStep rest) (pickStart fallback)).2.val rest
          then row.1 else ((prepare (next :: tail)).foldr (pickStep rest) (pickStart fallback)).1) =
        (if Dedekind.lt level (NNReal.toReal (NNReal.add offset row.2)) then row
          else pickLane Prod.snd NNReal.toReal level (NNReal.add offset row.2) (next :: tail) last).1
      have below_iff : Dedekind.lt (NNReal.toReal (mass (next :: tail))) rest ↔
          Dedekind.lt level (NNReal.toReal (NNReal.add offset row.2)) := by
        rw [← Dedekind.add_lt_add_right_iff (shift := level), nextBalance,
          Dedekind.add_comm (NNReal.toReal (mass (next :: tail))) level, Dedekind.add_lt_add_right_iff]
      rw [reached]
      by_cases below : Dedekind.lt level (NNReal.toReal (NNReal.add offset row.2))
      · rw [ite_eq_left below, realLt_of_lt (below_iff.mpr below)]
        rfl
      · rw [ite_eq_right below, realLt_of_not_lt (fun h => below (below_iff.mp h))]
        exact inner

private theorem pickLane_map {ι κ : Type} (share : κ → NNReal) (bound : NNReal → Carrier) (point : Carrier)
    (label : ι → κ) :
    ∀ (lanes : List ι) (offset : NNReal) (fallback : ι),
      pickLane share bound point offset (lanes.map label) (label fallback) =
        label (pickLane (fun lane => share (label lane)) bound point offset lanes fallback)
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | lane :: next :: rest, offset, fallback => by
      simp only [List.map_cons, pickLane]
      split
      · rfl
      · exact pickLane_map share bound point label (next :: rest) _ fallback


open Distributions.Categorical.Runtime Distributions.Categorical.Runtime.Law in
private theorem decodeValue_lane {β : Type} (rows : List (β × NNReal)) (fallback : β)
    [NeZero (rows.map Prod.snd).length] (point : UnitInterval)
    (nonzero : mass rows ≠ NNReal.zero) :
    decode rows fallback (decodeValue (rows.map Prod.snd) point) =
      (pickLane Prod.snd NNReal.toReal (Dedekind.mul point.val (NNReal.toReal (mass rows)))
        NNReal.zero rows
        ((rows.map Prod.fst).getD (lastLane (rows.map Prod.snd)).val fallback,
          (rows.map Prod.snd).get (lastLane (rows.map Prod.snd)))).1 := by
  let weights := rows.map Prod.snd
  have total : Code.total weights = mass rows := rfl
  have positive : signValue weights = true := signValue_positive (by rw [total]; exact nonzero)
  have start : (summaryValue weights).2 - 1 = (lastLane weights).val := by
    rw [summaryValue_eq]
    rfl
  have above : ¬Dedekind.lt
      (Dedekind.mul point.val (NNReal.toReal (readTotalValue true weights)))
      (NNReal.toReal ((NNReal.ofRat 0 (by decide)))) := by
    rw [NNReal.ofRat_zero, NNReal.toReal_zero]
    exact fun below =>
      Dedekind.not_le_of_lt below
        (Dedekind.mul_nonnegative point.property.1 (readTotalValue _ weights).property)
  have scanned := scan_pick weights.get Fin.val _ true (List.finRange weights.length)
    0 (NNReal.ofRat 0 (by decide)) (lastLane weights) (Lanes.fin weights.length).nonempty
    (by
      rw [List.length_finRange]
      exact List.ext_getElem (by simp) fun _ _ _ => by simp)
    (by simp [lastLane]) above
  have gotten : (List.finRange weights.length).map weights.get = weights :=
    List.ext_getElem (by simp) fun _ _ _ => by simp
  rw [gotten] at scanned
  have decoded : decodeValue weights point =
      (weights.reverse.foldr
        (stepValue (Dedekind.mul point.val (NNReal.toReal (readTotalValue true weights))) true)
        ((0, (NNReal.ofRat 0 (by decide))), (summaryValue weights).2 - 1)).2 := by
    show (weights.reverse.foldr
      (stepValue
        (Dedekind.mul point.val (NNReal.toReal (readTotalValue (signValue weights) weights)))
        (signValue weights))
      ((0, (NNReal.ofRat 0 (by decide))), (summaryValue weights).2 - 1)).2 = _
    rw [positive]
  let label : Fin weights.length → β × NNReal := fun lane =>
    ((rows.map Prod.fst).getD lane.val fallback, weights.get lane)
  have labelled : (List.finRange weights.length).map label = rows := by
    refine List.ext_getElem (by simp [weights]) fun index _ inside => ?_
    simp [label, weights, List.getElem?_eq_getElem inside]
  rw [decoded, List.foldr_reverse, start, scanned, readTotalValue_true, total, NNReal.ofRat_zero]
  change (label (pickLane (fun lane => (label lane).2) NNReal.toReal _ NNReal.zero
    (List.finRange weights.length) (lastLane weights))).1 = _
  rw [← pickLane_map Prod.snd NNReal.toReal _ label, labelled]

/-- At positive total, the pick at level `T - u·T` is the categorical decoder's
outcome at `u`, at every point. -/
theorem pick_decode {β : Type} (rows : List (β × NNReal)) (fallback : β) (point : UnitInterval)
    (nonzero : mass rows ≠ NNReal.zero) :
    ((prepare rows).foldr
        (pickStep (Dedekind.sub (NNReal.toReal (mass rows))
          (Dedekind.mul point.val (NNReal.toReal (mass rows)))))
        (pickStart fallback)).1 =
      decode rows fallback (Distributions.Categorical.Runtime.Law.decodeValue (rows.map Prod.snd) point) := by
  have nonempty : rows ≠ [] := by
    rintro rfl
    exact nonzero rfl
  haveI : NeZero (rows.map Prod.snd).length :=
    ⟨by simpa using nonempty⟩
  rw [decodeValue_lane rows fallback point nonzero]
  have mass_nonneg : Dedekind.le Dedekind.zero (NNReal.toReal (mass rows)) := (mass rows).property
  have lower := point.property.1
  have upper := point.property.2
  have scaled := Dedekind.mul_nonnegative (show Dedekind.le Dedekind.zero
    (Dedekind.sub Dedekind.one point.val) by real_grind) mass_nonneg
  have negative : base.rat (-1) = Dedekind.neg (Dedekind.selection.ofRat 1) := Dedekind.ofRat_neg 1
  exact pick_lane _ _ fallback (by rw [negative]; real_grind) rows NNReal.zero _ nonempty
    (by rw [NNReal.toReal_zero]; real_grind)


private theorem preparedVar_pure {context : Ctx} {ty : Ty} (total : ty.total = true) :
    Core.Pure (.var (.tail .head) : Val (.real .unitInterval :: Prepared ty :: context) (Prepared ty)) := by
  simp [Core.Pure, Phrase.admitted, Ty.total_step, Fields.total_step, FieldList.total_step, total]

theorem restCode_pure {context : Ctx} {ty : Ty} (total : ty.total = true) :
    Core.Pure (restCode (context := context) (ty := ty)) := by
  have read := preparedMassCode_pure total (preparedVar_pure (context := context) total)
  simp only [Core.Pure] at read ⊢
  simp [restCode, Phrase.admitted, read, Ty.total_step]

/-- The level reads the table's total through its head. -/
theorem restCode_eval {context : Ctx} {ty : Ty} (total : ty.total = true)
    (point : UnitInterval) (rows : List (ty.denote base × NNReal)) (input : Env base context) :
    ((restCode (context := context) (ty := ty)).eval base (restCode_pure total)
        (point, Surface.Derived.ListLaw.denoteEncode base
          (.product (.product ty (.real .nonneg)) (.real .nonneg)) (prepare rows), input)).val =
      Dedekind.sub (NNReal.toReal (mass rows)) (Dedekind.mul point.val (NNReal.toReal (mass rows))) := by
  have read := preparedMassCode_eval total (preparedVar_pure (context := context) total)
    (point, Surface.Derived.ListLaw.denoteEncode base
      (.product (.product ty (.real .nonneg)) (.real .nonneg)) (prepare rows), input)
  simp only [phrase_eval, Var.get, Surface.Derived.ListLaw.denoteDecode_encode,
    preparedMass_prepare] at read
  simp only [restCode, phrase_eval, Var.get, UnaryOp.eval, BinaryOp.eval, read]
  rfl

private theorem samplerReturn_pure {context : Ctx} {ty : Ty} {fallback : Val context ty}
    (total : ty.total = true) (pure : Core.Pure fallback) :
    Core.Pure (samplerReturn fallback) :=
  pickCode_pure total (preparedVar_pure total)
    (by simp [Core.Pure, Phrase.admitted_rename, pure])
    (restCode_pure total)

open Meaning.Safe.FirstOrder in
theorem samplerMeaning {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    (result : FirstOrder ty) (fallback : ChurchValue environment result) :
    FirstOrderInterpretation
      (FirstOrderContext.cons (.list (.product (.product result (.real .nonneg)) (.real .nonneg)))
        environment)
      result (samplerCode fallback.value) :=
  (show FirstOrderInterpretation _ (FirstOrder.real .unitInterval) Uniform
      from ⟨Meaning.Safe.prim _ Meaning.Safe.argsNil⟩).bind
    (FirstOrderInterpretation.ret (samplerReturn_pure result.total fallback.evidence.pure))

open Meaning.Safe.FirstOrder in
/-- At positive total the sampler draws the table's categorical law, decoded
against the original rows. A categorical draw has no law to match at zero
total, so the premise is the precondition of the statement. -/
theorem sampler_kernel {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    (result : FirstOrder ty) (fallback : ChurchValue environment result)
    (meaning : FirstOrderInterpretation
      (FirstOrderContext.cons (.list (.product (.product result (.real .nonneg)) (.real .nonneg)))
        environment)
      result (samplerCode fallback.value))
    (rows : List (ty.denote base × NNReal)) (input : Env base context)
    (nonzero : mass rows ≠ NNReal.zero) :
    meaning.kernel
        (Surface.Derived.ListLaw.denoteEncode base
            (.product (.product ty (.real .nonneg)) (.real .nonneg)) (prepare rows),
          input) =
      (Distributions.Categorical.Runtime.Code.law (rows.map Prod.snd)).map
        (decode rows (fallback.eval input)) (MeasurableMap.from_discrete result.space _) := by
  have selectPure := samplerReturn_pure result.total fallback.evidence.pure
  let table : Env base (Prepared ty :: context) :=
    (Surface.Derived.ListLaw.denoteEncode base
      (.product (.product ty (.real .nonneg)) (.real .nonneg)) (prepare rows), input)
  have measurable : MeasurableMap (FirstOrder.real .unitInterval).space result.space
      (fun point => (samplerReturn fallback.value).eval base selectPure (point, table)) :=
    MeasurableMap.comp
      (Meaning.Measurable.Evidence.valueMeasurable
        (FirstOrderContext.cons (FirstOrder.real .unitInterval)
          (FirstOrderContext.cons
            (.list (.product (.product result (.real .nonneg)) (.real .nonneg))) environment))
        result _ selectPure)
      (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ table))
  refine (FirstOrderInterpretation.kernel_bind_ret (FirstOrder.real .unitInterval) selectPure meaning
    (FirstOrderInterpretation.ret selectPure) table measurable).trans ?_
  rw [FirstOrderInterpretation.kernel_uniform_apply]
  refine (Measure.map_congr_function _ measurable
    (MeasurableMap.comp (MeasurableMap.from_discrete result.space (decode rows (fallback.eval input)))
      (Distributions.Categorical.Runtime.Law.decodeValue_measurable (rows.map Prod.snd))) (funext fun point => ?_)).trans ?_
  · unfold samplerReturn
    rw [pickCode_eval result.total (preparedVar_pure result.total)
      (by simp [Core.Pure, Phrase.admitted_rename,
        fallback.evidence.pure]) (restCode_pure result.total) (point, table)]
    simp only [phrase_eval, Var.get, Phrase.eval_rename, JDen.comap, Renaming.eval_skip,
      Renaming.eval_weaken, table,
      Surface.Derived.ListLaw.denoteDecode_encode]
    rw [restCode_eval result.total point rows input]
    exact pick_decode rows (fallback.eval input) point nonzero
  · rw [← Distributions.Categorical.Runtime.Law.map_decode _ (Distributions.Categorical.Runtime.Law.decodeValue_measurable _)]
    exact (Measure.map_comp _ _ _ _ _).symm

/-- Sampling a draw that matches the decoded categorical law at positive total,
and returning the table total, is properly weighted for every nonnegative
measurable test. At zero total the returned weight is zero, so the draw is not
read there.

`probability` requires `draw` to have mass one even when the table total is
zero. `drawn` requires agreement with the decoded categorical distribution only
when the total is nonzero. The conclusion concerns the pushforward of `draw`
that pairs each outcome with `mass rows`. `ProperlyWeighted` says its expected
weight times every measurable nonnegative observable equals the observable's
integral against the table's unnormalized weighted-point measure. The result
allows empty lists and repeated outcomes. -/
theorem properlyWeighted {β : Type} (space : Space β) (rows : List (β × NNReal)) (fallback : β)
    {draw : Measure space} (probability : Measure.IsProbability draw)
    (drawn : mass rows ≠ NNReal.zero →
      draw = (Distributions.Categorical.Runtime.Code.law (rows.map Prod.snd)).map
        (decode rows fallback) (MeasurableMap.from_discrete space _)) :
    ProperlyWeighted (measure space rows)
      (draw.map (fun outcome => (outcome, mass rows))
        (Exact.Measurable.constantPair_measurable space (mass rows))) := by
  apply normalized_properlyWeighted probability (mass rows) (measure_univ space rows)
  intro nonzero
  exact (drawn nonzero).trans (normalized space rows fallback _)

section Law

/-- First-order carrier witness for a prepared runtime row table. -/
abbrev preparedOrder {ty : Ty} (result : FirstOrder ty) : FirstOrder (Prepared ty) :=
  .list (.product (.product result (.real .nonneg)) (.real .nonneg))

private theorem listDecode_map_toAtomic {ty : Ty} (element : FirstOrder ty)
    (semantic : (Meaning.Space.Types.space (.list ty)).Carrier) :
    (Meaning.FirstOrder.List.decode semantic).map
        (Meaning.Space.Comparison.toAtomic element) =
      Surface.Derived.ListLaw.denoteDecode base ty
        (Meaning.Space.Comparison.toAtomic (.list element) semantic) := by
  have related : Meaning.Space.Relation.Related (.list ty) semantic
      (Meaning.Space.Comparison.toAtomic (.list element) semantic) :=
    (Meaning.FirstOrder.Values.related_iff_toAtomic (.list element) semantic _).mpr rfl
  have lifted := Meaning.Space.Relation.related_list semantic _ related
  generalize Meaning.FirstOrder.List.decode semantic = lhs at lifted ⊢
  generalize Surface.Derived.ListLaw.denoteDecode base ty
    (Meaning.Space.Comparison.toAtomic (.list element) semantic) = rhs at lifted ⊢
  induction lifted with
  | nil => rfl
  | cons head tail ih =>
      rw [List.map_cons, (Meaning.FirstOrder.Values.related_iff_toAtomic element _ _).mp head, ih]

/-- Reading the head total of a prepared table at any environment, without a
first-order context premise. -/
@[trust_claim] theorem preparedMassCode_meaning {context : Ctx} {ty : Ty} (result : FirstOrder ty)
    {rows : Val context (Prepared ty)} (pure : Core.Pure rows)
    (input : (Meaning.Space.Types.environment context).Carrier) :
    Meaning.Safe.Meaning.meaning (preparedMassCode rows)
        (Meaning.Safe.of_pure (preparedMassCode_pure result.total pure) _) input =
      preparedMass
        (Surface.Derived.ListLaw.denoteDecode base
          (.product (.product ty (.real .nonneg)) (.real .nonneg))
          (Meaning.Space.Comparison.toAtomic (preparedOrder result)
            (Meaning.Safe.Meaning.meaning rows (Meaning.Safe.of_pure pure _) input))) := by
  let entryOrder : FirstOrder (.product (.product ty (.real .nonneg)) (.real .nonneg)) :=
    .product (.product result (.real .nonneg)) (.real .nonneg)
  have rowsSafe : Meaning.Safe rows Set.univ := Meaning.Safe.of_pure pure _
  have viewPure : Core.Pure (Phrase.listView rows) := Surface.Derived.List.viewValue_pure pure
  have viewSafe : Meaning.Safe (Phrase.listView rows) Set.univ :=
    Meaning.Safe.of_pure viewPure _
  have leftSafe : Meaning.Safe
      (.rat .nonneg ⟨0, rfl⟩ : Val (.unit :: context) (.real .nonneg)) Set.univ :=
    Meaning.Safe.of_pure rfl _
  have rightPure : Core.Pure
      (.projectSecond (.projectFirst (.projectFirst (.var .head))) :
        Val ((.product (.product (.product ty (.real .nonneg)) (.real .nonneg))
          (Prepared ty)) :: context) (.real .nonneg)) := by
    simp [Core.Pure, Phrase.admitted, Ty.total_step, Fields.total_step, FieldList.total_step,
      result.total]
  have rightSafe : Meaning.Safe
      (.projectSecond (.projectFirst (.projectFirst (.var .head))) :
        Val ((.product (.product (.product ty (.real .nonneg)) (.real .nonneg))
          (Prepared ty)) :: context) (.real .nonneg)) Set.univ :=
    Meaning.Safe.of_pure rightPure _
  rw [← listDecode_map_toAtomic entryOrder (Meaning.Safe.Meaning.meaning rows rowsSafe input)]
  refine (Meaning.Safe.Values.valueSumCases_apply _ _ _ _ viewSafe leftSafe rightSafe input).trans ?_
  rw [Meaning.Space.Operations.sumCases_apply,
    Meaning.Safe.Values.listView_apply rows viewSafe rowsSafe input]
  cases Meaning.FirstOrder.List.decode (Meaning.Safe.Meaning.meaning rows rowsSafe input) with
  | nil =>
      dsimp only
      exact (Meaning.Safe.Rules.literal_apply (.real .nonneg) ⟨0, rfl⟩ leftSafe ((), input)).trans
        NNReal.ofRat_zero
  | cons head tail =>
      dsimp only
      simp (disch := safe) only [meaning_simps]
      rfl

/-- The remaining level `T - u·T` at any environment. -/
@[trust_claim] theorem restCode_meaning {context : Ctx} {ty : Ty} (result : FirstOrder ty)
    (point : UnitInterval) (table : (Meaning.Space.Types.space (Prepared ty)).Carrier)
    (rows : List (ty.denote base × NNReal))
    (input : (Meaning.Space.Types.environment context).Carrier)
    (tableEq : Meaning.Space.Comparison.toAtomic (preparedOrder result) table =
      Surface.Derived.ListLaw.denoteEncode base
        (.product (.product ty (.real .nonneg)) (.real .nonneg)) (prepare rows)) :
    (Meaning.Safe.Meaning.meaning (restCode (context := context) (ty := ty))
        (Meaning.Safe.of_pure (restCode_pure result.total) _) (point, table, input)).val =
      Dedekind.sub (NNReal.toReal (mass rows))
        (Dedekind.mul point.val (NNReal.toReal (mass rows))) := by
  have varPure := preparedVar_pure (context := context) result.total
  have read := preparedMassCode_meaning
    (context := .real .unitInterval :: Prepared ty :: context) result varPure
    ((point, table, input) :
      (Meaning.Space.Types.environment (.real .unitInterval :: Prepared ty :: context)).Carrier)
  rw [Meaning.Safe.Values.var_apply] at read
  change Meaning.Safe.Meaning.meaning (preparedMassCode (.var (.tail .head))) _
      ((point, table, input) :
        (Meaning.Space.Types.environment (.real .unitInterval :: Prepared ty :: context)).Carrier) =
    preparedMass (Surface.Derived.ListLaw.denoteDecode base _
      (Meaning.Space.Comparison.toAtomic (preparedOrder result) table)) at read
  rw [tableEq, Surface.Derived.ListLaw.denoteDecode_encode, preparedMass_prepare] at read
  have massPure := preparedMassCode_pure result.total varPure
  have massSafe := Meaning.Safe.of_pure massPure Set.univ
  have realMassPure : Core.Pure (Phrase.unary (.widen (e := .all) (by decide))
      (preparedMassCode (.var (.tail .head) :
        Val (.real .unitInterval :: Prepared ty :: context) (Prepared ty)))) := massPure
  have realMassSafe := Meaning.Safe.of_pure realMassPure Set.univ
  have uRealSafe : Meaning.Safe
      (Phrase.unary (.widen (e := .all) (by decide))
        (.var .head : Val (.real .unitInterval :: Prepared ty :: context) (.real .unitInterval)))
      Set.univ :=
    Meaning.Safe.of_pure rfl _
  have prodPure : Core.Pure
      (Phrase.binary (.mul (d := .all) (e := .all) rfl)
        (Phrase.unary (.widen (e := .all) (by decide)) (.var .head))
        (Phrase.unary (.widen (e := .all) (by decide))
          (preparedMassCode (.var (.tail .head) :
            Val (.real .unitInterval :: Prepared ty :: context) (Prepared ty))))) := by
    simp only [Core.Pure] at massPure ⊢
    simp [Phrase.admitted, Ty.total, massPure]
  have prodSafe := Meaning.Safe.of_pure prodPure Set.univ
  have eq := Meaning.Safe.Values.binary_apply .sub _ _
    (Meaning.Safe.of_pure (restCode_pure result.total) _) realMassSafe prodSafe (point, table, input)
  rw [Meaning.Safe.Values.binary_apply (.mul (d := .all) (e := .all) rfl) _ _ prodSafe uRealSafe realMassSafe,
    Meaning.Safe.Values.unary_apply (.widen (e := .all) (by decide)) _ realMassSafe massSafe,
    Meaning.Safe.Values.unary_apply (.widen (e := .all) (by decide)) _ uRealSafe (Meaning.Safe.var _),
    Meaning.Safe.Values.var_apply, read] at eq
  exact congrArg Subtype.val eq

private theorem pickFold_toAtomic {ty : Ty} (result : FirstOrder ty)
    (rest : Carrier)
    (entries : List (((Meaning.Space.Types.space ty).Carrier × NNReal) × NNReal))
    (start : (Meaning.Space.Types.space ty).Carrier × AllReal) :
    Meaning.Space.Comparison.toAtomic (.product result (.real .all))
        (entries.foldr
          (fun entry state =>
            (cond (base.lt state.2.val rest) entry.1.1 state.1,
              ⟨NNReal.toReal entry.1.2, base.in_all _⟩))
          start) =
      (entries.map
          (Meaning.Space.Comparison.toAtomic
            (.product (.product result (.real .nonneg)) (.real .nonneg)))).foldr
        (pickStep rest)
        (Meaning.Space.Comparison.toAtomic (.product result (.real .all)) start) := by
  induction entries with
  | nil => rfl
  | cons entry tail ih =>
      simp only [List.foldr_cons, List.map_cons]
      have secondEq :
          (tail.foldr
            (fun entry state =>
              (cond (base.lt state.2.val rest) entry.1.1 state.1,
                ⟨NNReal.toReal entry.1.2, base.in_all _⟩))
            start).2 =
          ((tail.map
            (Meaning.Space.Comparison.toAtomic
              (.product (.product result (.real .nonneg)) (.real .nonneg)))).foldr
            (pickStep rest)
            (Meaning.Space.Comparison.toAtomic (.product result (.real .all)) start)).2 :=
        congrArg Prod.snd ih
      have firstEq :
          Meaning.Space.Comparison.toAtomic result
            (tail.foldr
              (fun entry state =>
                (cond (base.lt state.2.val rest) entry.1.1 state.1,
                  ⟨NNReal.toReal entry.1.2, base.in_all _⟩))
              start).1 =
          ((tail.map
            (Meaning.Space.Comparison.toAtomic
              (.product (.product result (.real .nonneg)) (.real .nonneg)))).foldr
            (pickStep rest)
            (Meaning.Space.Comparison.toAtomic (.product result (.real .all)) start)).1 :=
        congrArg Prod.fst ih
      let acc := tail.foldr
        (fun entry state =>
          (cond (base.lt state.2.val rest) entry.1.1 state.1,
            ⟨NNReal.toReal entry.1.2, base.in_all _⟩))
        start
      apply Prod.ext
      · change Meaning.Space.Comparison.toAtomic result
            (cond (base.lt acc.2.val rest) entry.1.1 acc.1) =
          cond (base.lt _ rest) (Meaning.Space.Comparison.toAtomic result entry.1.1) _
        have sEq : acc.2 = _ := secondEq
        have fEq : Meaning.Space.Comparison.toAtomic result acc.1 = _ := firstEq
        rw [sEq, ← fEq]
        cases base.lt _ rest <;> rfl
      · rfl

/-- The row picker's global meaning carried to the first-order outcome space, at
any environment. -/
@[trust_claim] theorem pickCode_meaning {context : Ctx} {ty : Ty} (result : FirstOrder ty)
    {rows : Val context (Prepared ty)} {fallback : Val context ty}
    {rest : Val context (.real .all)}
    (rowsPure : Core.Pure rows) (fallbackPure : Core.Pure fallback) (restPure : Core.Pure rest)
    (input : (Meaning.Space.Types.environment context).Carrier) :
    Meaning.Space.Comparison.toAtomic result
        (Meaning.Safe.Meaning.meaning (pickCode rows fallback rest)
          (Meaning.Safe.of_pure (pickCode_pure result.total rowsPure fallbackPure restPure) _)
          input) =
      ((Surface.Derived.ListLaw.denoteDecode base
          (.product (.product ty (.real .nonneg)) (.real .nonneg))
          (Meaning.Space.Comparison.toAtomic (preparedOrder result)
            (Meaning.Safe.Meaning.meaning rows (Meaning.Safe.of_pure rowsPure _) input))).foldr
        (pickStep
          (Meaning.Safe.Meaning.meaning rest (Meaning.Safe.of_pure restPure _) input).val)
        (pickStart
          (Meaning.Space.Comparison.toAtomic result
            (Meaning.Safe.Meaning.meaning fallback (Meaning.Safe.of_pure fallbackPure _) input)))).1 := by
  let entryTy := PreparedEntry ty
  let entryOrder : FirstOrder entryTy := .product (.product result (.real .nonneg)) (.real .nonneg)
  let restHere : Val (PickState ty :: entryTy :: context) (.real .all) :=
    ch% entry, state ⊢ rest
  let below : Val context (.real .all) := ch% -1
  let stepBody := pickStepCode (ty := ty) rest
  let step : Val context (.arrow entryTy (.arrow (PickState ty) (PickState ty))) :=
    ch% fun entry state => stepBody entry state
  have stepPure : Core.Pure step := by
    simp only [Core.Pure] at restPure
    simp [step, stepBody, Core.Pure, Phrase.admitted,
      Phrase.admitted_rename, Ty.total_step, result.total, restPure]
  have initPure : Core.Pure (Phrase.pair fallback below) := by
    simp only [Core.Pure] at fallbackPure
    simp [below, Core.Pure, Phrase.admitted, fallbackPure]
  have foldPure : Core.Pure (Phrase.listFold step (Phrase.pair fallback below) rows) :=
    Surface.Derived.List.foldValue_pure stepPure initPure rowsPure
  have stepBodyPure : Core.Pure stepBody := by
    simp only [Core.Pure] at restPure
    simp [stepBody, Core.Pure, Phrase.admitted, Phrase.admitted_rename,
      Ty.total_step, result.total, restPure]
  have stepSafe := Meaning.Safe.of_pure stepPure Set.univ
  have stepLamSafe : Meaning.Safe (.lam stepBody) Set.univ :=
    Meaning.Safe.lam (Meaning.Safe.of_pure stepBodyPure Set.univ)
  have stepBodySafe := Meaning.Safe.of_pure stepBodyPure Set.univ
  have initSafe := Meaning.Safe.of_pure initPure Set.univ
  have rowsSafe := Meaning.Safe.of_pure rowsPure Set.univ
  have foldSafe := Meaning.Safe.of_pure foldPure Set.univ
  have fallbackSafe := Meaning.Safe.of_pure fallbackPure Set.univ
  have restSafe := Meaning.Safe.of_pure restPure Set.univ
  have restHerePure : Core.Pure restHere :=
    (Phrase.admitted_rename _ _).trans restPure
  have stepEq : ∀ (entry : (Meaning.Space.Types.space entryTy).Carrier)
      (state : (Meaning.Space.Types.space (PickState ty)).Carrier),
      Meaning.Safe.Meaning.meaning step stepSafe input entry state =
        (cond (base.lt state.2.val (Meaning.Safe.Meaning.meaning rest restSafe input).val)
            entry.1.1 state.1,
          ⟨NNReal.toReal entry.1.2, base.in_all _⟩) := by
    intro entry state
    rw [Meaning.Safe.Values.lam_apply (.lam stepBody) stepSafe stepLamSafe input entry,
      Meaning.Safe.Values.lam_apply stepBody stepLamSafe stepBodySafe (entry, input) state]
    have condPure : Core.Pure
        (Phrase.binary (.lt .all) (.projectSecond (.var .head)) restHere :
          Val (PickState ty :: entryTy :: context) .bool) := by
      simp only [Core.Pure] at restHerePure
      simp [Core.Pure, Phrase.admitted, Ty.total_step, result.total, restHerePure]
    have itePure : Core.Pure
        (Phrase.ite (Phrase.binary (.lt .all) (.projectSecond (.var .head)) restHere)
          (.projectFirst (.projectFirst (.var (.tail .head))))
          (.projectFirst (.var .head)) :
          Val (PickState ty :: entryTy :: context) ty) := by
      simp only [Core.Pure] at restHerePure
      simp [Core.Pure, Phrase.admitted, Ty.total_step, result.total, restHerePure]
    have secondPure : Core.Pure
        (Phrase.unary (.widen (by decide))
          (.projectSecond (.projectFirst (.var (.tail .head)))) :
          Val (PickState ty :: entryTy :: context) (.real .all)) := by
      simp [Core.Pure, Phrase.admitted, Ty.total_step, result.total]
    have leftEntryPure : Core.Pure
        (.projectFirst (.projectFirst (.var (.tail .head))) :
          Val (PickState ty :: entryTy :: context) ty) := by
      simp [Core.Pure, Phrase.admitted, Ty.total_step, result.total]
    have stateFirstPure : Core.Pure
        (.projectFirst (.var .head) : Val (PickState ty :: entryTy :: context) ty) := by
      simp [Core.Pure, Phrase.admitted, Ty.total_step, result.total]
    have stateSecondPure : Core.Pure
        (.projectSecond (.var .head) : Val (PickState ty :: entryTy :: context) (.real .all)) := by
      simp [Core.Pure, Phrase.admitted, Ty.total_step, result.total]
    rw [Meaning.Safe.Rules.pair_apply _ _ stepBodySafe
        (Meaning.Safe.of_pure itePure _) (Meaning.Safe.of_pure secondPure _),
      Meaning.Safe.Values.ite_apply _ _ _ (Meaning.Safe.of_pure itePure _)
        (Meaning.Safe.of_pure condPure _) (Meaning.Safe.of_pure leftEntryPure _)
        (Meaning.Safe.of_pure stateFirstPure _),
      Meaning.Safe.Values.binary_apply (.lt .all) _ _ (Meaning.Safe.of_pure condPure _)
        (Meaning.Safe.of_pure stateSecondPure _) (Meaning.Safe.of_pure restHerePure _)]
    have restRead :
        Meaning.Safe.Meaning.meaning restHere (Meaning.Safe.of_pure restHerePure _)
            (state, entry, input) =
          Meaning.Safe.Meaning.meaning rest restSafe input := by
      exact Meaning.Safe.Meaning.rename_at rest restSafe _ (Meaning.Safe.of_pure restHerePure _)
        (state, entry, input) input (fun _ => rfl)
    rw [restRead]
    simp (disch := safe) only [meaning_simps]
    rfl
  have unfolded :
      Meaning.Safe.Meaning.meaning (pickCode rows fallback rest)
          (Meaning.Safe.of_pure (pickCode_pure result.total rowsPure fallbackPure restPure) _) input =
        ((Meaning.FirstOrder.List.decode (Meaning.Safe.Meaning.meaning rows rowsSafe input)).foldr
          (fun (entry : (Meaning.Space.Types.space entryTy).Carrier)
              (state : (Meaning.Space.Types.space (PickState ty)).Carrier) =>
            (cond (base.lt state.2.val (Meaning.Safe.Meaning.meaning rest restSafe input).val)
                entry.1.1 state.1,
              (⟨NNReal.toReal entry.1.2, base.in_all _⟩ : AllReal)))
          (Meaning.Safe.Meaning.meaning fallback fallbackSafe input,
            (⟨base.rat (-1), base.in_all _⟩ : AllReal))).1 := by
    change Meaning.Safe.Meaning.meaning
        (Phrase.projectFirst (Phrase.listFold step (Phrase.pair fallback below) rows))
        (Meaning.Safe.projectFirst foldSafe) input = _
    rw [Meaning.Safe.Rules.projectFirst_apply _ _ foldSafe,
      Meaning.Safe.Values.listFold_apply step (Phrase.pair fallback below) rows foldSafe
        stepSafe initSafe rowsSafe input]
    refine congrArg Prod.fst ?_
    have fnEq : (fun head restState => Meaning.Safe.Meaning.meaning step stepSafe input head restState) =
        fun (entry : (Meaning.Space.Types.space entryTy).Carrier)
            (state : (Meaning.Space.Types.space (PickState ty)).Carrier) =>
          (cond (base.lt state.2.val (Meaning.Safe.Meaning.meaning rest restSafe input).val)
              entry.1.1 state.1,
            (⟨NNReal.toReal entry.1.2, base.in_all _⟩ : AllReal)) :=
      funext fun entry => funext fun state => stepEq entry state
    rw [fnEq]
    have initEq : Meaning.Safe.Meaning.meaning (Phrase.pair fallback below) initSafe input =
        (Meaning.Safe.Meaning.meaning fallback fallbackSafe input,
          (⟨base.rat (-1), base.in_all _⟩ : AllReal)) := by
      rw [Meaning.Safe.Rules.pair_apply fallback below initSafe fallbackSafe
        (Meaning.Safe.of_pure rfl _)]
      exact Prod.ext rfl (Meaning.Safe.Rules.literal_apply (.real .all) ⟨-1, rfl⟩ _ input)
    rw [initEq]
  rw [unfolded, ← listDecode_map_toAtomic entryOrder (Meaning.Safe.Meaning.meaning rows rowsSafe input)]
  exact congrArg Prod.fst (pickFold_toAtomic result
    (Meaning.Safe.Meaning.meaning rest restSafe input).val
    (Meaning.FirstOrder.List.decode (Meaning.Safe.Meaning.meaning rows rowsSafe input))
    (Meaning.Safe.Meaning.meaning fallback fallbackSafe input,
      ⟨base.rat (-1), base.in_all _⟩))

/-- The prepared-table sampler is safe everywhere at any context. -/
@[trust_claim] theorem samplerCode_safe {context : Ctx} {ty : Ty} {fallback : Val context ty}
    (total : ty.total = true) (fallbackPure : Core.Pure fallback) :
    Meaning.Safe (samplerCode fallback) Set.univ :=
  Meaning.Safe.Meaning.bind_safe Uniform _
    (Meaning.Safe.prim .uniform Meaning.Safe.argsNil)
    (Meaning.Safe.safe_restrict _ (fun _ _ => trivial)
      (Meaning.Safe.ret (Meaning.Safe.of_pure (samplerReturn_pure total fallbackPure) _)))

/-- At positive total, the prepared-table sampler draws the table's categorical
law decoded against the original rows, at any environment without a first-order
context premise. -/
@[trust_claim] theorem samplerCode_lawMeasure {context : Ctx} {ty : Ty}
    (result : FirstOrder ty) {fallback : Val context ty} (fallbackPure : Core.Pure fallback)
    (safe : Meaning.Safe (samplerCode fallback) Set.univ)
    (table : (Meaning.Space.Types.space (Prepared ty)).Carrier)
    (rows : List (ty.denote base × NNReal))
    (input : (Meaning.Space.Types.environment context).Carrier)
    (tableEq : Meaning.Space.Comparison.toAtomic (preparedOrder result) table =
      Surface.Derived.ListLaw.denoteEncode base
        (.product (.product ty (.real .nonneg)) (.real .nonneg)) (prepare rows))
    (nonzero : mass rows ≠ NNReal.zero) :
    Meaning.FirstOrder.Values.lawMeasure .prob result
        (Meaning.Safe.Meaning.meaning (samplerCode fallback) safe (table, input)) =
      (Distributions.Categorical.Runtime.Code.law (rows.map Prod.snd)).map
        (decode rows
          (Meaning.Space.Comparison.toAtomic result
            (Meaning.Safe.Meaning.meaning fallback (Meaning.Safe.of_pure fallbackPure _) input)))
        (MeasurableMap.from_discrete result.space _) := by
  let pickVal := samplerReturn fallback
  let fallbackHere : (context, Prepared ty, 𝕀) ⊢ ty := ch% _, _ ⊢ fallback
  have pickPure : Core.Pure pickVal := samplerReturn_pure result.total fallbackPure
  have pickSafe : Meaning.Safe pickVal Set.univ := Meaning.Safe.of_pure pickPure _
  have retSafe : Meaning.Safe (.ret pickVal) Set.univ := Meaning.Safe.ret pickSafe
  have uniformSafe : Meaning.Safe (Uniform (context := Prepared ty :: context)) Set.univ :=
    Meaning.Safe.prim .uniform Meaning.Safe.argsNil
  have fallbackSafe := Meaning.Safe.of_pure fallbackPure Set.univ
  have fallbackHerePure : Core.Pure fallbackHere :=
    (Phrase.admitted_rename _ _).trans fallbackPure
  let fallbackVal := Meaning.Space.Comparison.toAtomic result
    (Meaning.Safe.Meaning.meaning fallback fallbackSafe input)
  let kernelHom : Probability.QuasiBorel.Hom
      (Meaning.Space.Types.space (.real .unitInterval))
      (Probability.QuasiBorel.SFinite.object (Meaning.Space.Types.space ty)) :=
    Probability.QuasiBorel.Hom.comp
      (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space ty))
      (Probability.QuasiBorel.Hom.comp (Meaning.Safe.Meaning.meaning (.ret pickVal) retSafe)
        (Probability.QuasiBorel.Space.pair
          (Probability.QuasiBorel.Hom.identity _)
          (Probability.QuasiBorel.Hom.constant _ _ (table, input))))
  have pointEq : ∀ point : UnitInterval,
      Meaning.Space.Comparison.toAtomic result
          (Meaning.Safe.Meaning.meaning pickVal pickSafe (point, table, input)) =
        decode rows fallbackVal
          (Distributions.Categorical.Runtime.Law.decodeValue (rows.map Prod.snd) point) := by
    intro point
    unfold pickVal samplerReturn
    rw [pickCode_meaning result (preparedVar_pure result.total) fallbackHerePure
        (restCode_pure result.total) (point, table, input)]
    rw [Meaning.Safe.Values.var_apply]
    change ((Surface.Derived.ListLaw.denoteDecode base _
        (Meaning.Space.Comparison.toAtomic (preparedOrder result) table)).foldr
      (pickStep (Meaning.Safe.Meaning.meaning restCode _ (point, table, input)).val)
      (pickStart (Meaning.Space.Comparison.toAtomic result
        (Meaning.Safe.Meaning.meaning fallbackHere
          (Meaning.Safe.of_pure fallbackHerePure _) (point, table, input))))).1 = _
    rw [tableEq, Surface.Derived.ListLaw.denoteDecode_encode,
      restCode_meaning result point table rows input tableEq,
      Meaning.Safe.Meaning.rename_at fallback fallbackSafe _
        (Meaning.Safe.of_pure fallbackHerePure _) (point, table, input) input (fun _ => rfl)]
    exact pick_decode rows fallbackVal point nonzero
  have uniformRead : Meaning.FirstOrder.Values.lawMeasure .prob (.real .unitInterval)
      (Meaning.Safe.Meaning.meaning (Uniform (context := Prepared ty :: context)) uniformSafe
        (table, input)) = uniform01 := by
    rw [Meaning.FirstOrder.Values.lawMeasure_eq]
    have uEq : Meaning.Safe.Meaning.meaning (Uniform (context := Prepared ty :: context))
        uniformSafe (table, input) = Meaning.Space.Primitive.uniformLaw :=
      Meaning.Safe.Rules.prim_apply .uniform .argsNil uniformSafe Meaning.Safe.argsNil (table, input)
    rw [uEq]
    exact Meaning.Space.Primitive.uniformLaw_toGiry
  apply Measure.ext
  intro region measurable
  rw [Meaning.FirstOrder.Values.lawMeasure_eq]
  have bindEq : Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space ty)
      (Meaning.Safe.Meaning.meaning (samplerCode fallback) safe (table, input)) =
      Probability.QuasiBorel.SFinite.bind
        (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space (.real .unitInterval))
          (Meaning.Safe.Meaning.meaning (Uniform (context := Prepared ty :: context)) uniformSafe
            (table, input)))
        kernelHom :=
    Meaning.Safe.Meaning.bind_embed_everywhere (Uniform (context := Prepared ty :: context))
      (.ret pickVal) safe uniformSafe retSafe (table, input)
  have preimageMeas : (Meaning.Space.Types.space ty).toMeasurable.Measurable
      (Set.preimage (Meaning.Space.Comparison.toAtomic result) region) :=
    Meaning.FirstOrder.Values.toAtomic_measurable result measurable
  rw [bindEq, Measure.map_apply _ _ (Meaning.FirstOrder.Values.toAtomic_measurable result) measurable,
    Probability.QuasiBorel.SFinite.bind_val,
    Measure.bind_apply _ _ @preimageMeas]
  have step1 := Meaning.FirstOrder.Values.lintegral_embed (.real .unitInterval)
    (Meaning.Safe.Meaning.meaning (Uniform (context := Prepared ty :: context)) uniformSafe (table, input))
    kernelHom @preimageMeas
  refine step1.trans ?_
  rw [uniformRead]
  have integrandEq :
      (fun point : UnitInterval =>
        (kernelHom (Meaning.Space.Comparison.ofAtomic (.real .unitInterval) point)).val
          (Set.preimage (Meaning.Space.Comparison.toAtomic result) region)) =
      fun point : UnitInterval =>
        Measure.dirac result.space
          (decode rows fallbackVal
            (Distributions.Categorical.Runtime.Law.decodeValue (rows.map Prod.snd) point))
          region := by
    funext point
    show (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space ty)
        (Meaning.Safe.Meaning.meaning (.ret pickVal) retSafe (point, table, input))).val
          (Set.preimage (Meaning.Space.Comparison.toAtomic result) region) = _
    rw [Meaning.Safe.Rules.ret_everywhere_of pickVal retSafe pickSafe (point, table, input),
      Meaning.Space.Laws.embed_unit, Probability.QuasiBorel.SFinite.pure_val]
    change Measure.dirac _ (Meaning.Safe.Meaning.meaning pickVal pickSafe (point, table, input))
        (Set.preimage (Meaning.Space.Comparison.toAtomic result) region) = _
    rw [← Measure.map_apply _ _ (Meaning.FirstOrder.Values.toAtomic_measurable result) measurable,
      Measure.map_dirac, pointEq point]
  refine (lintegral_congr uniform01 fun point => congrFun integrandEq point).trans ?_
  have decodedMeas : MeasurableMap (FirstOrder.real .unitInterval).space result.space
      (fun point => decode rows fallbackVal
        (Distributions.Categorical.Runtime.Law.decodeValue (rows.map Prod.snd) point)) :=
    MeasurableMap.comp (MeasurableMap.from_discrete result.space (decode rows fallbackVal))
      (Distributions.Categorical.Runtime.Law.decodeValue_measurable (rows.map Prod.snd))
  have diracIntegral :
      lintegral uniform01 (fun point =>
        Measure.dirac result.space
          (decode rows fallbackVal
            (Distributions.Categorical.Runtime.Law.decodeValue (rows.map Prod.snd) point))
          region) =
      (uniform01.map
        (fun point => decode rows fallbackVal
          (Distributions.Categorical.Runtime.Law.decodeValue (rows.map Prod.snd) point))
        decodedMeas) region :=
    (Measure.bind_apply uniform01 (Kernel.deterministic _ decodedMeas) measurable).symm.trans
      (congrArg (fun m : Measure result.space => m region)
        (Measure.bind_deterministic uniform01 _ decodedMeas))
  rw [diracIntegral, ← Distributions.Categorical.Runtime.Law.map_decode (rows.map Prod.snd)
      (Distributions.Categorical.Runtime.Law.decodeValue_measurable (rows.map Prod.snd)),
    Measure.map_comp]

/-- Runtime table certificate at every environment in `context`, stated directly
on the general quasi-Borel law without a `FirstOrderContext` premise. -/
structure CertificateAt {context : Ctx} {ty : Ty} (result : FirstOrder ty)
    {grade : Grade} (source : Code context grade ty) where
  preparation : Val context (Prepared ty)
  preparationPure : Core.Pure preparation
  fallback : Val context ty
  fallbackPure : Core.Pure fallback
  enumerate : (Meaning.Space.Types.environment context).Carrier → List (ty.denote base × NNReal)
  realizes : ∀ input,
    Meaning.Space.Comparison.toAtomic (preparedOrder result)
        (Meaning.Safe.Meaning.meaning preparation (Meaning.Safe.of_pure preparationPure _) input) =
      Surface.Derived.ListLaw.denoteEncode base
        (.product (.product ty (.real .nonneg)) (.real .nonneg)) (prepare (enumerate input))
  sourceSafe : Meaning.Safe source Set.univ
  tableLaw : ∀ input,
    Meaning.FirstOrder.Values.lawMeasure grade result
        (Meaning.Safe.Meaning.meaning source sourceSafe input) =
      measure result.space (enumerate input)

/-- Specialize an every-environment runtime certificate to any first-order
encoding. -/
@[trust_claim] noncomputable def CertificateAt.toCertificate {α : Type} {parameters : Space α}
    {context : Ctx} (environment : FirstOrderContext context) {ty : Ty} {result : FirstOrder ty}
    {grade : Grade} {source : Code context grade ty}
    (encoding : Encoding parameters environment)
    (certificate : CertificateAt result source) :
    Certificate environment result source encoding where
  preparation :=
    ⟨certificate.preparation, certificate.preparationPure,
      Meaning.Measurable.Evidence.valueMeasurable environment (preparedOrder result) _
        certificate.preparationPure⟩
  fallback :=
    ⟨certificate.fallback, certificate.fallbackPure,
      Meaning.Measurable.Evidence.valueMeasurable environment result _ certificate.fallbackPure⟩
  enumerate parameter :=
    certificate.enumerate (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment
      (encoding.encode parameter))
  realizes parameter := by
    have read := Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic environment
      (preparedOrder result) certificate.preparation certificate.preparationPure
      (Meaning.Safe.of_pure certificate.preparationPure _) (encoding.encode parameter)
    exact read.symm.trans (certificate.realizes _)
  sourceMeaning := ⟨certificate.sourceSafe⟩
  tableLaw parameter := by
    rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply]
    exact certificate.tableLaw _

/-- Lift a closed-encoding first-order runtime certificate to every
environment. -/
@[trust_claim] noncomputable def Certificate.toCertificateAt {context : Ctx}
    {environment : FirstOrderContext context} {ty : Ty} {result : FirstOrder ty}
    {grade : Grade} {source : Code context grade ty}
    (certificate : Certificate environment result source (Encoding.closed environment)) :
    CertificateAt result source where
  preparation := certificate.preparation.value
  preparationPure := certificate.preparation.evidence.pure
  fallback := certificate.fallback.value
  fallbackPure := certificate.fallback.evidence.pure
  enumerate input :=
    certificate.enumerate (Meaning.FirstOrder.Values.toAtomicEnvironment environment input)
  realizes input := by
    have read := Meaning.Safe.FirstOrder.toAtomic_meaning environment (preparedOrder result)
      certificate.preparation.value certificate.preparation.evidence.pure
      (Meaning.Safe.of_pure certificate.preparation.evidence.pure _) input
    exact read.trans (certificate.realizes _)
  sourceSafe := certificate.sourceMeaning.safe
  tableLaw input := by
    have eq := certificate.tableLaw (Meaning.FirstOrder.Values.toAtomicEnvironment environment input)
    rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply] at eq
    change Meaning.FirstOrder.Values.lawMeasure grade result
        (Meaning.Safe.Meaning.meaning source certificate.sourceMeaning.safe
          (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment
            (Meaning.FirstOrder.Values.toAtomicEnvironment environment input))) = _ at eq
    rwa [Meaning.FirstOrder.Values.ofAtomicEnvironment_toAtomicEnvironment] at eq

end Law

end RePPL.Inference.Exact.RuntimeTable

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
