module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Exact.Enumerated
public import RePPL.Inference.SMC.RunSMC
public import RePPL.Inference.SMC.Prefixes
public import RePPL.Inference.SMC.Statistic.Genealogy
public import RePPL.Inference.SMC.Statistic.Producer
public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface.Notation
public meta import RePPL.Ch.Surface
meta import Trust.Claim
public import RePPL.Inference.Weighted.Enumerated
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.SMC.TableFilter

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Exact.Plan Exact.Requests SMC.Forms.Population Exact.Encoded Exact.Enumerate.Discrete Exact.Enumerate.Walk Exact.Enumerate.ListOps
open Probability.Measure Probability.Real
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

ch def tableMass over context {ty : Ty} (rows : List (ty × ℝ≥0)) ⊢ ℝ≥0 :=
  foldr (fun (entry : ty × ℝ≥0) => fun (total : ℝ≥0) => entry.2 + total) 0 rows

ch def tableIntegral over context {ty : Ty} (rows : List (ty × ℝ≥0)) (test : ty → ℝ≥0) ⊢ ℝ≥0 :=
  foldr (fun (entry : ty × ℝ≥0) => fun (total : ℝ≥0) => entry.2 * test entry.1 + total) 0 rows

def advanceTable {context : Ctx} {row state : Ty}
    (table : Val context (Exact.RuntimeTable.Entries state))
    (next : Val context (.arrow state (.arrow row (Accum listCarrier state))))
    (byte : Val context row) : Val context (Exact.RuntimeTable.Entries state) :=
  let advance : Val context
      (.arrow (.arrow state (.arrow row (Accum listCarrier state)))
        (.arrow row (.arrow (listCarrier.Rows state) (listCarrier.Rows state)))) :=
    ch% fun run => advanceStep listCarrier run
  ch% advance next byte table

ch def listSum over context {ty : Ty} (rows : List ty) (read : ty → ℝ≥0) ⊢ ℝ≥0 :=
  foldr (fun (entry : ty) => fun (total : ℝ≥0) => read entry + total) 0 rows

ch def listCount over context {ty : Ty} (rows : List ty) ⊢ ℝ≥0 :=
  foldr (fun (entry : ty) => fun (total : ℝ≥0) => 1 + total) 0 rows

ch def composeRead over context {first second : Ty} (read : first → second)
    (decode : second → ℝ≥0) (reached : first) ⊢ ℝ≥0 :=
  decode (read reached)

ch def drawnWeight over context {row state : Ty} (current : state) (byte : row)
    (drawn : state × ℝ≥0) ⊢ ℝ≥0 :=
  drawn.2

ch def drawnState over context {row state : Ty} (current : state) (byte : row)
    (drawn : state × ℝ≥0) ⊢ state :=
  drawn.1

ch def drawnFits over context {row state : Ty} (current : state) (byte : row)
    (drawn : state × ℝ≥0) ⊢ 𝔹 :=
  true

ch def drawnReport over context {row state : Ty} (current : state) (byte : row)
    (drawn : state × ℝ≥0) ⊢ Unit :=
  ()

ch def noReport over context ⊢ Unit := ()

ch def joinReports over context (left : Unit) (right : Unit) ⊢ Unit := ()

ch def acrossReports over context {count : Nat} (reports : Unit^[count]) ⊢ Unit := ()

ch def meanWeight over context {count : Nat} [NeZero count] {state : Ty}
    (population : (state × ℝ≥0)^[count]) ⊢ ℝ≥0 :=
  mean ⟨(lane : Fin [count]) ↦ population[lane].2⟩

ch def populationMean over context {count : Nat} [NeZero count] {state : Ty}
    (population : (state × ℝ≥0)^[count]) (test : state → ℝ≥0) ⊢ ℝ≥0 :=
  mean ⟨(lane : Fin [count]) ↦ population[lane].2 * test population[lane].1⟩

ch def share over context (numerator : ℝ≥0) (denominator : ℝ≥0) ⊢ ℝ≥0 :=
  match toPositive? denominator with
  | inl outside => 0
  | inr positive => toNNReal (toReal numerator / positive)

ch def normalized? over context (numerator : ℝ≥0) (denominator : ℝ≥0) ⊢ Unit ⊕ ℝ≥0 :=
  match toPositive? denominator with
  | inl outside => inl ()
  | inr positive => inr (toNNReal (toReal numerator / positive))

ch def tableForecast? over context {state : Ty} (table : List (state × ℝ≥0)) (test : state → ℝ≥0) ⊢
    Unit ⊕ ℝ≥0 :=
  normalized? (tableIntegral table test) (tableMass table)

ch def populationSelfNormalizedForecast? over context {count : Nat} [NeZero count] {state : Ty}
    (population : (state × ℝ≥0)^[count]) (test : state → ℝ≥0) ⊢ Unit ⊕ ℝ≥0 :=
  normalized? (populationMean population test) (meanWeight population)

ch def listStandardError over context {ty : Ty} (rows : List ty) (read : ty → ℝ≥0) ⊢ ℝ≥0 :=
  let count : ℝ≥0 := listCount rows
  let center : ℝ≥0 := share (listSum rows read) count
  let squares : ℝ≥0 := share (listSum rows (fun (entry : ty) => read entry * read entry)) count
  sqrt (share (toNNReal (toReal squares - toReal center * toReal center)) count)

variable {context : Ctx} {row state : Ty}

theorem emits_swap {first second ty : Ty} {grade : Grade}
    {source : Code (first :: second :: context) grade ty}
    {code : Val (first :: second :: context) (Accum listCarrier ty)}
    (emits : Emits listCarrier source code) :
    Emits listCarrier (source.rename Meaning.Space.Laws.swap)
      (code.rename Meaning.Space.Laws.swap) where
  pure := (Phrase.admitted_rename _ _).trans emits.pure
  sound environment result := by
    obtain ⟨secondOrder, firstOrder, rest⟩ := environment
    obtain ⟨meaning, law⟩ := emits.sound ⟨firstOrder, secondOrder, rest⟩ result
    refine ⟨meaning.rename Meaning.Space.Laws.swap _, fun input => ?_⟩
    have kernelRead := FirstOrderInterpretation.kernel_rename meaning Meaning.Space.Laws.swap
      ⟨secondOrder, firstOrder, rest⟩ input
    have same := congrFun
      (Phrase.eval_rename base code Meaning.Space.Laws.swap
        ((Phrase.admitted_rename _ _).trans emits.pure))
      input
    change Adds listCarrier result.space
      ((code.rename Meaning.Space.Laws.swap).eval base ((Phrase.admitted_rename _ _).trans emits.pure) input)
      ((meaning.rename Meaning.Space.Laws.swap ⟨secondOrder, firstOrder, rest⟩).kernel input)
    rw [same, kernelRead]
    exact law _

structure Transition (context : Ctx) (row state : Ty) where
  initial : Code context .sfin state
  step : Code (row :: state :: context) .sfin state
  initialRows : Val context (Accum listCarrier state)
  stepRows : Val (row :: state :: context) (Accum listCarrier state)
  initialEmits : Emits listCarrier initial initialRows
  stepEmits : Emits listCarrier step stepRows

def asArrow {context : Ctx} {input output : Ty} (body : Val (input :: context) output) :
    Val context (.arrow input output) :=
  ch% fun (given : input) => body

def startBlock {context : Ctx} {state : Ty} (rows : Val context (Accum listCarrier state))
    (point : Point state) : Code context .prob (.product state (.real .nonneg)) :=
  let prepare := Exact.RuntimeTable.prepareCode (startCode listCarrier rows)
  let total := Exact.RuntimeTable.preparedMassCode (ch% prepared ⊢ prepared : Val
    (Exact.RuntimeTable.Prepared state :: context) (Exact.RuntimeTable.Prepared state))
  let draw := (Exact.RuntimeTable.samplerCode point.value).weaken (.real .nonneg)
  ch% do
    let prepared := prepare
    let mass := total
    let outcome ← draw
    return (outcome, mass)

namespace Transition

variable (t : Transition context row state)

def program (rows : Val context (.list row)) : Code context .sfin state :=
  ch% Syntax.Core.Code.foldM t.initial t.step rows

def startTable : Val context (Exact.RuntimeTable.Entries state) :=
  startCode listCarrier t.initialRows

def localRows : Val context (.arrow state (.arrow row (Accum listCarrier state))) :=
  let rows := t.stepRows
  ch% fun (current : state) => fun (byte : row) => rows

def frontierRows (rows : Val context (.list row)) : Val context (Accum listCarrier state) :=
  foldCode listCarrier t.stepRows t.initialRows rows

def frontier (rows : Val context (.list row)) : Val context (Exact.RuntimeTable.Entries state) :=
  startCode listCarrier (t.frontierRows rows)

theorem program_emits (rowOrder : FirstOrder row) (stateTotal : state.total = true)
    {rows : Val context (.list row)} (rowsPure : Core.Pure rows) :
    Emits listCarrier (t.program rows) (t.frontierRows rows) :=
  emits_foldM listCarrier rowOrder stateTotal rowsPure t.initialEmits t.stepEmits

def stepTable : Val (row :: state :: context) (Exact.RuntimeTable.Entries state) :=
  startCode listCarrier t.stepRows

def stepMass : Val (row :: state :: context) (.real .nonneg) :=
  let table := t.stepTable
  ch% tableMass table

def localMass : Val context (.arrow state (.arrow row (.real .nonneg))) :=
  let mass := t.stepMass
  ch% fun (current : state) => fun (byte : row) => mass

def populationStep (count : Nat) [NeZero count] (point : Point state) :
    Code (row :: populationTy count state :: context) .prob (populationTy count state) :=
  ch% Prefixes.prefixPopulationStep (startBlock (t.stepRows.rename Meaning.Space.Laws.swap) point)

def populationRun (count : Nat) [NeZero count] (rows : Val context (.list row))
    (point : Point state) : Code context .prob (populationTy count state) :=
  ch% Syntax.Core.Code.foldM (replicateProgram count (startBlock t.initialRows point))
    (t.populationStep count point) rows

def stepBlock (point : Point state) :
    Code (row :: state :: context) .prob (.product state (.real .nonneg)) :=
  startBlock t.stepRows point

section Answers

variable {α : Type} {parameters : Space α} {environment : FirstOrderContext context}
  {rowOrder : FirstOrder row} {stateOrder : FirstOrder state}
  {encoding : Encoding parameters environment}

noncomputable def exactMass (rows : ChurchValue environment (.list rowOrder))
    (stateOrder : FirstOrder state := by first | assumption | first_order) :
    Exact.Encoded.MassAnswer parameters environment (t.program rows.value) encoding :=
  Exact.Enumerated.enumeratedMass
    (emission := ⟨_, t.program_emits rowOrder stateOrder.total rows.evidence.pure⟩)
    (result := stateOrder)

noncomputable def exactSampler (rows : ChurchValue environment (.list rowOrder))
    (point : Point state) :
    Exact.Blocks.ExactBlock.Encoded.NormalizedAnswer parameters environment
      (t.program rows.value) encoding :=
  Exact.Enumerated.enumeratedSampler stateOrder point
    (emission := ⟨_, t.program_emits rowOrder stateOrder.total rows.evidence.pure⟩)

noncomputable def population (count : Nat) [NeZero count]
    (rows : ChurchValue environment (.list rowOrder)) (point : Point state)
    (stateOrder : FirstOrder state := by first | assumption | first_order) :
    RePPL.Inference.Exact.Encoded.WeightedPopulationAnswer parameters environment count
      (t.program rows.value) encoding :=
  RunSMC.runSMC (rowType := rowOrder) (rows := rows)
    (Templates.populationOfWeighted (Exact.Enumerated.enumeratedBlock point ⟨_, t.initialEmits⟩))
    (RunSMC.bootstrapRow (rowType := rowOrder) (stateType := stateOrder)
      (Exact.Enumerated.enumeratedBlock point ⟨_, emits_swap t.stepEmits⟩))

theorem population_exhibit (count : Nat) [NeZero count]
    (rows : ChurchValue environment (.list rowOrder)) (point : Point state) :
    (t.population (parameters := parameters) (rowOrder := rowOrder) (stateOrder := stateOrder)
        (encoding := encoding) count rows point).exhibit = t.populationRun count rows.value point :=
  rfl

end Answers

def unitStartLanes (count : Nat) (start : Val context state) (point : Point state) :
    Statistic.Genealogy.Lanes count context row state (.product state (.real .nonneg)) .unit where
  start := start
  propose := t.stepBlock point
  weight := drawnWeight
  update := drawnState
  fits := drawnFits
  contribution := drawnReport
  unit := noReport
  combine := joinReports
  across := acrossReports

end Transition

end RePPL.Inference.SMC.TableFilter

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
