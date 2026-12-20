module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Surface
public import RePPL.Ch.Syntax.Binding.Call

public import RePPL.Inference.SMC.Prefixes
public import RePPL.Inference.SMC.Statistic.History
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

/-! # The statistic filter's population (S3a)

One row splits into a draw and a finish. `draw` reads the population and the row,
and returns the ancestors, the gathered population and every lane's choice.
`finish` draws nothing: it reads what `draw` returned and the run's scalars, and
returns the next population and scalars.

Two runs share these two terms. `core` keeps the population and the scalars, and
no step's history. `stored` also writes each step's ancestors and a `mark` per
lane into the history of `History.Access`, and each row's own mean into a tensor
of `Evidence.Means`' type, whose running product is the evidence's `mⱼ`. A mark reads a lane's choice, its row and its statistic
before the update, all of which `draw` already returned, so recording reads
nothing of the core's update. A mean reads the core's next state and writes
nowhere the core reads. `stored_forgets` says that `stored` with its history and
means forgotten is `core`, at any mark.

**Pre-update information.** A probe that needs a statistic's counts before the
update, or a label that depends on the state, carries that evaluated information
in the draw's payload: `updatePayload` takes the payload and the draw, not the
current core. By inspection, not yet by proof, `draw` returns the gathered
population, `recording` reads nothing of the core's update, and `finish` reads
the scalars from the core and everything else from the draw.

**The scalars.** The report folds every lane's contribution across the run,
read before `fits`, killing or resampling, so a killed or vanished lineage still
counts. `first` holds the first row with a lane that did not fit, and the lowest
such lane there. `extinctAt` holds the first row after which the total weight is
zero. Once it is set the run's later rows change neither the report nor `first`,
and a row that both attempts and goes extinct records both, in that order. The
scalars sit beside the population and are never resampled.

**The mean outside the weights.** A lane's weight holds only what its last row
gave it. The run accumulates the log of each earlier row's mean beside the
population. This keeps a long product of means from underflowing near
`log Ẑ = -745` in binary64. Even a single row can give a positive weight below
binary64's range. The native runtime keeps that weight in its wide representation
through the mean and the logarithm. `summary` adds the log of the final mean.
A run without weight keeps its log and stays without weight.
-/

namespace RePPL.Inference.SMC.Statistic.Genealogy

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Safe.FirstOrder RePPL.Ch.Meaning RePPL.Ch.Surface.Derived.Fold RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.Measurable.Substitution RePPL.Inference.SMC.Forms.Population RePPL.Inference.Core
open Probability Probability.Measure
open RePPL.Ch.Carrier.Space.FirstOrderContext (cons)

variable {context : Ctx} {row stat choice report mark : Ty}

/-- What one lane does at one row, and how the run reports it. -/
structure Lanes (count : Nat) (context : Ctx) (row stat choice report : Ty) where
  /-- The statistic before the first row. -/
  start : Val context stat
  /-- The proposal at a row and a statistic. -/
  propose : Code (row :: stat :: context) .prob choice
  /-- The weight of a choice, read before the update. -/
  weight : Val (choice :: row :: stat :: context) (.real .nonneg)
  /-- The statistic after the choice. -/
  update : Val (choice :: row :: stat :: context) stat
  /-- Whether the choice fits the statistic's carrier. -/
  fits : Val (choice :: row :: stat :: context) .bool
  /-- The report of a choice, read before `fits`. -/
  contribution : Val (choice :: row :: stat :: context) report
  /-- The report of no choices. -/
  unit : Val context report
  /-- The report of two parts of the run. -/
  combine : Val (report :: report :: context) report
  /-- The combined report of one row's lanes. -/
  across : Val (.tensor [count] report :: context) report

/-- The first row that did not fit, and its lowest lane there. -/
abbrev First : Ty := .sum .unit (.product .nat .nat)

/-- The run's scalars past its population: the rows seen, the report, the first
row that did not fit, and the first row after which no weight remains. -/
abbrev Scalars (report : Ty) : Ty :=
  .product .nat (.product report (.product First (.sum .unit .nat)))

/-- A population and the log of the mean behind its weights. -/
abbrev Scaled (count : Nat) (stat : Ty) : Ty := .product (populationTy count stat) (.real .all)

/-- The fold's state: the scaled population and the run's scalars. -/
abbrev CoreState (count : Nat) (stat report : Ty) : Ty :=
  .product (Scaled count stat) (Scalars report)

/-- What a row's draw returns: the ancestors, the population gathered at them,
and every lane's choice. -/
abbrev Drawn (count : Nat) (stat choice : Ty) : Ty :=
  .product (.tensor [count] (.index [count]))
    (.product (populationTy count stat) (.tensor [count] choice))

/-- Every lane's report and fit at a row. -/
abbrev Outcomes (count : Nat) (report : Ty) : Ty := .tensor [count] (.product report .bool)

/-- The context the scalars are computed in: the next population, the row's
outcomes and the run's scalars so far. -/
abbrev Settled (count : Nat) (stat report : Ty) (current : Ctx) : Ctx :=
  populationTy count stat :: Outcomes count report :: Scalars report :: current

/-- What a stored run writes per lane, and where. -/
structure Recording (capacity : Nat) (context : Ctx) (row stat choice mark : Ty) where
  /-- How the history reads a row. -/
  access : History.Access capacity context row
  /-- A lane's record at a row. -/
  probe : Val (choice :: row :: stat :: context) mark
  /-- The history's cells before they are written. -/
  blank : Val context mark

/-- The stored run's state: the core's, beside the ancestor and mark rows and each
row's own mean. -/
abbrev StoredState (count capacity : Nat) (stat report mark : Ty) : Ty :=
  .product (CoreState count stat report)
    (.product (.product (History.Ancestors count capacity) (History.Labels count capacity mark))
      (Evidence.Means capacity))

namespace Lanes

variable {count : Nat} (lanes : Lanes count context row stat choice report)

/-! ### The draw -/

/-- The proposal's site at a gathered lane. -/
def drawSite :
    Assignment
      (.product stat (.real .nonneg) ::
        populationTy count stat ::
        .tensor [count] (.index [count]) ::
        row ::
        populationTy count stat ::
        context)
      (row :: stat :: context) :=
  Assignment.cons (.var (.tail (.tail (.tail .head))))
    (Assignment.cons (ch% population, item, ancestors, gathered, particle ⊢ particle.1)
      (.base (Substitution.ofRenaming (Renaming.shift [_, _, _, _, _]))))

/-- A lane's choice, row and statistic before the update, read from the draw. -/
def laneSite {state : Ty} :
    Assignment (.index [count] :: Drawn count stat choice :: row :: state :: context)
      (choice :: row :: stat :: context) :=
  Assignment.cons (ch% state, item, drawn, lane ⊢ drawn.2.2[lane])
    (Assignment.cons (.var (.tail (.tail .head)))
      (Assignment.cons (ch% state, item, drawn, lane ⊢ drawn.2.1[lane].1)
        (.base (Substitution.ofRenaming (Renaming.shift [_, _, _, _])))))

/-- A lane's outcome, beneath its index. -/
def outcomeAt {current : Ctx} :
    Val (.index [count] :: Settled count stat report current) (.product report .bool) :=
  ch% scalars, outcomes, population, lane ⊢ outcomes[lane]

/-- Every lane's report and fit, read before the update. -/
def outcomes {state : Ty} :
    Val (Drawn count stat choice :: row :: state :: context) (Outcomes count report) :=
  let contribution := lanes.contribution.call laneSite
  let fits := lanes.fits.call laneSite
  ch% tabulate fun _lane => (contribution, fits)

/-- The next population: every lane's update, at its new weight alone. A gathered
lane's weight is the mean behind it, which moves to the log (`accumulated`), and
only whether that mean is positive stays here, so a run without weight stays
without. A lane whose choice did not fit keeps its gathered statistic at weight
zero, as `Terms.next` does. -/
def nextPopulation {state : Ty} :
    Val (Outcomes count report :: Drawn count stat choice :: row :: state :: context)
      (populationTy count stat) :=
  let updated := (lanes.update.call laneSite).rename (Renaming.lift (Renaming.weaken _))
  let weight := (lanes.weight.call laneSite).rename (Renaming.lift (Renaming.weaken _))
  ch% state, item, drawn, outcomes ⊢ tabulate fun lane =>
    (if outcomes[lane].2 then updated else drawn.2.1[lane].1,
      (if 0 < toReal drawn.2.1[lane].2 then (1 : .real .nonneg) else 0) *
        (weight * (if outcomes[lane].2 then (1 : .real .nonneg) else 0)))

/-! ### The scalars -/

/-- The report's site: every lane's contribution. -/
def acrossSite :
    Assignment (Settled count stat report context) (.tensor [count] report :: context) :=
  Assignment.cons (bound := .tensor [count] report)
    (ch% tabulate fun (_lane : .index [count]) => outcomeAt.1)
    (.base (Substitution.ofRenaming (Renaming.shift [_, _, _])))

/-- The combination's site: the run's report before this row's. -/
def combineSite : Assignment (Settled count stat report context) (report :: report :: context) :=
  Assignment.cons (lanes.across.call acrossSite)
    (Assignment.cons (ch% scalars, outcomes, population ⊢ scalars.2.1)
      (.base (Substitution.ofRenaming (Renaming.shift [_, _, _]))))

/-- A lane's number, as a real: how many lanes it does not precede, less one. The
language has no index-to-number operation, and a literal tensor of numbers would
outgrow the runtime's literal lanes, so this reads every lane. -/
def laneNumber {current : Ctx} : Val (.index [count] :: current) (.real .all) :=
  ch% lane ⊢ sum (tabulate fun (other : .index [count]) =>
    match lane - other with
    | inl _outside => (0 : .real .all)
    | inr _difference => 1) - 1

/-- The lowest lane that did not fit, as a real, or `count` where all did. Selects
are eager, and this is quadratic in the lanes, so only `finish`'s branch for a
row's first misfit reaches it. -/
def lowestUnfit {current : Ctx} : Val (Settled count stat report current) (.real .all) :=
  ch% minimum (tabulate fun (_lane : .index [count]) => if outcomeAt.2 then toReal count else laneNumber)

/-- Whether any lane of the row did not fit. -/
def anyUnfit {current : Ctx} : Val (Settled count stat report current) .bool :=
  ch% minimum (tabulate fun (_lane : .index [count]) => if outcomeAt.2 then (1 : .real .all) else 0) < 1

/-- The first misfit the run already holds. -/
def priorFirst {current : Ctx} : Val (Settled count stat report current) First :=
  ch% scalars, outcomes, population ⊢ scalars.2.2.1

/-- This row as the run's first misfit. -/
def firstHere {current : Ctx} : Val (Settled count stat report current) First :=
  ch% scalars, outcomes, population ⊢ inr (scalars.1, natFloor lowestUnfit)

/-- The extinction the run already holds. -/
def priorExtinct {current : Ctx} : Val (Settled count stat report current) (.sum .unit .nat) :=
  ch% scalars, outcomes, population ⊢ scalars.2.2.2

/-- Whether this row is the run's first misfit: `inr` when it is. A run already
without weight has no more misfits. -/
def freshMisfit {current : Ctx} : Val (Settled count stat report current) (.sum .unit .unit) :=
  ch% if (if (match priorFirst with
      | inl _none => true
      | inr _first => false) then
      (if (match priorExtinct with
        | inl _live => true
        | inr _dead => false) then anyUnfit else false)
      else false) then inr () else inl ()

/-- The scalars after a row, when no earlier row left the run without weight.
This row's report and misfit count before its own extinction. -/
def liveScalars (first : Val (Settled count stat report context) First) :
    Val (Settled count stat report context) (Scalars report) :=
  let combined := lanes.combine.call lanes.combineSite
  ch% scalars, outcomes, population ⊢
    (scalars.1 + 1, (combined, (first, match positiveTotalValue count with
      | inl _zero => inr scalars.1
      | inr _positive => inl ())))

/-- The scalars after a row. Once the run has no weight left, only the row count
moves. -/
def nextScalars (first : Val (Settled count stat report context) First) :
    Val (Settled count stat report context) (Scalars report) :=
  ch% scalars, outcomes, population ⊢ match priorExtinct with
    | inl _live => lanes.liveScalars first
    | inr _dead => (scalars.1 + 1, scalars.2)

/-- The scalars' site past the draw. -/
def scalarsSite :
    Assignment
      (populationTy count stat ::
        Outcomes count report ::
        Drawn count stat choice ::
        row ::
        CoreState count stat report ::
        context)
      (Settled count stat report context) :=
  Assignment.cons (.var .head)
    (Assignment.cons (.var (.tail .head))
      (Assignment.cons (ch% state, item, drawn, outcomes, population ⊢ state.2)
        (.base (Substitution.ofRenaming (Renaming.shift [_, _, _, _, _])))))

/-! ### One row and the two runs -/

/-- The population before the first row: every lane at the start, at weight one
over a log of zero, and the scalars of no rows. -/
def initial : Val context (CoreState count stat report) :=
  ch% ((tabulate fun _lane => (lanes.start, (1 : .real .nonneg)), (0 : .real .all)),
    (0, (lanes.unit, (inl (), inl ()))))

/-- A population's site in the fold's state. -/
def populationOf :
    Assignment (CoreState count stat report :: context) (populationTy count stat :: context) :=
  Assignment.cons (ch% state ⊢ state.1.1) (.base (Substitution.ofRenaming (Renaming.shift [_])))

/-- The log with the state's population's mean moved into it. A population
without weight leaves it. -/
def accumulated : Val (CoreState count stat report :: context) (.real .all) :=
  let mean := (meanWeightValue count).call populationOf
  ch% state ⊢ match toPositive? (toReal mean) with
    | inl _zero => state.1.2
    | inr positive => state.1.2 + log positive

/-- A branch of the finish: the next population, the incoming mean moved into the
log, and the scalars after the row. -/
def finishBranch (first : Val (Settled count stat report context) First) :
    Val
      (.unit ::
        populationTy count stat ::
        Outcomes count report ::
        Drawn count stat choice ::
        row ::
        CoreState count stat report ::
        context)
      (CoreState count stat report) :=
  let accumulated :=
    (((((accumulated (count := count) (stat := stat) (report := report)).weaken row).weaken
            (Drawn count stat choice)).weaken
          (Outcomes count report)).weaken
        (populationTy count stat)).weaken
      .unit
  let scalars := ((lanes.nextScalars first).call scalarsSite).weaken .unit
  ch% state, item, drawn, outcomes, population, scored ⊢ ((population, accumulated), scalars)

/-- The finish, from the draw to the next state. It draws nothing. The branch
keeps the search for a row's lowest misfit off every other row. -/
def finish :
    Code (Drawn count stat choice :: row :: CoreState count stat report :: context) .prob
      (CoreState count stat report) :=
  let misfit := freshMisfit.call scalarsSite
  let keep := lanes.finishBranch priorFirst
  let mark := lanes.finishBranch firstHere
  ch% do
    let outcomes := lanes.outcomes
    let population := lanes.nextPopulation
    match misfit with
    | inl _same => pure keep
    | inr _fresh => pure mark

/-- The population's site in the fold's state. -/
def populationSite :
    Assignment (row :: CoreState count stat report :: context)
      (row :: populationTy count stat :: context) :=
  Assignment.cons (.var .head)
    (Assignment.cons (ch% state, item ⊢ state.1.1)
      (.base (Substitution.ofRenaming (Renaming.shift [_, _]))))

/-- The run's log `Ẑ` and scalars. A run without weight reports the log at its
extinction: `extinct` says that `Ẑ` is zero. -/
def summary :
    Val (CoreState count stat report :: context) (.product (.real .all) (Scalars report)) :=
  ch% state ⊢ (accumulated, state.2)

variable [NeZero count]

/-- The draw: the ancestors from the population, the gathered population, and a
choice per gathered lane. Every run of this template draws through this term. -/
def draw : Code (row :: populationTy count stat :: context) .prob (Drawn count stat choice) :=
  let ancestors := (ancestorsProgram count).rename (Renaming.weaken row)
  let gathered := (gatherValue count).rename (Renaming.lift (Renaming.weaken row))
  let proposal := lanes.propose.call drawSite
  ch% do
    let ancestors ← ancestors
    let gathered := gathered
    let choices ← vmap gathered fun _particle => proposal
    return (ancestors, (gathered, choices))

/-- One row of the core. -/
def coreStep :
    Code (row :: CoreState count stat report :: context) .prob (CoreState count stat report) :=
  let draw := lanes.draw.call (populationSite (report := report))
  ch% do
    let drawn ← draw
    lanes.finish

/-- The whole run: its final population and scalars, with no step's history. -/
def core (items : Val context (.list row)) : Code context .prob (CoreState count stat report) :=
  Code.foldM (ch% pure lanes.initial) lanes.coreStep items

variable {capacity : Nat} (recording : Recording capacity context row stat choice mark)

/-- The population's site in the stored state. -/
def storedDrawSite :
    Assignment (row :: StoredState count capacity stat report mark :: context)
      (row :: populationTy count stat :: context) :=
  Assignment.cons (.var .head)
    (Assignment.cons (ch% stored, item ⊢ stored.1.1.1)
      (.base (Substitution.ofRenaming (Renaming.shift [_, _]))))

/-- The finish's site in the stored state. -/
def storedFinishSite :
    Assignment
      (Drawn count stat choice :: row :: StoredState count capacity stat report mark :: context)
      (Drawn count stat choice :: row :: CoreState count stat report :: context) :=
  Assignment.cons (.var .head)
    (Assignment.cons (.var (.tail .head))
      (Assignment.cons (ch% stored, item, drawn ⊢ stored.1)
        (.base (Substitution.ofRenaming (Renaming.shift [_, _, _])))))

/-- What the history records past the finish: the draw's ancestors, a mark per
lane, the row and the history so far. -/
def recordSite :
    Assignment
      (CoreState count stat report ::
        Drawn count stat choice ::
        row ::
        StoredState count capacity stat report mark ::
        context)
      (.tensor [count] (.index [count]) ::
        .tensor [count] mark ::
        row ::
        History.Ancestors count capacity ::
        History.Labels count capacity mark ::
        context) :=
  Assignment.cons (ch% stored, item, drawn, state ⊢ drawn.1) (Assignment.cons
      (bound := .tensor [count] mark) (ch% tabulate fun (_lane : .index [count]) =>
        (recording.probe.call laneSite).rename (Renaming.lift (Renaming.weaken _)))
      (Assignment.cons (.var (.tail (.tail .head)))
        (Assignment.cons (ch% stored, item, drawn, state ⊢ stored.2.1.1)
          (Assignment.cons (ch% stored, item, drawn, state ⊢ stored.2.1.2)
            (.base (Substitution.ofRenaming (Renaming.shift [_, _, _, _])))))))

/-- What the means record past the finish: the next population's mean weight, which
is the row's own mean, the row and the means so far. -/
def meanSite :
    Assignment
      (CoreState count stat report ::
        Drawn count stat choice ::
        row ::
        StoredState count capacity stat report mark ::
        context)
      ((.real .nonneg) :: row :: Evidence.Means capacity :: context) :=
  Assignment.cons ((meanWeightValue count).call populationOf)
    (Assignment.cons (.var (.tail (.tail .head)))
      (Assignment.cons (ch% stored, item, drawn, state ⊢ stored.2.2)
        (.base (Substitution.ofRenaming (Renaming.shift [_, _, _, _])))))

/-- The stored state past the finish: the core's next state, and the history and
means with this row written. -/
def recorded :
    Val
      (CoreState count stat report ::
        Drawn count stat choice ::
        row ::
        StoredState count capacity stat report mark ::
        context)
      (StoredState count capacity stat report mark) :=
  let history := recording.access.record.call (recordSite recording)
  let means := recording.access.recordMean.call meanSite
  ch% stored, item, drawn, state ⊢ (state, (history, means))

/-- One row of the stored run: the core's draw and finish, then the record. -/
def storedStep :
    Code (row :: StoredState count capacity stat report mark :: context) .prob
      (StoredState count capacity stat report mark) :=
  let draw := lanes.draw.call storedDrawSite
  let finish := lanes.finish.call storedFinishSite
  let record := recorded recording
  ch% do
    let drawn ← draw
    let state ← finish
    return record

/-- The stored run's start: the core's, beside an identity history and no means. -/
def storedInitial : Val context (StoredState count capacity stat report mark) :=
  ch% (lanes.initial,
    ((tabulate fun _row => tabulate fun lane => lane,
      tabulate fun _row => tabulate fun _lane => recording.blank),
      tabulate fun _row => (0 : .real .nonneg)))

/-- The whole run with every row's ancestors and marks. -/
def stored (items : Val context (.list row)) :
    Code context .prob (StoredState count capacity stat report mark) :=
  Code.foldM (ch% pure (lanes.storedInitial recording)) (lanes.storedStep recording) items

/-! ### Reading the two runs -/

/-- The scalars' first-order type. -/
abbrev scalarsType (reportType : FirstOrder report) : FirstOrder (Scalars report) :=
  .product .nat (.product reportType (.product (.sum .unit (.product .nat .nat)) (.sum .unit .nat)))

/-- The core state's first-order type. -/
abbrev coreType (count : Nat) (statType : FirstOrder stat) (reportType : FirstOrder report) :
    FirstOrder (CoreState count stat report) :=
  .product (.product (populationType count statType) (.real .all)) (scalarsType reportType)

/-- The draw's first-order type. -/
abbrev drawnType (count : Nat) (statType : FirstOrder stat) (choiceType : FirstOrder choice) :
    FirstOrder (Drawn count stat choice) :=
  .product (.tensor [count] (.index [count]))
    (.product (populationType count statType) (.tensor [count] choiceType))

/-- The stored state's first-order type. -/
abbrev storedType (count capacity : Nat) (statType : FirstOrder stat)
    (reportType : FirstOrder report) (markType : FirstOrder mark) :
    FirstOrder (StoredState count capacity stat report mark) :=
  .product (coreType count statType reportType)
    (.product
      (.product (.tensor [capacity] (.tensor [count] (.index [count])))
        (.tensor [capacity] (.tensor [count] markType)))
      (.tensor [capacity] (.real .nonneg)))

/-- What the laws need of the lanes: a measurable proposal and pure values. -/
structure Reading (lanes : Lanes count context row stat choice report)
    (environment : FirstOrderContext context) (rowType : FirstOrder row) (statType : FirstOrder stat)
    (choiceType : FirstOrder choice) (reportType : FirstOrder report) : Prop where
  proposeI : FirstOrderInterpretation (FirstOrderContext.cons rowType (FirstOrderContext.cons statType environment)) choiceType lanes.propose
  startP : Pure lanes.start
  weightP : Pure lanes.weight
  updateP : Pure lanes.update
  fitsP : Pure lanes.fits
  contributionP : Pure lanes.contribution
  unitP : Pure lanes.unit
  combineP : Pure lanes.combine
  acrossP : Pure lanes.across

/-- What the laws need of a recording. -/
structure _root_.RePPL.Inference.SMC.Statistic.Genealogy.Recording.Reading (recording : Recording capacity context row stat choice mark) : Prop where
  slotP : Pure recording.access.slot
  probeP : Pure recording.probe
  blankP : Pure recording.blank

/-- A pure site's images are safe. -/
theorem safe_images {source target : Ctx} {site : Assignment target source}
    (pure : ∀ {ty : Ty} (boundVar : Var source ty), Pure (site.get boundVar)) :
    Safe.AssignmentSafe site Set.univ :=
  fun boundVar => Safe.of_pure (pure boundVar) _

namespace Reading

variable {lanes} {environment : FirstOrderContext context} {rowType : FirstOrder row}
  {statType : FirstOrder stat} {choiceType : FirstOrder choice} {reportType : FirstOrder report}
  (reading : lanes.Reading environment rowType statType choiceType reportType)

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

set_option hygiene false in
/-- Closes purity at a site's image or a read of the run: every variable here has
a first-order type. -/
local macro "admits" : tactic => `(tactic| simp only [Core.Pure, outcomeAt, priorFirst, priorExtinct, firstHere, lowestUnfit, anyUnfit,
  freshMisfit, laneNumber, Contract.Terms.indicator, Phrase.admitted, Phrase.admitted_rename, Phrase.weaken, Ty.total,
  statType.total, reportType.total, choiceType.total, rowType.total, Bool.and_self])

include reading

/-- Every image of a lane's site is pure. -/
theorem laneSite_pure {state : Ty} :
    ∀ {ty : Ty} (boundVar : Var (choice :: row :: stat :: context) ty),
      Pure ((laneSite (count := count) (state := state)).get boundVar) :=
  Assignment.pure_cons
    (by admits)
    (Assignment.pure_cons
      (by admits)
      (Assignment.pure_cons
        (by admits) fun boundVar => by exact (environment.lookup boundVar).total))

/-- Every image of the proposal's site is pure. -/
theorem drawSite_pure :
    ∀ {ty : Ty} (boundVar : Var (row :: stat :: context) ty),
      Pure ((drawSite (count := count)).get boundVar) :=
  Assignment.pure_cons
    (by admits)
    (Assignment.pure_cons
      (by admits) fun boundVar => by exact (environment.lookup boundVar).total)

/-- Every lane's report and fit are pure. -/
theorem outcomes_pure {state : Ty} : Pure (lanes.outcomes (state := state)) := by
  simp only [Core.Pure, outcomes, Phrase.admitted,
    call_pure reading.contributionP _ reading.laneSite_pure,
    call_pure reading.fitsP _ reading.laneSite_pure, Bool.and_self]

/-- The next population is pure. -/
theorem nextPopulation_pure {state : Ty} : Pure (lanes.nextPopulation (state := state)) := by
  simp only [nextPopulation, Core.Pure, Contract.Terms.indicator, Phrase.admitted,
    Phrase.admitted_rename, call_pure reading.updateP _ reading.laneSite_pure,
    call_pure reading.weightP _ reading.laneSite_pure, Ty.total, statType.total, choiceType.total,
    reportType.total, Bool.and_self]

/-- Whether a row is the first misfit is pure. -/
theorem freshMisfit_pure {current : Ctx} :
    Pure (freshMisfit (count := count) (stat := stat) (report := report) (current := current)) := by
  admits

/-- The run's prior misfit is pure. -/
theorem priorFirst_pure {current : Ctx} :
    Pure (priorFirst (count := count) (stat := stat) (report := report) (current := current)) := by
  admits

/-- This row as the first misfit is pure. -/
theorem firstHere_pure {current : Ctx} :
    Pure (firstHere (count := count) (stat := stat) (report := report) (current := current)) := by
  admits

/-- Every image of the report's site is pure. -/
theorem acrossSite_pure :
    ∀ {ty : Ty} (boundVar : Var (.tensor [count] report :: context) ty),
      Pure ((acrossSite (stat := stat)).get boundVar) :=
  Assignment.pure_cons
    (by admits) fun boundVar => by exact (environment.lookup boundVar).total

/-- Every image of the combination's site is pure. -/
theorem combineSite_pure :
    ∀ {ty : Ty} (boundVar : Var (report :: report :: context) ty),
      Pure ((lanes.combineSite (stat := stat)).get boundVar) :=
  Assignment.pure_cons
    (call_pure reading.acrossP _ reading.acrossSite_pure)
    (Assignment.pure_cons
      (by admits) fun boundVar => by exact (environment.lookup boundVar).total)

/-- The scalars after a row are pure. -/
theorem nextScalars_pure {first : Val (Settled count stat report context) First}
    (firstP : Pure first) : Pure (lanes.nextScalars first) := by
  have positive :=
    (positiveTotalEvidence count
      (FirstOrderContext.cons (.tensor [count] (.product reportType .bool))
        (FirstOrderContext.cons (scalarsType reportType) environment))
      statType).pure
  have combined := call_pure reading.combineP _ reading.combineSite_pure
  unfold Core.Pure at firstP positive combined ⊢
  simp only [nextScalars, liveScalars, priorExtinct, Phrase.admitted, Phrase.admitted_rename,
    Phrase.weaken, firstP, positive, combined, Ty.total, statType.total, reportType.total,
    Bool.and_self]

/-- Every image of the scalars' site is pure. -/
theorem scalarsSite_pure :
    ∀ {ty : Ty} (boundVar : Var (Settled count stat report context) ty),
      Pure ((scalarsSite (row := row) (choice := choice)).get boundVar) :=
  Assignment.pure_cons
    (by admits)
    (Assignment.pure_cons
      (by admits)
      (Assignment.pure_cons
        (by admits) fun boundVar => by exact (environment.lookup boundVar).total))

/-- The log with the state's mean moved into it is pure. -/
theorem accumulated_pure :
    Pure (accumulated (count := count) (stat := stat) (report := report) (context := context)) := by
  have mean : Pure ((meanWeightValue count (ty := stat)).call (populationOf (report := report)) :
    Val (CoreState count stat report :: context) (.real .nonneg)) :=
    call_pure (meanWeightEvidence count environment statType).pure _
      (Assignment.pure_cons
        (by admits) fun boundVar => by exact (environment.lookup boundVar).total)
  unfold Core.Pure at mean ⊢
  simp only [accumulated, Phrase.admitted, mean, Ty.total, statType.total, reportType.total,
    Bool.and_self]

/-- A branch of the finish returns a pure value. -/
theorem finishBranch_pure {first : Val (Settled count stat report context) First}
    (firstP : Pure first) : Pure (lanes.finishBranch (row := row) (choice := choice) first) := by
  have scalars := call_pure (reading.nextScalars_pure firstP) _
    (reading.scalarsSite_pure (row := row) (choice := choice))
  have log := reading.accumulated_pure
  unfold Core.Pure at scalars log ⊢
  simp only [finishBranch, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename, scalars, log,
    Ty.total, statType.total, Bool.and_self]

/-- The finish past its outcomes and next population is interpreted. -/
theorem finishCases_meaning :
    FirstOrderInterpretation
      (FirstOrderContext.cons (populationType count statType)
        (FirstOrderContext.cons (.tensor [count] (.product reportType .bool))
          (FirstOrderContext.cons (drawnType count statType choiceType)
            (FirstOrderContext.cons rowType
              (FirstOrderContext.cons (coreType count statType reportType) environment)))))
      (coreType count statType reportType)
      (.sumCases (freshMisfit.call scalarsSite) (.ret (lanes.finishBranch priorFirst))
        (.ret (lanes.finishBranch firstHere))) :=
  FirstOrderInterpretation.sumCases .unit .unit
    (call_pure reading.freshMisfit_pure _ reading.scalarsSite_pure)
    (.ret (reading.finishBranch_pure reading.priorFirst_pure))
    (.ret (reading.finishBranch_pure reading.firstHere_pure))

/-- The finish is interpreted. -/
theorem finish_meaning :
    FirstOrderInterpretation
      (FirstOrderContext.cons (drawnType count statType choiceType)
        (FirstOrderContext.cons rowType
          (FirstOrderContext.cons (coreType count statType reportType) environment)))
      (coreType count statType reportType) lanes.finish :=
  FirstOrderInterpretation.bind (a := .tensor [count] (.product reportType .bool))
    (.ret reading.outcomes_pure)
    (FirstOrderInterpretation.bind (a := populationType count statType)
      (.ret reading.nextPopulation_pure) reading.finishCases_meaning)

/-- The draw is interpreted. -/
theorem draw_meaning :
    FirstOrderInterpretation
      (FirstOrderContext.cons rowType
        (FirstOrderContext.cons (populationType count statType) environment))
      (drawnType count statType choiceType) lanes.draw := by
  have gathered : Pure ((gatherValue count (ty := stat)).rename
    (Renaming.lift (Renaming.weaken row)) :
    Val (.tensor [count] (.index [count]) :: row :: populationTy count stat :: context) _) :=
    (Phrase.admitted_rename _ _).trans (gatherEvidence count environment statType).pure
  have returned : Pure (Phrase.pair (.var (.tail (.tail .head)))
    (.pair (.var (.tail .head)) (.var .head)) :
    Val
      (.tensor [count] choice ::
        populationTy count stat ::
        .tensor [count] (.index [count]) ::
        row ::
        populationTy count stat ::
        context)
      (Drawn count stat choice)) := by admits
  exact FirstOrderInterpretation.bind (a := .tensor [count] (.index [count]))
    ((ancestorsFirstOrder count environment statType).rename (Renaming.weaken row) _)
    (FirstOrderInterpretation.bind (a := populationType count statType) (.ret gathered)
      (FirstOrderInterpretation.bind (a := .tensor [count] choiceType)
        (FirstOrderInterpretation.vmap (.product statType (.real .nonneg))
          (by admits) (reading.proposeI.call _ drawSite (safe_images reading.drawSite_pure)))
        (.ret returned)))

/-- Every image of the population's site is pure. -/
theorem populationSite_pure :
    ∀ {ty : Ty} (boundVar : Var (row :: populationTy count stat :: context) ty),
      Pure ((populationSite (report := report)).get boundVar) :=
  Assignment.pure_cons
    (by admits)
    (Assignment.pure_cons
      (by admits) fun boundVar => by exact (environment.lookup boundVar).total)

/-- A core row is interpreted. -/
theorem coreStep_meaning :
    FirstOrderInterpretation
      (FirstOrderContext.cons rowType
        (FirstOrderContext.cons (coreType count statType reportType) environment))
      (coreType count statType reportType) lanes.coreStep :=
  FirstOrderInterpretation.bind (a := drawnType count statType choiceType)
    (reading.draw_meaning.call _ populationSite (safe_images reading.populationSite_pure))
    reading.finish_meaning

/-! ### Forgetting the history -/

variable {recording} (markType : FirstOrder mark) (recordingReading : recording.Reading)

include markType

set_option hygiene false in
/-- Closes purity at an image of a site over the stored state. -/
local macro "admitsStored" : tactic => `(tactic| simp only [Core.Pure, Phrase.admitted, Ty.total, statType.total,
  reportType.total, choiceType.total, rowType.total, markType.total, Bool.and_self])

/-- Every image of the stored draw's site is pure. -/
theorem storedDrawSite_pure :
    ∀ {ty : Ty} (boundVar : Var (row :: populationTy count stat :: context) ty),
      Pure
        ((storedDrawSite (capacity := capacity) (report := report) (mark := mark)).get boundVar) :=
  Assignment.pure_cons
    (by admitsStored)
    (Assignment.pure_cons
      (by admitsStored) fun boundVar => by exact (environment.lookup boundVar).total)

/-- Every image of the stored finish's site is pure. -/
theorem storedFinishSite_pure :
    ∀ {ty : Ty}
      (boundVar : Var (Drawn count stat choice :: row :: CoreState count stat report :: context)
        ty),
      Pure ((storedFinishSite (capacity := capacity) (mark := mark)).get boundVar) :=
  Assignment.pure_cons
    (by admitsStored)
    (Assignment.pure_cons
      (by admitsStored)
      (Assignment.pure_cons
        (by admitsStored) fun boundVar => by exact (environment.lookup boundVar).total))

include recordingReading

/-- Every image of the record's site is pure. -/
theorem recordSite_pure :
    ∀ {ty : Ty}
      (boundVar : Var
        (.tensor [count] (.index [count]) ::
          .tensor [count] mark ::
          row ::
          History.Ancestors count capacity ::
          History.Labels count capacity mark ::
          context)
        ty),
      Pure ((recordSite (stat := stat) (report := report) (choice := choice) recording).get
        boundVar) :=
  Assignment.pure_cons
    (by admitsStored) (Assignment.pure_cons (by
        have probes := call_pure recordingReading.probeP _
          (reading.laneSite_pure (count := count)
            (state := StoredState count capacity stat report mark))
        unfold Core.Pure at probes ⊢
        simp only [Phrase.admitted, Phrase.admitted_rename, probes])
      (Assignment.pure_cons
        (by admitsStored)
        (Assignment.pure_cons
          (by admitsStored)
          (Assignment.pure_cons
            (by admitsStored) fun boundVar => by exact (environment.lookup boundVar).total))))

omit recordingReading in
/-- Every image of the means' site is pure. -/
theorem meanSite_pure :
    ∀ {ty : Ty} (boundVar : Var ((.real .nonneg) :: row :: Evidence.Means capacity :: context) ty),
      Pure
        ((meanSite (count := count) (stat := stat) (report := report) (choice := choice)
            (mark := mark)).get
          boundVar) := by
  intro _ boundVar
  have current := FirstOrderContext.cons (drawnType count statType choiceType)
    (FirstOrderContext.cons rowType
      (FirstOrderContext.cons (storedType count capacity statType reportType markType) environment))
  have mean : Pure ((meanWeightValue count (ty := stat)).call (populationOf (report := report)) :
    Val
      (CoreState count stat report ::
        Drawn count stat choice ::
        row ::
        StoredState count capacity stat report mark ::
        context)
      (.real .nonneg)) :=
    call_pure (meanWeightEvidence count current statType).pure _
      (Assignment.pure_cons
        (by admitsStored) fun boundVar => by exact (current.lookup boundVar).total)
  exact Assignment.pure_cons mean
    (Assignment.pure_cons
      (by admitsStored)
      (Assignment.pure_cons
        (by admitsStored) fun boundVar => by exact (environment.lookup boundVar).total))
    boundVar

/-- The stored state past the finish is pure. -/
theorem recorded_pure :
    Pure (recorded (count := count) (stat := stat) (report := report) (choice := choice)
      recording) := by
  have slotP := recordingReading.slotP
  have record : Pure (recording.access.record (count := count) (label := mark)) := by
    unfold Core.Pure at slotP ⊢
    simp only [History.Access.record, Phrase.admitted, Phrase.admitted_rename, slotP,
      markType.total, Ty.total, Bool.and_self]
  have written := call_pure record _ (reading.recordSite_pure markType recordingReading)
  have recordMean : Pure (recording.access.recordMean) := by
    unfold Core.Pure at slotP ⊢
    simp only [History.Access.recordMean, Phrase.admitted, Phrase.admitted_rename, slotP, Ty.total,
      Bool.and_self]
  have writtenMean := call_pure recordMean _ (reading.meanSite_pure markType)
  unfold Core.Pure at written writtenMean ⊢
  simp only [recorded, Phrase.admitted, written, writtenMean, Ty.total, statType.total,
    reportType.total, Bool.and_self]

/-- A stored row past its draw is interpreted. -/
theorem storedBody_meaning :
    FirstOrderInterpretation
      (FirstOrderContext.cons (drawnType count statType choiceType)
        (FirstOrderContext.cons rowType
          (FirstOrderContext.cons (storedType count capacity statType reportType markType)
            environment)))
      (storedType count capacity statType reportType markType)
      (.bind (left := .prob) (right := .prob) (lanes.finish.call storedFinishSite)
        (.ret (recorded recording))) :=
  FirstOrderInterpretation.bind (a := coreType count statType reportType)
    (reading.finish_meaning.call _ storedFinishSite
      (safe_images (reading.storedFinishSite_pure markType)))
    (.ret (reading.recorded_pure markType recordingReading))

/-- A stored row is interpreted. -/
theorem storedStep_meaning :
    FirstOrderInterpretation
      (FirstOrderContext.cons rowType
        (FirstOrderContext.cons (storedType count capacity statType reportType markType)
          environment))
      (storedType count capacity statType reportType markType) (lanes.storedStep recording) :=
  FirstOrderInterpretation.bind (a := drawnType count statType choiceType)
    (reading.draw_meaning.call _ storedDrawSite
      (safe_images (reading.storedDrawSite_pure markType)))
    (reading.storedBody_meaning markType recordingReading)

omit recordingReading

/-- The history's part of the stored state. -/
local notation "HistoryState" count:max capacity:max mark:max =>
  Ty.denote (Ty.product (Ty.product (History.Ancestors count capacity) (History.Labels count capacity mark))
    (Evidence.Means capacity)) base

include recordingReading

/-- Past the draw, the stored row with its history forgotten is the core's finish. -/
theorem storedBody_forgets (d : (Drawn count stat choice).denote base) (r : row.denote base)
    (c : (CoreState count stat report).denote base) (h : HistoryState count capacity mark)
    (ρ : Env base context) :
    ((reading.storedBody_meaning markType recordingReading).kernel (d, r, (c, h), ρ)).map Prod.fst
        (Space.first_measurable _ _) = reading.finish_meaning.kernel (d, r, c, ρ) := by
  have written := reading.recorded_pure (count := count) markType recordingReading
  have returned : FirstOrderInterpretation
      (FirstOrderContext.cons (coreType count statType reportType)
        (FirstOrderContext.cons (drawnType count statType choiceType)
          (FirstOrderContext.cons rowType
            (FirstOrderContext.cons (storedType count capacity statType reportType markType)
              environment))))
      (storedType count capacity statType reportType markType) (.ret (recorded recording)) :=
    FirstOrderInterpretation.ret written
  rw [FirstOrderInterpretation.kernel_bind_apply (coreType count statType reportType) _ returned,
    FirstOrderInterpretation.kernel_call_apply _ reading.finish_meaning
      (reading.storedFinishSite_pure markType)
      (safe_images (reading.storedFinishSite_pure markType))]
  simp only [storedFinishSite, Substitution.eval, Env.tabulate, Assignment.substitution,
    Assignment.get_cons_head, Assignment.get_cons_tail, Assignment.get_base,
    Substitution.ofRenaming, Renaming.shift_cons, Renaming.shift_nil, phrase_eval, Var.get,
    Env.tabulate_get]
  rw [Measure.map_bind]
  refine Eq.trans
    (congrArg (Measure.bind _)
      (Kernel.ext fun c' => ?_ : _ = Kernel.deterministic (fun value => value)
          (MeasurableMap.identity _)))
    ((Measure.bind_deterministic _ _ _).trans (Measure.map_id _))
  rw [Kernel.map_apply, Kernel.precomp_apply, FirstOrderInterpretation.kernel_ret_eval written,
    Measure.map_dirac, Kernel.deterministic_apply]
  simp only [recorded, phrase_eval, Var.get]

/-- A stored row with its history forgotten is the core's row, at any mark. -/
theorem storedStep_forgets (r : row.denote base) (c : (CoreState count stat report).denote base)
    (h : HistoryState count capacity mark) (ρ : Env base context) :
    ((reading.storedStep_meaning markType recordingReading).kernel (r, (c, h), ρ)).map Prod.fst
        (Space.first_measurable _ _) = reading.coreStep_meaning.kernel (r, c, ρ) := by
  refine (congrArg (fun law => law.map Prod.fst (Space.first_measurable _ _))
      (FirstOrderInterpretation.kernel_bind_apply (drawnType count statType choiceType)
        (reading.storedStep_meaning markType recordingReading)
        (reading.storedBody_meaning markType recordingReading) (r, (c, h), ρ))).trans
    (Eq.trans ?_
      (FirstOrderInterpretation.kernel_bind_apply (drawnType count statType choiceType)
        reading.coreStep_meaning reading.finish_meaning (r, c, ρ)).symm)
  rw [FirstOrderInterpretation.kernel_call_apply _ reading.draw_meaning
      (reading.storedDrawSite_pure markType) (safe_images (reading.storedDrawSite_pure markType)),
    FirstOrderInterpretation.kernel_call_apply _ reading.draw_meaning reading.populationSite_pure
      (safe_images reading.populationSite_pure)]
  simp only [storedDrawSite, populationSite, Substitution.eval, Env.tabulate,
    Assignment.substitution, Assignment.get_cons_head, Assignment.get_cons_tail,
    Assignment.get_base, Substitution.ofRenaming, Renaming.shift_cons, Renaming.shift_nil,
    phrase_eval, Var.get, Env.tabulate_get]
  rw [Measure.map_bind]
  refine congrArg (Measure.bind _) (Kernel.ext fun d => ?_)
  rw [Kernel.map_apply, Kernel.precomp_apply, Kernel.precomp_apply]
  exact reading.storedBody_forgets markType recordingReading d r c h ρ

/-- **The stored run with its history and means forgotten is the core run, at any
mark.**
The two share their draw and finish terms, so this is the law of their common
population and scalars, over every list of rows. -/
theorem stored_forgets {items : Val context (.list row)} (itemsP : Pure items)
    (storedI : FirstOrderInterpretation environment
      (storedType count capacity statType reportType markType) (lanes.stored recording items))
    (coreI : FirstOrderInterpretation environment (coreType count statType reportType)
      (lanes.core items))
    (ρ : Env base context) :
    (storedI.kernel ρ).map Prod.fst (Space.first_measurable _ _) = coreI.kernel ρ := by
  have startP := reading.startP
  have unitP := reading.unitP
  have blankP := recordingReading.blankP
  have initialP : Pure (lanes.initial (count := count)) := by
    unfold Core.Pure at startP unitP ⊢
    simp only [initial, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename, startP, unitP,
      Ty.total, Bool.and_self]
  have storedStartP : Pure (lanes.storedInitial (count := count) recording) := by
    unfold Core.Pure at initialP blankP ⊢
    simp only [storedInitial, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename, initialP,
      blankP, Ty.total, Bool.and_self]
  have storedStart : FirstOrderInterpretation environment
      (storedType count capacity statType reportType markType)
      (.ret (lanes.storedInitial recording)) := FirstOrderInterpretation.ret storedStartP
  have coreStart : FirstOrderInterpretation environment (coreType count statType reportType)
      (.ret lanes.initial) := FirstOrderInterpretation.ret initialP
  have storedStep := reading.storedStep_meaning markType recordingReading
  have coreStep := reading.coreStep_meaning (count := count)
  refine (congrArg (fun law => law.map Prod.fst (Space.first_measurable _ _))
      (FirstOrderInterpretation.kernel_foldM storedI storedStart storedStep itemsP
        (Safe.of_pure itemsP _) ρ)).trans
    (Eq.trans ?_
      (FirstOrderInterpretation.kernel_foldM coreI coreStart coreStep itemsP (Safe.of_pure itemsP _)
        ρ).symm)
  refine map_foldList_of_squares (read := fun _ => Prod.fst)
    (measurable := fun _ => Space.first_measurable _ _)
    (Surface.Derived.ListLaw.denoteDecode base _ (items.eval base itemsP ρ)) ?_ fun _ y _ state _ =>
      reading.storedStep_forgets markType recordingReading y state.1 state.2 ρ
  rw [FirstOrderInterpretation.kernel_ret_eval storedStartP,
    FirstOrderInterpretation.kernel_ret_eval initialP]
  refine Eq.trans ?_ (Measure.map_dirac _ _ _).symm
  simp only [storedInitial, phrase_eval]

end Reading

end Lanes

end RePPL.Inference.SMC.Statistic.Genealogy

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
