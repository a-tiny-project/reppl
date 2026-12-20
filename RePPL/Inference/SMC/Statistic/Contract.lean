module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Syntax.Binding.Call

public import RePPL.Ch.Meaning.Measurable.Evidence
public import RePPL.Ch.Meaning.Fold.Kernel
public import RePPL.Ch.Meaning.Measurable.Substitution
public import Probability.Inference.Weighting
public import Probability.Measure.Kernel.View
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

/-! # The sufficient-statistic template's contract

A source filter folds a step over a runtime list of rows. At each row its step
draws a label from a proposal that reads the path so far, scores a weight, and
writes the label into the path (`Source.step`). When the proposal and the
weight read the path only through a statistic of the visited prefix, a filter
can carry the statistic beside the path (`Witness`).

**The statistic.** `stat k x` is the statistic of the first `k` rows of the
path `x` under the environment `Γ`, a value in the context `ℕ :: path :: Γ`,
jointly measurable (`Witness.statM`). The cursor `k` is the fold's own index:
`cursor` reads it from the row, and `Witness.cursor_law` says the row at
position `k` of the runtime list reads `k`. No sentinel enters the path.

So a row carries its own occurrence, and a witness's rows are duplicate-free
(`Witness.rows_nodup`). Observations that repeat are written as positions read
through the data, as W2's `itemsWitness` does: a list whose denoted values repeat
has no witness, whatever else holds of it.

**The choices.** The template proposes on its own bounded carrier `choice` and
maps each choice to the source's label by `embed`. At every reachable path the
embedded proposal is the source's proposal (`Witness.propose_law`).

**The restriction.** `fits` says whether a label still fits the statistic's
carrier. The template kills every lane whose label does not fit, so the filter
it runs answers the source restricted to executions where every pre-update
`fits` held. `Terms.guarded` is that restricted step, with the cursor read from
its row. `Terms.restricted` folds it: the restricted request is that fold's
semantic kernel. `Witness.FitsTotal` says every supported label at every
reached step fits, and under it the restricted fold is the source fold
(`restricted_eq_source`). A source program written elsewhere, such as W2's
`filterUpTo`, reaches `Source.filter` through its own interpretation theorem,
which the instance names.

**The lane.** The template's lane carries the path beside the statistic:
`laneSampler` proposes, weighs the label killed where it does not fit, and
returns the next carried state and the weight. `lane` is the same step as an
s-finite program. At every reachable path, the lane from `(stat k x, x)` is the
guarded step pushed through `x' ↦ (stat (k+1) x', x')` (`lane_law`, T1).
Killed labels weigh zero on both sides, so no relation is needed for a dead
lane's state.

**The population (route (a)).** The lifted source is the fold of `lane` on the
carried state, and `lane_properlyWeighted` makes the sampler properly weighted
for it at every carried state, as `prefixPopulationStep_law` asks. Its fold is
the restricted fold pushed through `(stat n, id)` (`fold_law`).

Every program here is total and safe at every carrier state, rejected choices
and unreachable states included. Each is a value with `Pure` evidence or a code
with a `FirstOrderInterpretation`, whose safety is everywhere.
-/

namespace RePPL.Inference.SMC.Statistic.Contract

open Probability Probability.Measure
open Probability.Real (ENNReal NNReal)
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Space Ch.Carrier.Space Ch.Meaning.Measurable.Substitution Ch.Meaning.Safe.FirstOrder Ch.Meaning Ch.Surface.Derived.Fold Ch.Meaning.Space

variable {context : Ctx} {row path stat choice label : Ty}

/-! ### The source -/

/-- A source step factored through its label: the proposal reads the row and
the path, and the weight and the write read the label above them. -/
structure Source (context : Ctx) (row path label : Ty) where
  /-- The path before the first row. -/
  initial : Val context path
  /-- The proposal at a row and a path. -/
  choose : Code (row :: path :: context) .prob label
  /-- The weight of a label at a row and a path. -/
  weight : Val (label :: row :: path :: context) (.real .nonneg)
  /-- The path with the label written at the row. -/
  write : Val (label :: row :: path :: context) path

namespace Source

variable (source : Source context row path label)

/-- Score `weight`, then return the written path. -/
def scored (weight : Val (label :: row :: path :: context) (.real .nonneg)) :
    Code (label :: row :: path :: context) .sfin path :=
  let written := source.write.rename (Renaming.weaken .unit)
  ch% do
    score weight
    lift (pure written)

/-- The source's step: propose, score, write. -/
def step : Code (row :: path :: context) .sfin path :=
  ch% do
    let selected ← lift source.choose
    source.scored source.weight

/-- The source filter over a runtime list of rows. -/
def filter (rows : Val context (.list row)) : Code context .sfin path :=
  Code.foldM (ch% lift (pure source.initial)) source.step rows

end Source

/-! ### The template's terms -/

/-- What an instance writes in Church: the cursor of a row, the statistic of a
path's prefix, its start, and the statistic's proposal, label map, weight,
update and room. -/
structure Terms (context : Ctx) (row path statistic choice label : Ty) where
  /-- The position of a row in the runtime list. -/
  cursor : Val (row :: context) .nat
  /-- The statistic of the first `k` rows of a path. -/
  stat : Val (.nat :: path :: context) statistic
  /-- The statistic before the first row. -/
  start : Val context statistic
  /-- The proposal at a row and a statistic. Its type bounds its law and not its
  draws. One draw per lane is a property of an instance's term and of the lowered
  program, read there. -/
  propose : Code (row :: statistic :: context) .prob choice
  /-- The source label of a choice. -/
  embed : Val (choice :: row :: statistic :: context) label
  /-- The weight of a choice, read before the update. -/
  weight : Val (choice :: row :: statistic :: context) (.real .nonneg)
  /-- The statistic after the choice. It must be safe where `fits` fails too. -/
  update : Val (choice :: row :: statistic :: context) statistic
  /-- Whether a label fits the statistic's carrier. -/
  fits : Val (label :: row :: statistic :: context) .bool

namespace Terms

variable (terms : Terms context row path stat choice label)

/-! #### The path side -/

/-- A row's context beneath a fresh value and the row and path of a step. -/
def rowBeneath {fresh : Ty} : Renaming (row :: context) (fresh :: row :: path :: context)
  | _, .head => .tail .head
  | _, .tail boundVar => .tail (.tail (.tail boundVar))

/-- The statistic's context at the cursor `k`, the path two places down. -/
def prefixSite {fresh : Ty} (k : Val (fresh :: row :: path :: context) .nat) :
    Assignment (fresh :: row :: path :: context) (.nat :: path :: context) :=
  .cons k
    (.cons (.var (.tail (.tail .head)))
      (.base (Substitution.ofRenaming (Renaming.shift [_, _, _]))))

/-- The cursor of the step's row, read above a label, the row and the path. -/
def cursorAt : Val (label :: row :: path :: context) .nat := terms.cursor.rename rowBeneath

/-- The statistic of the visited prefix of the path, above a label and the
row. -/
def statAt : Val (label :: row :: path :: context) stat :=
  terms.stat.call (prefixSite terms.cursorAt)

/-- The label's context with the statistic of the path's prefix in place of
the statistic. -/
def atPath : Assignment (label :: row :: path :: context) (label :: row :: stat :: context) :=
  .cons (.var .head)
    (.cons (.var (.tail .head))
      (.cons terms.statAt (.base (Substitution.ofRenaming (Renaming.shift [_, _, _])))))

/-- `1` where the label fits, `0` where it does not. -/
def indicator {current : Ctx} (fits : Val current .bool) : Val current (.real .nonneg) :=
  ch% if fits then 1 else 0

/-- The guarded weight on the path side: the source weight times the `fits`
indicator at the statistic of the path's visited prefix, before the write. -/
def guardedWeight (source : Source context row path label) :
    Val (label :: row :: path :: context) (.real .nonneg) :=
  ch% source.weight * ((indicator terms.fits).call terms.atPath)

/-- The restricted step: the source step with every non-fitting label killed. -/
def guarded (source : Source context row path label) : Code (row :: path :: context) .sfin path :=
  ch% do
    let selected ← lift source.choose
    source.scored (terms.guardedWeight source)

/-- The restricted source filter: the product of the pre-update `fits`
indicators along the execution weights every path. -/
def restricted (source : Source context row path label) (rows : Val context (.list row)) :
    Code context .sfin path :=
  Code.foldM (ch% lift (pure source.initial)) (terms.guarded source) rows

/-- The statistic's context at the cursor `k`, on the fresh path at the head. -/
def afterSite (k : Val (path :: row :: path :: context) .nat) :
    Assignment (path :: row :: path :: context) (.nat :: path :: context) :=
  .cons k (.cons (.var .head) (.base (Substitution.ofRenaming (Renaming.shift [_, _, _]))))

/-- The statistic after the step at the row, of the fresh path above the row
and the old path: the prefix one row longer. -/
def statAfter : Val (path :: row :: path :: context) stat :=
  terms.stat.call (afterSite (ch% (terms.cursor.rename rowBeneath) + 1))

/-- The image of the fresh path: `(stat (k+1) x', x')`. -/
def imageValue : Val (path :: row :: path :: context) (.product stat path) :=
  ch% previous, item, updated ⊢ (terms.statAfter, updated)

/-- The guarded step followed by the image of its path under
`x' ↦ (stat (k+1) x', x')`. -/
def guardedImage (source : Source context row path label) :
    Code (row :: path :: context) .sfin (.product stat path) :=
  ch% do
    let updated ← terms.guarded source
    lift (pure terms.imageValue)

/-! #### The carried lane -/

/-- The carried state: the statistic beside the path. -/
abbrev Carried (stat path : Ty) : Ty := .product stat path

/-- The proposal's context read on the carried state, in the sampler's order. -/
def proposeSite : Assignment (Carried stat path :: row :: context) (row :: stat :: context) :=
  .cons (.var (.tail .head))
    (.cons (ch% item, carried ⊢ carried.1)
      (.base (Substitution.ofRenaming (Renaming.shift [_, _]))))

/-- A choice's context read on the carried state. -/
def choiceSite :
    Assignment (choice :: Carried stat path :: row :: context) (choice :: row :: stat :: context) :=
  .cons (.var .head)
    (.cons (.var (.tail (.tail .head)))
      (.cons (ch% item, carried, selected ⊢ carried.1)
        (.base (Substitution.ofRenaming (Renaming.shift [_, _, _])))))

/-- The choice's label, on the carried state. -/
def labelAt : Val (choice :: Carried stat path :: row :: context) label :=
  terms.embed.call choiceSite

/-- A label's context read on the carried state, beneath the choice. -/
def labelSite :
    Assignment (choice :: Carried stat path :: row :: context) (label :: row :: stat :: context) :=
  .cons terms.labelAt
    (.cons (.var (.tail (.tail .head)))
      (.cons (ch% item, carried, selected ⊢ carried.1)
        (.base (Substitution.ofRenaming (Renaming.shift [_, _, _])))))

/-- The source write's context read on the carried state, at the choice's
label. -/
def writeSite :
    Assignment (choice :: Carried stat path :: row :: context) (label :: row :: path :: context) :=
  .cons terms.labelAt
    (.cons (.var (.tail (.tail .head)))
      (.cons (ch% item, carried, selected ⊢ carried.2)
        (.base (Substitution.ofRenaming (Renaming.shift [_, _, _])))))

/-- Whether the choice's label fits, on the carried state. -/
def fitsAt : Val (choice :: Carried stat path :: row :: context) .bool :=
  terms.fits.call terms.labelSite

/-- The carried state after a choice: the statistic kept where the label does
not fit and updated where it does, and the label written into the path. -/
def next (source : Source context row path label) :
    Val (choice :: Carried stat path :: row :: context) (Carried stat path) :=
  ch% item, carried, selected ⊢
    (if terms.fitsAt then (terms.update.call choiceSite) else carried.1,
      (source.write.call terms.writeSite))

/-- The lane's weight: the choice's weight, killed where its label does not
fit. -/
def laneWeight : Val (choice :: Carried stat path :: row :: context) (.real .nonneg) :=
  ch% (terms.weight.call choiceSite) * indicator terms.fitsAt

/-- The template's lane as a weighted sampler on the carried state: propose
from the statistic, and return the next carried state with the killed weight. -/
def laneSampler (source : Source context row path label) :
    Code (Carried stat path :: row :: context) .prob
      (.product (Carried stat path) (.real .nonneg)) :=
  ch% do
    let selected ← terms.propose.call proposeSite
    return (terms.next source, terms.laneWeight)

/-- The lifted killed source's step: the lane scored by its weight, in the
fold's order. -/
def lane (source : Source context row path label) :
    Code (row :: Carried stat path :: context) .sfin (Carried stat path) :=
  let next := (terms.next source).rename (Renaming.weaken .unit)
  ((ch% do
    let selected ← lift (terms.propose.call proposeSite)
    score terms.laneWeight
    lift (pure next)) : Code (Carried stat path :: row :: context) .sfin (Carried stat path)).rename
    Laws.swap

/-- The lifted killed source: the lane folded from the start and the initial
path. -/
def lifted (source : Source context row path label) (rows : Val context (.list row)) :
    Code context .sfin (Carried stat path) :=
  Code.foldM (ch% lift (pure (terms.start, source.initial))) (terms.lane source) rows

end Terms

/-! ### A weighted point -/

/-- The barycenter of a point mass at a weighted draw is the draw's value,
weighted. -/
theorem barycenter_dirac {α : Type} {space : Space α} (value : α) (weight : NNReal) :
    Inference.barycenter (Measure.dirac (Space.product space nonnegativeBorel) (value, weight)) =
      Measure.smul (ENNReal.finite weight) (Measure.dirac space value) := by
  refine (Measure.eq_iff_lintegral _ _).mpr fun function measurable => ?_
  rw [Inference.lintegral_barycenter _ measurable,
    lintegral_dirac _ _ (Inference.weighted_integrand_measurable measurable),
    lintegral_smul_measure, lintegral_dirac _ _ measurable]
  rfl

/-! ### The premises -/

variable {environment : FirstOrderContext context} {rowType : FirstOrder row}
  {pathType : FirstOrder path} {statType : FirstOrder stat} {choiceType : FirstOrder choice}
  {labelType : FirstOrder label}

/-- A function of a list's elements that reads each element's position leaves the
list no repeats: two occurrences of one value would need two positions. -/
theorem cursor_nodup {α : Type} (cursor : α → Nat) {values : List α}
    (law : ∀ visited r rest, values = visited ++ r :: rest → cursor r = visited.length) :
    values.Nodup := by
  have all : ∀ (rest earlier : List α), values = earlier ++ rest → rest.Nodup := by
    intro rest
    induction rest with
    | nil => intro _ _; exact List.nodup_nil
    | cons r rest ih =>
        intro earlier split
        refine List.nodup_cons.mpr ⟨fun member => ?_,
          ih (earlier ++ [r]) (by simp only [split, List.append_assoc, List.singleton_append])⟩
        obtain ⟨before, after, later⟩ := List.append_of_mem member
        have first := law earlier r rest split
        have second :=
          law (earlier ++ r :: before) r after
            (by simp only [split, later, List.append_assoc, List.cons_append])
        simp only [List.length_append, List.length_cons] at second
        omega
  exact all values [] rfl

/-- The premises that make the terms a sufficient statistic for the source over
one runtime list of rows. -/
structure Witness (source : Source context row path label) (terms : Terms context row path stat choice label)
    (rows : Val context (.list row)) (rowsP : Pure rows) (environment : FirstOrderContext context)
    (rowType : FirstOrder row) (pathType : FirstOrder path) (statType : FirstOrder stat)
    (choiceType : FirstOrder choice) (labelType : FirstOrder label) where
  /-- The paths the guarded fold can reach, by the rows still to come. It is
  used only under almost-everywhere statements, so it needs no measurability. -/
  Reach : Env base context → List (row.denote base) → path.denote base → Prop
  initialP : Pure source.initial
  weightP : Pure source.weight
  writeP : Pure source.write
  cursorP : Pure terms.cursor
  statP : Pure terms.stat
  startP : Pure terms.start
  embedP : Pure terms.embed
  weightTP : Pure terms.weight
  updateP : Pure terms.update
  fitsP : Pure terms.fits
  /-- The statistic is jointly measurable in the cursor, the path and the
  environment. -/
  statM : ValueMeasurable (FirstOrderContext.cons .nat (FirstOrderContext.cons pathType environment))
    statType terms.stat statP
  chooseI : FirstOrderInterpretation (FirstOrderContext.cons rowType (FirstOrderContext.cons pathType environment))
    labelType source.choose
  proposeI : FirstOrderInterpretation (FirstOrderContext.cons rowType (FirstOrderContext.cons statType environment))
    choiceType terms.propose
  /-- The proposal followed by the label map, the source-side proposal of the
  template. -/
  embeddedI : FirstOrderInterpretation
    (FirstOrderContext.cons rowType (FirstOrderContext.cons statType environment)) labelType
    (.bind (left := .prob) (right := .prob) terms.propose (.ret terms.embed))
  /-- The cursor is the fold's index: the row at position `k` reads `k`. Rows
  that repeat a value have no such cursor (`rows_nodup`). -/
  cursor_law : ∀ ρ visited r rest, Surface.Derived.ListLaw.denoteDecode base row (rows.eval base rowsP ρ) = visited ++ r :: rest →
    terms.cursor.eval base cursorP (r, ρ) = visited.length
  /-- P1: at every reachable path, the embedded proposal at the prefix's
  statistic is the source's proposal. -/
  propose_law : ∀ ρ visited r rest x, Surface.Derived.ListLaw.denoteDecode base row (rows.eval base rowsP ρ) = visited ++ r :: rest →
    Reach ρ (r :: rest) x →
    embeddedI.kernel (r, terms.stat.eval base statP (visited.length, x, ρ), ρ) = chooseI.kernel (r, x, ρ)
  /-- P2: the choice's weight is the source weight at its label, almost
  everywhere under the proposal. -/
  weight_law : ∀ ρ visited r rest x, Surface.Derived.ListLaw.denoteDecode base row (rows.eval base rowsP ρ) = visited ++ r :: rest →
    Reach ρ (r :: rest) x →
    (proposeI.kernel (r, terms.stat.eval base statP (visited.length, x, ρ), ρ)).AE fun c =>
      terms.weight.eval base weightTP (c, r, terms.stat.eval base statP (visited.length, x, ρ), ρ) =
        source.weight.eval base weightP
          (terms.embed.eval base embedP (c, r, terms.stat.eval base statP (visited.length, x, ρ), ρ), r, x, ρ)
  /-- P3: where the label fits, the update is the statistic of the written
  path's prefix one row longer, almost everywhere under the proposal. -/
  update_law : ∀ ρ visited r rest x, Surface.Derived.ListLaw.denoteDecode base row (rows.eval base rowsP ρ) = visited ++ r :: rest →
    Reach ρ (r :: rest) x →
    (proposeI.kernel (r, terms.stat.eval base statP (visited.length, x, ρ), ρ)).AE fun c =>
      let s := terms.stat.eval base statP (visited.length, x, ρ)
      let l := terms.embed.eval base embedP (c, r, s, ρ)
      terms.fits.eval base fitsP (l, r, s, ρ) = true →
        terms.update.eval base updateP (c, r, s, ρ) =
          terms.stat.eval base statP (visited.length + 1, source.write.eval base writeP (l, r, x, ρ), ρ)
  /-- P4: the start is the statistic of the initial path's empty prefix. -/
  start_law : ∀ ρ, terms.start.eval base startP ρ =
    terms.stat.eval base statP ((0 : Nat), source.initial.eval base initialP ρ, ρ)
  /-- P4: the initial path is reachable by the whole list. -/
  reach_initial : ∀ ρ, Reach ρ (Surface.Derived.ListLaw.denoteDecode base row (rows.eval base rowsP ρ)) (source.initial.eval base initialP ρ)
  /-- P4: a surviving transition keeps reachability. -/
  reach_step : ∀ ρ visited r rest x, Surface.Derived.ListLaw.denoteDecode base row (rows.eval base rowsP ρ) = visited ++ r :: rest →
    Reach ρ (r :: rest) x →
    (proposeI.kernel (r, terms.stat.eval base statP (visited.length, x, ρ), ρ)).AE fun c =>
      let s := terms.stat.eval base statP (visited.length, x, ρ)
      let l := terms.embed.eval base embedP (c, r, s, ρ)
      terms.fits.eval base fitsP (l, r, s, ρ) = true → Reach ρ rest (source.write.eval base writeP (l, r, x, ρ))

namespace Witness

variable {source : Source context row path label} {terms : Terms context row path stat choice label}
  {rows : Val context (.list row)} {rowsP : Pure rows}
  (witness : Witness source terms rows rowsP environment rowType pathType statType choiceType
    labelType)

include witness in
/-- **A witness's rows are duplicate-free**, at every environment, because its
cursor reads a position from a row's value. -/
theorem rows_nodup (ρ : Env base context) :
    (Surface.Derived.ListLaw.denoteDecode base row (rows.eval base rowsP ρ)).Nodup :=
  cursor_nodup (fun r => terms.cursor.eval base witness.cursorP (r, ρ)) (witness.cursor_law ρ)

/-- Every supported label at every reached step fits. -/
def FitsTotal : Prop :=
  ∀ ρ visited r rest x,
    Surface.Derived.ListLaw.denoteDecode base row (rows.eval base rowsP ρ) = visited ++ r :: rest →
      witness.Reach ρ (r :: rest) x →
      (witness.chooseI.kernel (r, x, ρ)).AE fun l =>
        terms.fits.eval base witness.fitsP
            (l, r, terms.stat.eval base witness.statP (visited.length, x, ρ), ρ) = true

/-- The image `x ↦ (stat k x, x)` is measurable. -/
theorem image_measurable (k : Nat) (ρ : Env base context) :
    MeasurableMap pathType.space (FirstOrder.product statType pathType).space fun x =>
      (terms.stat.eval base witness.statP (k, x, ρ), x) :=
  Space.pair_measurable
    (MeasurableMap.comp witness.statM
      (Space.pair_measurable (MeasurableMap.constant _ _ k)
        (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ ρ))))
    (MeasurableMap.identity _)

variable
  (stepI : FirstOrderInterpretation
    (FirstOrderContext.cons rowType (FirstOrderContext.cons pathType environment)) pathType
    source.step)
  (guardedI : FirstOrderInterpretation
    (FirstOrderContext.cons rowType (FirstOrderContext.cons pathType environment)) pathType
    (terms.guarded source))
  (laneI : FirstOrderInterpretation
    (FirstOrderContext.cons rowType
      (FirstOrderContext.cons (.product statType pathType) environment))
    (.product statType pathType) (terms.lane source))
  (samplerI : FirstOrderInterpretation
    (FirstOrderContext.cons (.product statType pathType)
      (FirstOrderContext.cons rowType environment))
    (.product (.product statType pathType) (.real .nonneg)) (terms.laneSampler source))
  (imageI : FirstOrderInterpretation
    (FirstOrderContext.cons rowType (FirstOrderContext.cons pathType environment))
    (.product statType pathType) (terms.guardedImage source))

include witness

set_option linter.unusedSectionVars false in
/-- The carried state's statistic, read beneath a value, is pure. -/
theorem carriedFirst_pure {fresh : Ty} :
    Pure (Phrase.projectFirst (.var (.tail .head)) : Val
      (fresh :: Terms.Carried stat path :: row :: context) stat) := by
  simp only [Core.Pure, Phrase.admitted, statType.total, pathType.total,
    (FirstOrder.product statType pathType).total, Bool.and_self]

set_option linter.unusedSectionVars false in
/-- The carried state's path, read beneath a value, is pure. -/
theorem carriedSecond_pure {fresh : Ty} :
    Pure (Phrase.projectSecond (.var (.tail .head)) : Val
      (fresh :: Terms.Carried stat path :: row :: context) path) := by
  simp only [Core.Pure, Phrase.admitted, statType.total, pathType.total,
    (FirstOrder.product statType pathType).total, Bool.and_self]

/-- Every image of the choice's site is pure. -/
theorem choiceSite_pure :
    ∀ {ty : Ty} (boundVar : Var (choice :: row :: stat :: context) ty),
      Pure ((Terms.choiceSite (path := path)).get boundVar) :=
  Assignment.pure_cons
    (by exact choiceType.total)
    (Assignment.pure_cons
      (by exact rowType.total)
      (Assignment.pure_cons
        (by exact witness.carriedFirst_pure)
        fun boundVar => by exact (environment.lookup boundVar).total))

/-- The choice's label on the carried state is pure. -/
theorem labelAt_pure : Pure (terms.labelAt (path := path)) :=
  call_pure witness.embedP _ witness.choiceSite_pure

/-- Every image of the label's site is pure. -/
theorem labelSite_pure :
    ∀ {ty : Ty} (boundVar : Var (label :: row :: stat :: context) ty),
      Pure ((terms.labelSite (path := path)).get boundVar) :=
  Assignment.pure_cons
    (by exact witness.labelAt_pure)
    (Assignment.pure_cons
      (by exact rowType.total)
      (Assignment.pure_cons
        (by exact witness.carriedFirst_pure)
        fun boundVar => by exact (environment.lookup boundVar).total))

/-- Every image of the write's site is pure. -/
theorem writeSite_pure :
    ∀ {ty : Ty} (boundVar : Var (label :: row :: path :: context) ty),
      Pure ((terms.writeSite (stat := stat)).get boundVar) :=
  Assignment.pure_cons
    (by exact witness.labelAt_pure)
    (Assignment.pure_cons
      (by exact rowType.total)
      (Assignment.pure_cons
        (by exact witness.carriedSecond_pure)
        fun boundVar => by exact (environment.lookup boundVar).total))

/-- Whether the choice's label fits, on the carried state, is pure. -/
theorem fitsAt_pure : Pure (terms.fitsAt (path := path)) :=
  call_pure witness.fitsP _ witness.labelSite_pure

/-- The lane's weight is pure. -/
theorem laneWeight_pure : Pure (terms.laneWeight (path := path)) := by
  simp only [Core.Pure, Terms.laneWeight, Terms.indicator, Phrase.admitted,
    call_pure witness.weightTP _ witness.choiceSite_pure, witness.fitsAt_pure, Bool.and_self]

/-- The next carried state is pure. -/
theorem next_pure : Pure (terms.next source) := by
  simp only [Core.Pure, Terms.next, Phrase.admitted, witness.fitsAt_pure, statType.total,
    pathType.total, (FirstOrder.product statType pathType).total,
    call_pure witness.updateP _ witness.choiceSite_pure,
    call_pure witness.writeP _ witness.writeSite_pure, Bool.and_self]

/-! #### Sites and their evaluations -/

omit witness in
/-- A weakened value reads the environment beneath its new binder. -/
theorem eval_weakened {current : Ctx} {ty : Ty} (value : Val current ty) (pure : Pure value)
    (weakPure : Pure (value.rename (Renaming.weaken .unit))) (environment : Env base current) :
    (value.rename (Renaming.weaken .unit)).eval base weakPure ((), environment) =
      value.eval base pure environment := by
  rw [Phrase.eval_rename]
  simp only [JDen.comap, Renaming.eval_weaken]

set_option linter.unusedSectionVars false in
/-- Every image of the proposal's site is pure. -/
theorem proposeSite_pure :
    ∀ {ty : Ty} (boundVar : Var (row :: stat :: context) ty),
      Pure ((Terms.proposeSite (path := path)).get boundVar) :=
  Assignment.pure_cons
    (by exact rowType.total)
    (Assignment.pure_cons
      (by
        simp only [Core.Pure, Phrase.admitted, statType.total, pathType.total,
          (FirstOrder.product statType pathType).total, Bool.and_self])
      fun boundVar => by exact (environment.lookup boundVar).total)

/-- The choice's label on the carried state is its label at the carried
statistic. -/
theorem labelAt_eval (c : choice.denote base) (current : (Terms.Carried stat path).denote base)
    (r : row.denote base) (ρ : Env base context) :
    terms.labelAt.eval base witness.labelAt_pure (c, current, r, ρ) =
      terms.embed.eval base witness.embedP (c, r, current.1, ρ) := by
  refine (eval_call_pure witness.embedP _ witness.choiceSite_pure _ _).trans ?_
  rw [assignment_eval_eq_evalV]
  simp only [Terms.choiceSite, evalV_cons, evalV_base, evalV_ofRenaming, Renaming.eval,
    Renaming.shift_cons, Renaming.shift_nil, phrase_eval, Var.get, Env.tabulate_get]

/-- Whether the choice's label fits, on the carried state. -/
theorem fitsAt_eval (c : choice.denote base) (current : (Terms.Carried stat path).denote base)
    (r : row.denote base) (ρ : Env base context) :
    terms.fitsAt.eval base witness.fitsAt_pure (c, current, r, ρ) =
      terms.fits.eval base witness.fitsP
        (terms.embed.eval base witness.embedP (c, r, current.1, ρ), r, current.1, ρ) := by
  refine (eval_call_pure witness.fitsP _ witness.labelSite_pure _ _).trans ?_
  rw [assignment_eval_eq_evalV]
  simp only [Terms.labelSite, evalV_cons, evalV_base, evalV_ofRenaming, Renaming.eval,
    Renaming.shift_cons, Renaming.shift_nil, phrase_eval, Var.get, Env.tabulate_get,
    ← congrFun (Phrase.eval_eq_evalV base _ witness.labelAt_pure), witness.labelAt_eval]

/-- The lane's weight at a choice: the choice's weight, times one where its
label fits and zero where it does not. -/
theorem laneWeight_eval (c : choice.denote base) (current : (Terms.Carried stat path).denote base)
    (r : row.denote base) (ρ : Env base context) :
    terms.laneWeight.eval base witness.laneWeight_pure (c, current, r, ρ) =
      NNReal.mul (terms.weight.eval base witness.weightTP (c, r, current.1, ρ))
        (cond
          (terms.fits.eval base witness.fitsP
            (terms.embed.eval base witness.embedP (c, r, current.1, ρ), r, current.1, ρ))
          NNReal.one NNReal.zero) := by
  simp only [Terms.laneWeight, Terms.indicator, phrase_eval]
  rw [eval_call_pure witness.weightTP _ witness.choiceSite_pure, assignment_eval_eq_evalV,
    witness.fitsAt_eval]
  simp only [Terms.choiceSite, evalV_cons, evalV_base, evalV_ofRenaming, Renaming.eval,
    Renaming.shift_cons, Renaming.shift_nil, phrase_eval, Var.get, Env.tabulate_get]
  cases terms.fits.eval base witness.fitsP
    (terms.embed.eval base witness.embedP (c, r, current.1, ρ), r, current.1, ρ) with
  | true => exact congrArg (NNReal.mul _) NNReal.ofRat_one
  | false => exact congrArg (NNReal.mul _) NNReal.ofRat_zero

/-- The next carried state at a choice. -/
theorem next_eval (c : choice.denote base) (current : (Terms.Carried stat path).denote base)
    (r : row.denote base) (ρ : Env base context) :
    (terms.next source).eval base witness.next_pure (c, current, r, ρ) =
      (cond
          (terms.fits.eval base witness.fitsP
            (terms.embed.eval base witness.embedP (c, r, current.1, ρ), r, current.1, ρ))
          (terms.update.eval base witness.updateP (c, r, current.1, ρ)) current.1,
        source.write.eval base witness.writeP
          (terms.embed.eval base witness.embedP (c, r, current.1, ρ), r, current.2, ρ)) := by
  simp only [Terms.next, phrase_eval, Var.get]
  rw [witness.fitsAt_eval, eval_call_pure witness.updateP _ witness.choiceSite_pure,
    assignment_eval_eq_evalV, eval_call_pure witness.writeP _ witness.writeSite_pure,
    assignment_eval_eq_evalV]
  simp only [Terms.choiceSite, Terms.writeSite, evalV_cons, evalV_base, evalV_ofRenaming,
    Renaming.eval, Renaming.shift_cons, Renaming.shift_nil, phrase_eval, Var.get, Env.tabulate_get,
    ← congrFun (Phrase.eval_eq_evalV base _ witness.labelAt_pure), witness.labelAt_eval]
  cases terms.fits.eval base witness.fitsP
    (terms.embed.eval base witness.embedP (c, r, current.1, ρ), r, current.1, ρ) <;> rfl

/-- The safety of every image of the proposal's site. -/
theorem proposeSite_safe :
    ∀ {ty : Ty} (boundVar : Var (row :: stat :: context) ty),
      Safe ((Terms.proposeSite (path := path)).get boundVar) Measure.Set.univ :=
  fun boundVar => Safe.of_pure (witness.proposeSite_pure boundVar) _

/-- The lane at a carried state binds the proposal at its statistic through
the killed weight and the next carried state. -/
theorem lane_factor
    (laneI : FirstOrderInterpretation
      (FirstOrderContext.cons rowType
        (FirstOrderContext.cons (.product statType pathType) environment))
      (.product statType pathType) (terms.lane source))
    (r : row.denote base) (current : (Terms.Carried stat path).denote base) (ρ : Env base context) :
    ∃ K : Kernel choiceType.space (FirstOrder.product statType pathType).space,
      laneI.kernel (r, current, ρ) = (witness.proposeI.kernel (r, current.1, ρ)).bind K ∧
        ∀ c,
          K c =
            Measure.smul
              (ENNReal.finite
                (terms.laneWeight.eval base witness.laneWeight_pure (c, current, r, ρ)))
              (Measure.dirac _
                ((terms.next source).eval base witness.next_pure (c, current, r, ρ))) := by
  have nextWeak : Pure ((terms.next source).rename (Renaming.weaken .unit)) :=
    (Phrase.admitted_rename _ _).trans witness.next_pure
  have proposeAt : FirstOrderInterpretation
      (FirstOrderContext.cons (.product statType pathType)
        (FirstOrderContext.cons rowType environment))
      choiceType (terms.propose.call Terms.proposeSite) :=
    witness.proposeI.call _ _ witness.proposeSite_safe
  have body : FirstOrderInterpretation
      (FirstOrderContext.cons choiceType
        (FirstOrderContext.cons (.product statType pathType)
          (FirstOrderContext.cons rowType environment)))
      (.product statType pathType)
      (.bind (left := .sfin) (right := .sfin) (.score terms.laneWeight)
        (.lift (.ret ((terms.next source).rename (Renaming.weaken .unit))))) :=
    (FirstOrderInterpretation.score witness.laneWeight_pure).bind
      (FirstOrderInterpretation.ret nextWeak).lift
  refine ⟨body.kernel.precomp (fun value => (value, current, r, ρ))
      (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _)),
    ?_, fun c => ?_⟩
  · refine (FirstOrderInterpretation.kernel_rename_apply laneI (proposeAt.lift.bind body) _).trans
      ?_
    have swapped : Laws.swap.eval base (r, current, ρ) = (current, r, ρ) := by
      apply Env.ext base
      intro ty bound
      simp only [Renaming.eval, Var.get_tabulate]
      cases bound with
      | head => rfl
      | tail bound => cases bound <;> rfl
    rw [swapped,
      FirstOrderInterpretation.kernel_bind_apply choiceType (proposeAt.lift.bind body) body,
      FirstOrderInterpretation.kernel_lift_apply,
      FirstOrderInterpretation.kernel_call_apply _ witness.proposeI witness.proposeSite_pure
        witness.proposeSite_safe,
      assignment_eval_eq_evalV]
    simp only [Terms.proposeSite, evalV_cons, evalV_base, evalV_ofRenaming, Renaming.eval,
      Renaming.shift_cons, Renaming.shift_nil, phrase_eval, Var.get, Env.tabulate_get]
  · rw [Kernel.precomp_apply,
      FirstOrderInterpretation.kernel_bind_apply FirstOrder.unit body
        (FirstOrderInterpretation.ret nextWeak).lift,
      FirstOrderInterpretation.kernel_score_apply _ witness.laneWeight_pure, Measure.smul_bind,
      Measure.dirac_bind, Kernel.precomp_apply, FirstOrderInterpretation.kernel_lift_apply,
      FirstOrderInterpretation.kernel_ret_eval nextWeak, eval_weakened _ witness.next_pure]

/-- The lane's sampler at a carried state binds the proposal at its statistic
through the next carried state paired with the killed weight. -/
theorem sampler_factor
    (samplerI : FirstOrderInterpretation
      (FirstOrderContext.cons (.product statType pathType)
        (FirstOrderContext.cons rowType environment))
      (.product (.product statType pathType) (.real .nonneg)) (terms.laneSampler source))
    (r : row.denote base) (current : (Terms.Carried stat path).denote base) (ρ : Env base context) :
    ∃ K : Kernel choiceType.space (FirstOrder.product (.product statType pathType) (.real .nonneg)).space,
      samplerI.kernel (current, r, ρ) = (witness.proposeI.kernel (r, current.1, ρ)).bind K ∧
        ∀ c,
          K c =
            Measure.dirac _
              ((terms.next source).eval base witness.next_pure (c, current, r, ρ),
                terms.laneWeight.eval base witness.laneWeight_pure (c, current, r, ρ)) := by
  have pairPure : Pure (Phrase.pair (terms.next source) terms.laneWeight) := by
    simp only [Core.Pure, Phrase.admitted, witness.next_pure, witness.laneWeight_pure,
      Bool.and_self]
  have returned : FirstOrderInterpretation
      (FirstOrderContext.cons choiceType
        (FirstOrderContext.cons (.product statType pathType)
          (FirstOrderContext.cons rowType environment)))
      (.product (.product statType pathType) (.real .nonneg))
      (.ret (Phrase.pair (terms.next source) terms.laneWeight)) :=
    FirstOrderInterpretation.ret pairPure
  refine ⟨returned.kernel.precomp (fun value => (value, current, r, ρ))
      (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _)),
    ?_, fun c => ?_⟩
  · refine (FirstOrderInterpretation.kernel_bind_apply choiceType samplerI returned _).trans ?_
    rw [FirstOrderInterpretation.kernel_call_apply _ witness.proposeI witness.proposeSite_pure
        witness.proposeSite_safe,
      assignment_eval_eq_evalV]
    simp only [Terms.proposeSite, evalV_cons, evalV_base, evalV_ofRenaming, Renaming.eval,
      Renaming.shift_cons, Renaming.shift_nil, phrase_eval, Var.get, Env.tabulate_get]
  · rw [Kernel.precomp_apply, FirstOrderInterpretation.kernel_ret_eval pairPure]
    simp only [phrase_eval]

/-- Every image of the path's prefix site at the cursor is pure. -/
theorem prefixSite_pure :
    ∀ {ty : Ty} (boundVar : Var (.nat :: path :: context) ty),
      Pure ((Terms.prefixSite (row := row) terms.cursorAt).get boundVar) :=
  Assignment.pure_cons
    (by exact (Phrase.admitted_rename _ _).trans witness.cursorP)
    (Assignment.pure_cons
      (by exact pathType.total) fun boundVar => by exact (environment.lookup boundVar).total)

/-- The statistic of the path's visited prefix is pure. -/
theorem statAt_pure : Pure (terms.statAt (label := label)) :=
  call_pure witness.statP _ witness.prefixSite_pure

/-- Every image of the label's site on the path is pure. -/
theorem atPath_pure :
    ∀ {ty : Ty} (boundVar : Var (label :: row :: stat :: context) ty),
      Pure ((terms.atPath (path := path)).get boundVar) :=
  Assignment.pure_cons
    (by exact labelType.total)
    (Assignment.pure_cons
      (by exact rowType.total)
      (Assignment.pure_cons
        (by exact witness.statAt_pure)
        fun boundVar => by exact (environment.lookup boundVar).total))

/-- The guarded weight is pure. -/
theorem guardedWeight_pure : Pure (terms.guardedWeight source) := by
  have indicatorPure : Pure (Terms.indicator terms.fits) := by
    simp only [Core.Pure, Terms.indicator, Phrase.admitted, witness.fitsP, Bool.and_self]
  have guard : Pure (Phrase.call (Terms.indicator terms.fits) terms.atPath) :=
    call_pure indicatorPure _ witness.atPath_pure
  simp only [Core.Pure, Terms.guardedWeight, Phrase.admitted, witness.weightP, Bool.true_and]
  exact guard

/-- The guarded weight at a label: the source weight, times one where the
label fits the statistic at the row's cursor and zero where it does not. -/
theorem guardedWeight_eval (l : label.denote base) (r : row.denote base) (x : path.denote base)
    (ρ : Env base context) :
    (terms.guardedWeight source).eval base witness.guardedWeight_pure (l, r, x, ρ) =
      NNReal.mul (source.weight.eval base witness.weightP (l, r, x, ρ))
        (cond
          (terms.fits.eval base witness.fitsP
            (l, r,
              terms.stat.eval base witness.statP
                (terms.cursor.eval base witness.cursorP (r, ρ), x, ρ),
              ρ))
          NNReal.one NNReal.zero) := by
  have indicatorPure : Pure (Terms.indicator terms.fits) := by
    simp only [Core.Pure, Terms.indicator, Phrase.admitted, witness.fitsP, Bool.and_self]
  have site : RePPL.Ch.Syntax.Binding.Substitution.eval base terms.atPath.substitution
        witness.atPath_pure (l, r, x, ρ) =
      (l, r,
        terms.stat.eval base witness.statP (terms.cursor.eval base witness.cursorP (r, ρ), x, ρ),
        ρ) := by
    simp only [↓assignment_eval_eq_evalV, Phrase.eval_eq_evalV, Terms.atPath, evalV_cons,
      evalV_base, evalV_ofRenaming, Terms.statAt, evalV_call, JDen.comap, Terms.prefixSite,
      Terms.cursorAt, Phrase.evalV_rename, Terms.rowBeneath, Renaming.eval, Renaming.shift_cons,
      Renaming.shift_nil, Env.tabulate, phrase_eval, Var.get, Env.tabulate_get]
  simp only [Terms.guardedWeight, phrase_eval]
  rw [eval_call_pure indicatorPure _ witness.atPath_pure, site]
  simp only [Terms.indicator, phrase_eval]
  cases terms.fits.eval base witness.fitsP
    (l, r, terms.stat.eval base witness.statP (terms.cursor.eval base witness.cursorP (r, ρ), x, ρ), ρ) with
  | true => exact congrArg (NNReal.mul _) NNReal.ofRat_one
  | false => exact congrArg (NNReal.mul _) NNReal.ofRat_zero

/-- Every image of the site one row past the cursor is pure. -/
theorem afterSite_pure :
    ∀ {ty : Ty} (boundVar : Var (.nat :: path :: context) ty),
      Pure
        ((Terms.afterSite (row := row)
            (.natAdd (terms.cursor.rename Terms.rowBeneath) (.nat 1))).get
          boundVar) :=
  Assignment.pure_cons
    (by
      simp only [Core.Pure, Phrase.admitted, Phrase.admitted_rename, witness.cursorP,
        Bool.and_self])
    (Assignment.pure_cons
      (by exact pathType.total) fun boundVar => by exact (environment.lookup boundVar).total)

/-- The image value `(stat (k+1) x', x')` is pure. -/
theorem imageValue_pure : Pure terms.imageValue := by
  simp only [Core.Pure, Terms.imageValue, Phrase.admitted, Terms.statAfter,
    call_pure witness.statP _ witness.afterSite_pure, pathType.total, Bool.and_self]

/-- The image value at a written path: the statistic one row past the
cursor. -/
theorem imageValue_eval (x' : path.denote base) (r : row.denote base) (x : path.denote base)
    (ρ : Env base context) :
    terms.imageValue.eval base witness.imageValue_pure (x', r, x, ρ) =
      (terms.stat.eval base witness.statP
          (Nat.add (terms.cursor.eval base witness.cursorP (r, ρ)) 1, x', ρ),
        x') := by
  simp only [Terms.imageValue, phrase_eval, Var.get, Terms.statAfter]
  rw [eval_call_pure witness.statP _ witness.afterSite_pure]
  refine congrArg (fun sited => (terms.stat.eval base witness.statP sited, x')) ?_
  simp only [Terms.afterSite, RePPL.Ch.Syntax.Binding.Substitution.eval, Env.tabulate,
    Assignment.substitution, Assignment.get_cons_head, Assignment.get_cons_tail,
    Assignment.get_base, Substitution.ofRenaming, Renaming.shift_cons, Renaming.shift_nil,
    phrase_eval, Var.get, Env.tabulate_get, Phrase.eval_rename, JDen.comap, Terms.rowBeneath,
    Renaming.eval]
  rfl

/-- The start beside the initial path is pure. -/
theorem startPair_pure :
    Pure (Phrase.pair terms.start source.initial : Val context (.product stat path)) := by
  simp only [Core.Pure, Phrase.admitted, witness.startP, witness.initialP, Bool.and_self]

/-- The guarded step binds the source's proposal through the source weight,
killed where the label does not fit the statistic at the cursor, and the
written path. -/
theorem guarded_factor
    (guardedI : FirstOrderInterpretation
      (FirstOrderContext.cons rowType (FirstOrderContext.cons pathType environment)) pathType
      (terms.guarded source))
    (r : row.denote base) (x : path.denote base) (ρ : Env base context) :
    ∃ K : Kernel labelType.space pathType.space,
      guardedI.kernel (r, x, ρ) = (witness.chooseI.kernel (r, x, ρ)).bind K ∧
        ∀ l,
          K l =
            Measure.smul
              (ENNReal.finite (NNReal.mul (source.weight.eval base witness.weightP (l, r, x, ρ))
                (cond
                  (terms.fits.eval base witness.fitsP
                    (l, r,
                      terms.stat.eval base witness.statP
                        (terms.cursor.eval base witness.cursorP (r, ρ), x, ρ),
                      ρ))
                  NNReal.one NNReal.zero)))
              (Measure.dirac _ (source.write.eval base witness.writeP (l, r, x, ρ))) := by
  have writeWeak : Pure (source.write.rename (Renaming.weaken .unit)) :=
    (Phrase.admitted_rename _ _).trans witness.writeP
  have body : FirstOrderInterpretation
      (FirstOrderContext.cons labelType
        (FirstOrderContext.cons rowType (FirstOrderContext.cons pathType environment)))
      pathType (source.scored (terms.guardedWeight source)) :=
    (FirstOrderInterpretation.score witness.guardedWeight_pure).bind
      (FirstOrderInterpretation.ret writeWeak).lift
  refine ⟨body.kernel.precomp (fun value => (value, r, x, ρ))
      (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _)),
    ?_, fun l => ?_⟩
  · refine (FirstOrderInterpretation.kernel_bind_apply labelType guardedI body (r, x, ρ)).trans ?_
    rw [FirstOrderInterpretation.kernel_lift_apply]
  · rw [Kernel.precomp_apply]
    refine (FirstOrderInterpretation.kernel_bind_apply FirstOrder.unit body
        (FirstOrderInterpretation.ret writeWeak).lift _).trans
      ?_
    rw [FirstOrderInterpretation.kernel_score_apply _ witness.guardedWeight_pure, Measure.smul_bind,
      Measure.dirac_bind, Kernel.precomp_apply, FirstOrderInterpretation.kernel_lift_apply,
      FirstOrderInterpretation.kernel_ret_eval writeWeak, eval_weakened _ witness.writeP,
      witness.guardedWeight_eval]

/-- The source step binds the source's proposal through the source weight and
the written path. -/
theorem step_factor
    (stepI : FirstOrderInterpretation
      (FirstOrderContext.cons rowType (FirstOrderContext.cons pathType environment)) pathType
      source.step)
    (r : row.denote base) (x : path.denote base) (ρ : Env base context) :
    ∃ K : Kernel labelType.space pathType.space,
      stepI.kernel (r, x, ρ) = (witness.chooseI.kernel (r, x, ρ)).bind K ∧
        ∀ l,
          K l =
            Measure.smul (ENNReal.finite (source.weight.eval base witness.weightP (l, r, x, ρ)))
              (Measure.dirac _ (source.write.eval base witness.writeP (l, r, x, ρ))) := by
  have writeWeak : Pure (source.write.rename (Renaming.weaken .unit)) :=
    (Phrase.admitted_rename _ _).trans witness.writeP
  have body : FirstOrderInterpretation
      (FirstOrderContext.cons labelType
        (FirstOrderContext.cons rowType (FirstOrderContext.cons pathType environment)))
      pathType (source.scored source.weight) :=
    (FirstOrderInterpretation.score witness.weightP).bind
      (FirstOrderInterpretation.ret writeWeak).lift
  refine ⟨body.kernel.precomp (fun value => (value, r, x, ρ))
      (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _)),
    ?_, fun l => ?_⟩
  · refine (FirstOrderInterpretation.kernel_bind_apply labelType stepI body (r, x, ρ)).trans ?_
    rw [FirstOrderInterpretation.kernel_lift_apply]
  · rw [Kernel.precomp_apply]
    refine (FirstOrderInterpretation.kernel_bind_apply FirstOrder.unit body
        (FirstOrderInterpretation.ret writeWeak).lift _).trans
      ?_
    rw [FirstOrderInterpretation.kernel_score_apply _ witness.weightP, Measure.smul_bind,
      Measure.dirac_bind, Kernel.precomp_apply, FirstOrderInterpretation.kernel_lift_apply,
      FirstOrderInterpretation.kernel_ret_eval writeWeak, eval_weakened _ witness.writeP]

/-- The guarded image is the guarded step pushed through the image one row
past the cursor. -/
theorem image_map
    (guardedI : FirstOrderInterpretation
      (FirstOrderContext.cons rowType (FirstOrderContext.cons pathType environment)) pathType
      (terms.guarded source))
    (imageI : FirstOrderInterpretation
      (FirstOrderContext.cons rowType (FirstOrderContext.cons pathType environment))
      (.product statType pathType) (terms.guardedImage source))
    (ρ : Env base context) (k : Nat) (r : row.denote base) (x : path.denote base)
    (cursorAt : Nat.add (terms.cursor.eval base witness.cursorP (r, ρ)) 1 = k) :
    imageI.kernel (r, x, ρ) =
      (guardedI.kernel (r, x, ρ)).map
        (fun x' => (terms.stat.eval base witness.statP (k, x', ρ), x'))
        (witness.image_measurable k ρ) := by
  refine (FirstOrderInterpretation.kernel_bind_apply pathType imageI
      (FirstOrderInterpretation.ret witness.imageValue_pure).lift (r, x, ρ)).trans
    ?_
  rw [FirstOrderInterpretation.kernel_congr (imageI.source (a := pathType)) guardedI rfl]
  refine Eq.trans ?_ (Measure.bind_deterministic _ _ (witness.image_measurable k ρ))
  refine congrArg (Measure.bind _) (Kernel.ext fun x' => ?_)
  rw [Kernel.precomp_apply, FirstOrderInterpretation.kernel_lift_apply,
    FirstOrderInterpretation.kernel_ret_eval witness.imageValue_pure, Kernel.deterministic_apply,
    witness.imageValue_eval, cursorAt]

/-- The guarded step from a reachable path settles on the paths the remaining
rows reach: P1 identifies its proposal with the template's, under which a
fitting label reaches, and a label that does not fit weighs zero. -/
theorem guarded_settles
    (guardedI : FirstOrderInterpretation
      (FirstOrderContext.cons rowType (FirstOrderContext.cons pathType environment)) pathType
      (terms.guarded source))
    (ρ : Env base context) (visited : List (row.denote base)) (r : row.denote base)
    (rest : List (row.denote base)) (x : path.denote base)
    (position : Surface.Derived.ListLaw.denoteDecode base row (rows.eval base rowsP ρ) =
      visited ++ r :: rest)
    (reached : witness.Reach ρ (r :: rest) x) :
    Settles (guardedI.kernel (r, x, ρ)) (witness.Reach ρ rest) := by
  obtain ⟨K, bound, point⟩ := witness.guarded_factor guardedI r x ρ
  rw [bound, ← witness.propose_law ρ visited r rest x position reached,
    FirstOrderInterpretation.kernel_bind_apply choiceType witness.embeddedI
      (FirstOrderInterpretation.ret witness.embedP) _,
    FirstOrderInterpretation.kernel_congr (witness.embeddedI.source (a := choiceType))
      witness.proposeI rfl]
  refine settles_bind
    (good := fun l =>
      terms.fits.eval base witness.fitsP
            (l, r, terms.stat.eval base witness.statP (visited.length, x, ρ), ρ) = true →
        witness.Reach ρ rest (source.write.eval base witness.writeP (l, r, x, ρ)))
    (settles_bind (settles_of_ae (witness.reach_step ρ visited r rest x position reached))
      fun c fitting => ?_)
    fun l fitting => ?_
  · rw [Kernel.precomp_apply, FirstOrderInterpretation.kernel_ret_eval witness.embedP]
    exact settles_dirac fitting
  · rw [point, witness.cursor_law ρ visited r rest position]
    refine settles_smul_dirac fun nonzero => fitting ?_
    cases fits : terms.fits.eval base witness.fitsP
        (l, r, terms.stat.eval base witness.statP (visited.length, x, ρ), ρ) with
    | true => rfl
    | false =>
        rw [fits] at nonzero
        simp only [Bool.cond_false, NNReal.mul_zero] at nonzero
        exact absurd rfl nonzero

/-- The guarded image at a reachable path binds the proposal at the prefix's
statistic through the source weight at the choice's label, killed where it
does not fit, and the image of the written path. -/
theorem image_factor
    (imageI : FirstOrderInterpretation
      (FirstOrderContext.cons rowType (FirstOrderContext.cons pathType environment))
      (.product statType pathType) (terms.guardedImage source))
    (ρ : Env base context) (visited : List (row.denote base)) (r : row.denote base)
    (rest : List (row.denote base)) (x : path.denote base)
    (position : Surface.Derived.ListLaw.denoteDecode base row (rows.eval base rowsP ρ) =
      visited ++ r :: rest)
    (reached : witness.Reach ρ (r :: rest) x) :
    ∃ K : Kernel choiceType.space (FirstOrder.product statType pathType).space,
      imageI.kernel (r, x, ρ) =
          (witness.proposeI.kernel
              (r, terms.stat.eval base witness.statP (visited.length, x, ρ), ρ)).bind
            K ∧
        ∀ c,
          let st := terms.stat.eval base witness.statP (visited.length, x, ρ)
          let l := terms.embed.eval base witness.embedP (c, r, st, ρ)
          K c =
            Measure.smul
              (ENNReal.finite (NNReal.mul (source.weight.eval base witness.weightP (l, r, x, ρ))
                (cond (terms.fits.eval base witness.fitsP (l, r, st, ρ)) NNReal.one NNReal.zero)))
              (Measure.dirac _
                (terms.stat.eval base witness.statP
                    (visited.length + 1, source.write.eval base witness.writeP (l, r, x, ρ), ρ),
                  source.write.eval base witness.writeP (l, r, x, ρ))) := by
  have cursorAt := witness.cursor_law ρ visited r rest position
  obtain ⟨guardedK, bound, point⟩ := witness.guarded_factor (imageI.source (a := pathType)) r x ρ
  have labelled : FirstOrderInterpretation
      (FirstOrderContext.cons choiceType
        (FirstOrderContext.cons rowType (FirstOrderContext.cons statType environment)))
      labelType (.ret terms.embed) := FirstOrderInterpretation.ret witness.embedP
  refine ⟨((labelled.kernel.precomp
          (fun value => (value, r, terms.stat.eval base witness.statP (visited.length, x, ρ), ρ))
          (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _))).comp
        guardedK).map
      (fun x' => (terms.stat.eval base witness.statP (visited.length + 1, x', ρ), x'))
      (witness.image_measurable _ ρ),
    ?_, fun c => ?_⟩
  · rw [witness.image_map (imageI.source (a := pathType)) imageI ρ (visited.length + 1) r x
        (congrArg (fun n : Nat => n + 1) cursorAt),
      bound, ← witness.propose_law ρ visited r rest x position reached,
      FirstOrderInterpretation.kernel_bind_apply choiceType witness.embeddedI labelled,
      FirstOrderInterpretation.kernel_congr (witness.embeddedI.source (a := choiceType))
        witness.proposeI rfl,
      Measure.bind_assoc, Measure.map_bind]
  · show ((labelled.kernel _).bind guardedK).map _ _ = _
    rw [FirstOrderInterpretation.kernel_ret_eval witness.embedP, Measure.dirac_bind, point,
      cursorAt, Measure.map_smul, Measure.map_dirac]

/-- T1: at every reachable path, the lane from the statistic of the visited
prefix is the guarded step pushed through `x' ↦ (stat (k+1) x', x')`. -/
@[trust_claim] theorem lane_law (ρ : Env base context) (visited : List (row.denote base))
    (r : row.denote base) (rest : List (row.denote base)) (x : path.denote base)
    (position : Surface.Derived.ListLaw.denoteDecode base row (rows.eval base rowsP ρ) =
      visited ++ r :: rest)
    (reached : witness.Reach ρ (r :: rest) x) :
    laneI.kernel (r, (terms.stat.eval base witness.statP (visited.length, x, ρ), x), ρ) =
      imageI.kernel (r, x, ρ) := by
  obtain ⟨laneK, laneBind, lanePoint⟩ := witness.lane_factor laneI r
    (terms.stat.eval base witness.statP (visited.length, x, ρ), x) ρ
  obtain ⟨imageK, imageBind, imagePoint⟩ := witness.image_factor imageI ρ visited r rest x position reached
  -- The two kernels agree at almost every choice: P2 matches the weights and
  -- P3 the statistic where the label fits, and both weigh zero where it does
  -- not.
  have agree :
      (witness.proposeI.kernel
            (r, terms.stat.eval base witness.statP (visited.length, x, ρ), ρ)).AEEq
          (fun c => laneK c) (fun c => imageK c) := by
    refine ((witness.weight_law ρ visited r rest x position reached).and
        (witness.update_law ρ visited r rest x position reached)).mono
      ?_
    intro c ⟨weighs, updates⟩
    show laneK c = imageK c
    rw [lanePoint, imagePoint]
    rw [witness.laneWeight_eval, witness.next_eval]
    by_cases fits : terms.fits.eval base witness.fitsP
        (terms.embed.eval base witness.embedP
          (c, r, terms.stat.eval base witness.statP (visited.length, x, ρ), ρ), r,
          terms.stat.eval base witness.statP (visited.length, x, ρ), ρ) = true
    · simp only [fits, Bool.cond_true]
      rw [weighs, updates fits]
    · have unfit := Bool.eq_false_iff.mpr fits
      simp only [unfit, Bool.cond_false, NNReal.mul_zero]
      change Measure.smul ENNReal.zero _ = Measure.smul ENNReal.zero _
      rw [Measure.zero_smul, Measure.zero_smul]
  rw [laneBind, imageBind]
  exact Measure.bind_congr_ae _ agree

/-- The lane's sampler is properly weighted for the lane at every carried
state, reachable or not: the hypothesis `prefixPopulationStep_law` asks. -/
@[trust_claim] theorem lane_properlyWeighted (ρ : Env base context) (r : row.denote base)
    (current : (Terms.Carried stat path).denote base) :
    Inference.ProperlyWeighted (laneI.kernel (r, current, ρ))
      (samplerI.kernel (current, r, ρ)) := by
  obtain ⟨laneK, laneBind, lanePoint⟩ := witness.lane_factor laneI r current ρ
  obtain ⟨samplerK, samplerBind, samplerPoint⟩ := witness.sampler_factor samplerI r current ρ
  have probability := samplerI.kernel_isProbability (current, r, ρ)
  refine ⟨probability, ?_⟩
  rw [samplerBind, Inference.barycenter_bind, laneBind]
  refine congrArg (Measure.bind _) (Kernel.ext fun c => ?_)
  rw [Inference.barycenterKernel_apply, samplerPoint, lanePoint]
  exact barycenter_dirac _ _

/-- Under `FitsTotal`, the guarded step is the source step at every reachable
path. -/
@[trust_claim] theorem guarded_eq_step (total : witness.FitsTotal) (ρ : Env base context)
    (visited : List (row.denote base)) (r : row.denote base) (rest : List (row.denote base))
    (x : path.denote base)
    (position : Surface.Derived.ListLaw.denoteDecode base row (rows.eval base rowsP ρ) =
      visited ++ r :: rest)
    (reached : witness.Reach ρ (r :: rest) x) :
    guardedI.kernel (r, x, ρ) = stepI.kernel (r, x, ρ) := by
  obtain ⟨guardedK, guardedBind, guardedPoint⟩ := witness.guarded_factor guardedI r x ρ
  obtain ⟨stepK, stepBind, stepPoint⟩ := witness.step_factor stepI r x ρ
  have agree : (witness.chooseI.kernel (r, x, ρ)).AEEq (fun l => guardedK l)
      (fun l => stepK l) := by
    refine (total ρ visited r rest x position reached).mono ?_
    intro l fits
    show guardedK l = stepK l
    rw [guardedPoint, stepPoint, witness.cursor_law ρ visited r rest position, fits]
    simp only [Bool.cond_true, NNReal.mul_one]
  rw [guardedBind, stepBind]
  exact Measure.bind_congr_ae _ agree

variable
  (restrictedI : FirstOrderInterpretation environment pathType (terms.restricted source rows))
  (filterI : FirstOrderInterpretation environment pathType (source.filter rows))
  (liftedI : FirstOrderInterpretation environment (.product statType pathType)
    (terms.lifted source rows))

include guardedI stepI in
/-- Under `FitsTotal`, the restricted filter is the source filter. -/
@[trust_claim] theorem restricted_eq_source (total : witness.FitsTotal) (ρ : Env base context) :
    restrictedI.kernel ρ = filterI.kernel ρ := by
  have rowsSafe : Safe rows Measure.Set.univ := Safe.of_pure rowsP _
  have start : FirstOrderInterpretation environment pathType (.lift (.ret source.initial)) :=
    (FirstOrderInterpretation.ret witness.initialP).lift
  refine (FirstOrderInterpretation.kernel_foldM restrictedI start guardedI rowsP rowsSafe ρ).trans
    (Eq.trans ?_ (FirstOrderInterpretation.kernel_foldM filterI start stepI rowsP rowsSafe ρ).symm)
  refine (Measure.map_id _).symm.trans (map_foldList_guarded (read := fun _ x => x)
    (measurable := fun _ => MeasurableMap.identity _) (step := guardedI.stepKernelAt ρ)
    (move := stepI.stepKernelAt ρ) (Good := fun _ remaining => witness.Reach ρ remaining) _
    (Measure.map_id _).symm ?_ ?_ ?_).1
  · rw [FirstOrderInterpretation.kernel_lift_apply start,
      FirstOrderInterpretation.kernel_ret_eval witness.initialP]
    exact settles_dirac (witness.reach_initial ρ)
  · intro visited y remaining x path reached
    refine (Measure.map_id _).trans ?_
    rw [FirstOrderInterpretation.stepKernelAt, FirstOrderInterpretation.stepKernelAt,
      Kernel.precomp_apply, Kernel.precomp_apply]
    exact witness.guarded_eq_step stepI guardedI total ρ visited y remaining x path reached
  · intro visited y remaining x path reached
    rw [FirstOrderInterpretation.stepKernelAt, Kernel.precomp_apply]
    exact witness.guarded_settles guardedI ρ visited y remaining x path reached

include guardedI laneI imageI in
/-- T1 over the fold: the lifted killed source is the restricted filter pushed
through `x ↦ (stat n x, x)`, where `n` is the number of rows. -/
@[trust_claim] theorem fold_law (ρ : Env base context) :
    liftedI.kernel ρ =
      (restrictedI.kernel ρ).map
        (fun x =>
          (terms.stat.eval base witness.statP
              ((Surface.Derived.ListLaw.denoteDecode base row (rows.eval base rowsP ρ)).length, x,
                ρ),
            x))
        (witness.image_measurable _ ρ) := by
  have rowsSafe : Safe rows Measure.Set.univ := Safe.of_pure rowsP _
  have restrictedStart : FirstOrderInterpretation environment pathType
      (.lift (.ret source.initial)) := (FirstOrderInterpretation.ret witness.initialP).lift
  have liftedStart : FirstOrderInterpretation environment (.product statType pathType)
      (.lift (.ret (.pair terms.start source.initial))) :=
    (FirstOrderInterpretation.ret witness.startPair_pure).lift
  have restrictedFold : restrictedI.kernel ρ = _ :=
    FirstOrderInterpretation.kernel_foldM restrictedI restrictedStart guardedI rowsP rowsSafe ρ
  refine (FirstOrderInterpretation.kernel_foldM liftedI liftedStart laneI rowsP rowsSafe ρ).trans ?_
  rw [restrictedFold]
  refine (map_foldList_guarded
    (read := fun visited x => (terms.stat.eval base witness.statP (visited.length, x, ρ), x))
    (measurable := fun _ => witness.image_measurable _ ρ) (step := guardedI.stepKernelAt ρ)
    (move := laneI.stepKernelAt ρ) (Good := fun _ remaining => witness.Reach ρ remaining)
    (Surface.Derived.ListLaw.denoteDecode base row (rows.eval base rowsP ρ))
    (initial := restrictedStart.kernel ρ) (abstractStart := liftedStart.kernel ρ) ?_ ?_ ?_
    ?_).1.symm
  · rw [FirstOrderInterpretation.kernel_lift_apply liftedStart,
      FirstOrderInterpretation.kernel_ret_eval witness.startPair_pure,
      FirstOrderInterpretation.kernel_lift_apply restrictedStart,
      FirstOrderInterpretation.kernel_ret_eval witness.initialP, Measure.map_dirac]
    refine congrArg (Measure.dirac _) ?_
    simp only [phrase_eval]
    exact congrArg (fun st => (st, source.initial.eval base witness.initialP ρ))
      (witness.start_law ρ)
  · rw [FirstOrderInterpretation.kernel_lift_apply restrictedStart,
      FirstOrderInterpretation.kernel_ret_eval witness.initialP]
    exact settles_dirac (witness.reach_initial ρ)
  · intro visited y remaining x path' reached
    rw [FirstOrderInterpretation.stepKernelAt, FirstOrderInterpretation.stepKernelAt,
      Kernel.precomp_apply, Kernel.precomp_apply,
      witness.lane_law laneI imageI ρ visited y remaining x path' reached]
    refine (witness.image_map guardedI imageI ρ _ y x ?_).symm
    rw [List.length_append, List.length_singleton]
    exact congrArg (fun n : Nat => n + 1) (witness.cursor_law ρ visited y remaining path')
  · intro visited y remaining x path' reached
    rw [FirstOrderInterpretation.stepKernelAt, Kernel.precomp_apply]
    exact witness.guarded_settles guardedI ρ visited y remaining x path' reached

end Witness

end RePPL.Inference.SMC.Statistic.Contract

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
