import RePPL.Ch.HigherOrder.MemoChain.Cache
import Problib.Measure.Kernel.Pi.Collapse
import Problib.Measure.Integral.Density.Change
import Problib.Measure.Integral.Lebesgue.Algebra
import Problib.Measure.Integral.Lebesgue.Measure
import Problib.Measure.Integral.Lebesgue.Transport
import Trust.Claim

set_option autoImplicit false

/-!
# Eliminating a finite scored memo block

A memo block draws a table over the naturals, reads it at the keys an
assignment gives `n` items, scores each item at its entry, and returns the
assignment with the entries. The assignment is in the context, so every law
below is a family in it and the outer environment.

Given a mass and a posterior whose product is the block's scored law at every
used key (`Factorizes`), the block's assignment marginal scores the product of
the used keys' masses (`memo_block_marginal`), and the block is that score
followed by posterior draws read at the same keys (`memo_block_reconstruct`).
An allocation drawn before the table composes by `bind`. Moving a source's
allocation ahead of its reads is the source's premise, not proved here.

The proof is Problib's `IsProduct.collapse`, read through the memoizer's
product law on the table's carrier.
-/

namespace RePPL.Ch.HigherOrder

open Problib Problib.QuasiBorel

/-- An assignment of `n` items to natural keys. -/
abbrev Assignment (n : Nat) : Ty := .tensor [n] .nat

/-- A finite scored memo block. `body` draws the table's value at a key and
sees neither the assignment nor the table. `score item` is the item's
likelihood of the value at its key, and sees that value, the assignment and the
outer context, not the table. -/
structure MemoBlock (context : Ctx) (n : Nat) (result : Ty) where
  body : Code (.nat :: context) .prob result
  score : Fin n → Val (result :: Assignment n :: context) .nnreal

namespace MemoBlock

variable {context : Ctx} {n : Nat} {result : Ty} (b : MemoBlock context n result)

/-- The key the assignment gives an item. -/
def itemKey {current : Ctx} (assignment : Val current (Assignment n)) (item : Fin n) :
    Val current .nat :=
  .tensorIndex assignment (.literal (.index [n]) (item, ()))

/-- The entries a table holds at the items' keys, item by item. -/
def readItems {current : Ctx} (table : Val current (.arrow .nat result))
    (assignment : Val current (Assignment n)) : Val current (.tensor [n] result) :=
  .tabulate (.app (table.weaken _) (.tensorIndex (assignment.weaken _) (.var .head)))

/-- The assignment with the entries of the table at the head. -/
def returned : Val (.arrow .nat result :: Assignment n :: context)
    (.product (Assignment n) (.tensor [n] result)) :=
  .pair (.var (.tail .head)) (readItems (.var .head) (.var (.tail .head)))

/-- The body beneath the assignment. -/
def body' : Code (.nat :: Assignment n :: context) .prob result :=
  b.body.rename (Renaming.lift (Renaming.weaken _))

/-- A product of nonnegative values, one per listed item. -/
def productOver {current : Ctx} (items : List (Fin n)) (factor : Fin n → Val current .nnreal) :
    Val current .nnreal :=
  items.foldr (fun item total => .nnrealMul (factor item) total) (.nnrat 1)

/-- The product of every item's score at its entry, with the table at the head. -/
def weight : Val (.arrow .nat result :: Assignment n :: context) .nnreal :=
  productOver (List.finRange n) fun item => ((b.score item).rename (Renaming.lift (Renaming.weaken _))).subst
    (Substitution.single (.app (.var .head) (itemKey (.var (.tail .head)) item)))

/-- Draw the table, score every item at its entry, and return the assignment
with the entries. -/
def source : Code (Assignment n :: context) .sfin (.product (Assignment n) (.tensor [n] result)) :=
  Phrase.bind (left := .prob) (right := .sfin) (.mem .nat b.body')
    (Phrase.bind (left := .sfin) (right := .sfin) (.score b.weight)
      ((Phrase.lift (Phrase.ret returned)).weaken .unit))

/-- The product of the scores of the items the assignment sends to the key at
the head, at the value above it. -/
def localWeight : Val (result :: .nat :: Assignment n :: context) .nnreal :=
  productOver (List.finRange n) fun item => .ite (.natEq (itemKey (.var (.tail (.tail .head))) item) (.var (.tail .head)))
    ((b.score item).rename (Renaming.lift (Renaming.weaken _))) (.nnrat 1)

/-- One key's scored law: the body at the key, scored by the items assigned to it. -/
def localScored : Code (.nat :: Assignment n :: context) .sfin result :=
  Phrase.bind (left := .prob) (right := .sfin) b.body'
    (Phrase.bind (left := .sfin) (right := .sfin) (.score b.localWeight)
      ((Phrase.lift (Phrase.ret (.var .head))).weaken .unit))

/-- Whether one of `others` has the same key as `item`. -/
def sameKeyIn {current : Ctx} (assignment : Val current (Assignment n)) (item : Fin n)
    (others : List (Fin n)) : Val current .bool :=
  others.foldr
    (fun other rest => .ite (.natEq (itemKey assignment other) (itemKey assignment item)) (.bool true) rest)
    (.bool false)

/-- Whether a later item has the same key as `item`: `item` is not its key's
last item. -/
def later {current : Ctx} (assignment : Val current (Assignment n)) (item : Fin n) : Val current .bool :=
  sameKeyIn assignment item ((List.finRange n).filter fun other => item < other)

/-- The mass at an item's key. -/
def massAt (mass : Val (.nat :: Assignment n :: context) .nnreal) (item : Fin n) :
    Val (Assignment n :: context) .nnreal :=
  mass.subst (Substitution.single (itemKey (.var .head) item))

/-- The product of the masses at the assignment's distinct keys: each key's
mass counted at its last item. -/
def collapsedWeight (mass : Val (.nat :: Assignment n :: context) .nnreal) :
    Val (Assignment n :: context) .nnreal :=
  productOver (List.finRange n) fun item => .ite (later (.var .head) item) (.nnrat 1) (massAt mass item)

/-- Score the used keys' masses and return the assignment. -/
def collapsedBlock (mass : Val (.nat :: Assignment n :: context) .nnreal) :
    Code (Assignment n :: context) .sfin (Assignment n) :=
  Phrase.bind (left := .sfin) (right := .sfin) (.score (collapsedWeight mass))
    ((Phrase.lift (Phrase.ret (.var .head))).weaken .unit)

/-- Draw a table of posteriors and return the assignment with the entries at
the items' keys. -/
def reconstructBlock (posterior : Code (.nat :: Assignment n :: context) .prob result) :
    Code (Assignment n :: context) .prob (.product (Assignment n) (.tensor [n] result)) :=
  Phrase.bind (left := .prob) (right := .prob) (.mem .nat posterior) (.ret returned)

/-- The block after a random allocation drawn without the table. -/
def joint (allocation : Code context .sfin (Assignment n)) :
    Code context .sfin (.product (Assignment n) (.tensor [n] result)) :=
  Phrase.bind (left := .sfin) (right := .sfin) allocation b.source

/-- The allocation reweighted by the used keys' masses. -/
def collapsed (allocation : Code context .sfin (Assignment n))
    (mass : Val (.nat :: Assignment n :: context) .nnreal) : Code context .sfin (Assignment n) :=
  Phrase.bind (left := .sfin) (right := .sfin) allocation (collapsedBlock mass)

/-- The collapsed allocation followed by posterior draws at its keys. -/
def reconstructed (allocation : Code context .sfin (Assignment n))
    (mass : Val (.nat :: Assignment n :: context) .nnreal)
    (posterior : Code (.nat :: Assignment n :: context) .prob result) :
    Code context .sfin (.product (Assignment n) (.tensor [n] result)) :=
  Phrase.bind (left := .sfin) (right := .sfin) (collapsed allocation mass) (.lift (reconstructBlock posterior))

/-- The constituents the interpretation reads. -/
structure Ready : Prop where
  body : Interpretable b.body
  firstOrder : Semantics.FirstOrder result
  score : ∀ item, Interpretable (b.score item)

/-! ### Interpretability -/

/-- Closes `Interpretable` goals whose leaves are hypotheses or `True`. -/
local macro "parts" : tactic =>
  `(tactic| repeat' first | assumption | exact True.intro | refine And.intro ?_ ?_)

variable {b}

theorem single_images {current : Ctx} {bound : Ty} {replacement : Val current bound}
    (interpretable : Interpretable replacement) :
    SubstitutionInterpretable (Substitution.single replacement) := fun boundVar => by
  cases boundVar with
  | head => exact interpretable
  | tail => exact True.intro

theorem productOver_interpretable {current : Ctx} (items : List (Fin n))
    {factor : Fin n → Val current .nnreal} (factorI : ∀ item, Interpretable (factor item)) :
    Interpretable (productOver items factor) := by
  induction items with
  | nil => exact True.intro
  | cons item rest induction => exact ⟨factorI item, induction⟩

theorem returned_interpretable :
    Interpretable (returned (context := context) (n := n) (result := result)) := by
  parts

theorem liftRet_interpretable {current : Ctx} {ty : Ty} {value : Val current ty}
    (interpretable : Interpretable value) : Interpretable (Phrase.lift (Phrase.ret value)) :=
  interpretable

theorem body'_interpretable (ready : b.Ready) : Interpretable b.body' :=
  ready.body.rename _

theorem weightFactor_interpretable (ready : b.Ready) (item : Fin n) :
    Interpretable (((b.score item).rename (Renaming.lift (Renaming.weaken (.arrow .nat result)))).subst
      (Substitution.single (.app (.var .head) (itemKey (.var (.tail .head)) item)))) :=
  ((ready.score item).rename _).subst _ (single_images (by parts))

theorem weight_interpretable (ready : b.Ready) : Interpretable b.weight :=
  productOver_interpretable _ (weightFactor_interpretable ready)

theorem source_interpretable (ready : b.Ready) : Interpretable b.source :=
  ⟨Interpretable.mem_firstOrder .nat (body'_interpretable ready) ready.firstOrder,
    weight_interpretable ready, (liftRet_interpretable returned_interpretable).rename _⟩

theorem localFactor_interpretable (ready : b.Ready) (item : Fin n) :
    Interpretable (Phrase.ite (.natEq (itemKey (.var (.tail (.tail .head))) item) (.var (.tail .head)))
      ((b.score item).rename (Renaming.lift (Renaming.weaken .nat))) (.nnrat 1)) := by
  have scoreI := (ready.score item).rename (Renaming.lift (Renaming.weaken .nat))
  parts

theorem localWeight_interpretable (ready : b.Ready) : Interpretable b.localWeight :=
  productOver_interpretable _ (localFactor_interpretable ready)

theorem localScored_interpretable (ready : b.Ready) : Interpretable b.localScored :=
  ⟨body'_interpretable ready, localWeight_interpretable ready,
    (liftRet_interpretable (value := .var (context := result :: .nat :: Assignment n :: context) .head)
      True.intro).rename _⟩

theorem sameKeyIn_interpretable {current : Ctx} {assignment : Val current (Assignment n)}
    (assignmentI : Interpretable assignment) (item : Fin n) (others : List (Fin n)) :
    Interpretable (sameKeyIn assignment item others) := by
  induction others with
  | nil => exact True.intro
  | cons other rest induction => parts

theorem massAt_interpretable {mass : Val (.nat :: Assignment n :: context) .nnreal}
    (massI : Interpretable mass) (item : Fin n) : Interpretable (massAt mass item) :=
  massI.subst _ (single_images (by parts))

theorem collapsedFactor_interpretable {mass : Val (.nat :: Assignment n :: context) .nnreal}
    (massI : Interpretable mass) (item : Fin n) :
    Interpretable (Phrase.ite (later (.var .head) item) (.nnrat 1) (massAt mass item)) := by
  exact ⟨sameKeyIn_interpretable (assignment := .var (context := Assignment n :: context) .head) True.intro item _, True.intro, massAt_interpretable massI item⟩

theorem collapsedWeight_interpretable {mass : Val (.nat :: Assignment n :: context) .nnreal}
    (massI : Interpretable mass) : Interpretable (collapsedWeight (context := context) mass) :=
  productOver_interpretable _ (collapsedFactor_interpretable massI)

theorem collapsedBlock_interpretable {mass : Val (.nat :: Assignment n :: context) .nnreal}
    (massI : Interpretable mass) : Interpretable (collapsedBlock (context := context) mass) :=
  ⟨collapsedWeight_interpretable massI,
    (liftRet_interpretable (value := .var (context := Assignment n :: context) .head) True.intro).rename _⟩

theorem reconstructBlock_interpretable (ready : b.Ready)
    {posterior : Code (.nat :: Assignment n :: context) .prob result} (posteriorI : Interpretable posterior) :
    Interpretable (reconstructBlock posterior) :=
  ⟨Interpretable.mem_firstOrder .nat posteriorI ready.firstOrder, returned_interpretable⟩

/-! ### Values at a point -/

section Values

open Problib.Real

/-- A conditional is the branch its condition selects. -/
theorem interpret_ite_apply {current : Ctx} {ty : Ty} {condition : Val current .bool}
    {left right : Val current ty} (interpretable : Interpretable (Phrase.ite condition left right))
    (conditionI : Interpretable condition) (leftI : Interpretable left) (rightI : Interpretable right)
    (input : (environment current).Carrier) :
    interpret (Phrase.ite condition left right) interpretable input =
      cond (interpret condition conditionI input) (interpret left leftI input)
        (interpret right rightI input) := by
  change (match interpret condition conditionI input with
    | true => interpret left leftI input
    | false => interpret right rightI input) = _
  cases interpret condition conditionI input <;> rfl

theorem finite_one {current : Ctx} (input : (environment current).Carrier) :
    ENNReal.finite (interpret (Phrase.nnrat (context := current) 1) True.intro input) = ENNReal.one :=
  ENNReal.ofRat_one

/-- A product of values reads as the product of their readings. -/
theorem finite_productOver {current : Ctx} (items : List (Fin n)) (factor : Fin n → Val current .nnreal)
    (factorI : ∀ item, Interpretable (factor item)) (interpretable : Interpretable (productOver items factor))
    (input : (environment current).Carrier) :
    ENNReal.finite (interpret (productOver items factor) interpretable input) =
      Measure.Pi.massProduct items fun item =>
        ENNReal.finite (interpret (factor item) (factorI item) input) := by
  induction items with
  | nil => exact finite_one input
  | cons item rest induction =>
      rw [Measure.Pi.massProduct_cons, ← induction (productOver_interpretable rest factorI)]
      exact (ENNReal.finite_mul_finite _ _).symm

/-- The weight reads every item's score at the table's value at its key. -/
theorem finite_weight (ready : b.Ready) (table : (space (.arrow .nat result)).Carrier)
    (assignment : (space (Assignment n)).Carrier) (outer : (environment context).Carrier) :
    ENNReal.finite (interpret b.weight (weight_interpretable ready) (table, (assignment, outer))) =
      Measure.Pi.massProduct (List.finRange n) fun item =>
        ENNReal.finite (interpret (b.score item) (ready.score item)
          (table (assignment (item, ())), (assignment, outer))) := by
  refine (finite_productOver _ _ (weightFactor_interpretable ready) _ _).trans
    (congrArg (Measure.Pi.massProduct _) (funext fun item => congrArg ENNReal.finite ?_))
  have renamedI := (ready.score item).rename (Renaming.lift (Renaming.weaken (.arrow .nat result)))
  exact (interpret_subst_at ((b.score item).rename (Renaming.lift (Renaming.weaken (.arrow .nat result))))
      renamedI (Substitution.single (.app (.var .head) (itemKey (.var (.tail .head)) item)))
      (single_images (by parts)) (weightFactor_interpretable ready item) (table, (assignment, outer))
      (table (assignment (item, ())), (table, (assignment, outer))) fun boundVar => by
        cases boundVar <;> rfl).trans
    (interpret_rename_at (b.score item) (ready.score item) _ renamedI (table (assignment (item, ())), (table, (assignment, outer)))
      (table (assignment (item, ())), (assignment, outer)) fun boundVar => by cases boundVar <;> rfl)

/-- The local weight reads the scores of the items at the key. -/
theorem finite_localWeight (ready : b.Ready) (value : (space result).Carrier) (key : Nat)
    (assignment : (space (Assignment n)).Carrier) (outer : (environment context).Carrier)
    (keys : Fin n → Nat) (keyed : ∀ item, assignment (item, ()) = keys item) :
    ENNReal.finite (interpret b.localWeight (localWeight_interpretable ready)
        (value, (key, (assignment, outer)))) =
      Measure.Pi.massProduct (List.finRange n) fun item =>
        if keys item = key then
          ENNReal.finite (interpret (b.score item) (ready.score item) (value, (assignment, outer)))
        else ENNReal.one := by
  refine (finite_productOver _ _ (localFactor_interpretable ready) _ _).trans
    (congrArg (Measure.Pi.massProduct _) (funext fun item => ?_))
  have scoreI := (ready.score item).rename (Renaming.lift (Renaming.weaken .nat))
  refine (congrArg ENNReal.finite (interpret_ite_apply (localFactor_interpretable ready item) (by parts)
    scoreI (by parts) (value, (key, (assignment, outer))))).trans ?_
  show ENNReal.finite (cond (Nat.beq (assignment (item, ())) key) _ _) = _
  rw [keyed item]
  cases decided : Nat.beq (keys item) key
  · rw [ite_eq_right (Nat.ne_of_beq_eq_false decided)]
    exact finite_one _
  · rw [ite_eq_left (Nat.eq_of_beq_eq_true decided)]
    exact congrArg ENNReal.finite (interpret_rename_at (b.score item) (ready.score item) _ scoreI _
      (value, (assignment, outer)) fun boundVar => by cases boundVar <;> rfl)

/-- `sameKeyIn` holds when some listed item has the item's key. -/
theorem sameKeyIn_apply {current : Ctx} {assignment : Val current (Assignment n)}
    (assignmentI : Interpretable assignment) (item : Fin n) (others : List (Fin n))
    (interpretable : Interpretable (sameKeyIn assignment item others))
    (input : (environment current).Carrier) (keys : Fin n → Nat)
    (keyed : ∀ item, interpret assignment assignmentI input (item, ()) = keys item) :
    interpret (sameKeyIn assignment item others) interpretable input = decide (keys item ∈ others.map keys) := by
  induction others with
  | nil => rfl
  | cons other rest induction =>
      refine (interpret_ite_apply (condition := .natEq (itemKey assignment other) (itemKey assignment item))
        (left := .bool true) interpretable (by parts) True.intro (sameKeyIn_interpretable assignmentI item rest)
        input).trans ?_
      show cond (Nat.beq (interpret assignment assignmentI input (other, ()))
        (interpret assignment assignmentI input (item, ()))) true
          (interpret (sameKeyIn assignment item rest) (sameKeyIn_interpretable assignmentI item rest) input) = _
      rw [keyed other, keyed item, induction (sameKeyIn_interpretable assignmentI item rest)]
      cases decided : Nat.beq (keys other) (keys item)
      · simp [Ne.symm (Nat.ne_of_beq_eq_false decided)]
      · simp [Nat.eq_of_beq_eq_true decided]

/-- The mass at an item reads the mass at the item's key. -/
theorem massAt_apply {mass : Val (.nat :: Assignment n :: context) .nnreal} (massI : Interpretable mass)
    (item : Fin n) (assignment : (space (Assignment n)).Carrier) (outer : (environment context).Carrier) :
    interpret (massAt mass item) (massAt_interpretable massI item) (assignment, outer) =
      interpret mass massI (assignment (item, ()), (assignment, outer)) :=
  interpret_subst_at mass massI (Substitution.single (itemKey (.var .head) item)) (single_images (by parts))
    (massAt_interpretable massI item) (assignment, outer) (assignment (item, ()), (assignment, outer))
    fun boundVar => by cases boundVar <;> rfl

theorem massProduct_congr {items : List (Fin n)} {left right : Fin n → ENNReal}
    (same : ∀ item ∈ items, left item = right item) :
    Measure.Pi.massProduct items left = Measure.Pi.massProduct items right := by
  induction items with
  | nil => rfl
  | cons item rest induction =>
      rw [Measure.Pi.massProduct_cons, Measure.Pi.massProduct_cons, same item (List.Mem.head _),
        induction fun other member => same other (List.Mem.tail _ member)]

/-- Over a strictly increasing list, the product over the distinct keys counts
each key at its last item. -/
theorem massProduct_distinct {items : List (Fin n)} (increasing : items.Pairwise (· < ·))
    (keys : Fin n → Nat) (masses : Nat → ENNReal) :
    Measure.Pi.massProduct (Measure.Pi.distinct (items.map keys)) masses =
      Measure.Pi.massProduct items fun item =>
        if keys item ∈ (items.filter fun other => item < other).map keys then ENNReal.one
        else masses (keys item) := by
  induction items with
  | nil => rfl
  | cons first rest induction =>
      obtain ⟨above, restIncreasing⟩ := List.pairwise_cons.mp increasing
      have own : (first :: rest).filter (fun other => first < other) = rest := by
        rw [List.filter_cons, ite_eq_right (by simp)]
        exact List.filter_eq_self.mpr fun other member => by simpa using above other member
      have others : ∀ item ∈ rest, (first :: rest).filter (fun other => item < other) =
          rest.filter fun other => item < other := fun item member => by
        rw [List.filter_cons, ite_eq_right]
        simpa using Fin.le_of_lt (above item member)
      rw [Measure.Pi.massProduct_cons, own,
        massProduct_congr fun item member => by rw [others item member], ← induction restIncreasing]
      show Measure.Pi.massProduct (Measure.Pi.distinct (keys first :: rest.map keys)) masses = _
      by_cases member : keys first ∈ rest.map keys
      · rw [show Measure.Pi.distinct (keys first :: rest.map keys) =
            Measure.Pi.distinct (rest.map keys) from ite_eq_left member, ite_eq_left member,
          ENNReal.one_mul]
      · rw [show Measure.Pi.distinct (keys first :: rest.map keys) =
            keys first :: Measure.Pi.distinct (rest.map keys) from ite_eq_right member,
          ite_eq_right member, Measure.Pi.massProduct_cons]

/-- The collapsed weight is the product of the masses at the distinct keys. -/
theorem finite_collapsedWeight {mass : Val (.nat :: Assignment n :: context) .nnreal}
    (massI : Interpretable mass) (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) (keys : Fin n → Nat)
    (keyed : ∀ item, assignment (item, ()) = keys item) :
    ENNReal.finite (interpret (collapsedWeight mass) (collapsedWeight_interpretable massI)
        (assignment, outer)) =
      Measure.Pi.massProduct (Measure.Pi.distinct ((List.finRange n).map keys))
        fun key => ENNReal.finite (interpret mass massI (key, (assignment, outer))) := by
  rw [massProduct_distinct (List.pairwise_lt_finRange n)]
  refine (finite_productOver _ _ (collapsedFactor_interpretable massI) _ _).trans
    (congrArg (Measure.Pi.massProduct _) (funext fun item => ?_))
  have laterI := sameKeyIn_interpretable (assignment := .var (context := Assignment n :: context) .head)
    True.intro item ((List.finRange n).filter fun other => item < other)
  refine (congrArg ENNReal.finite (interpret_ite_apply (collapsedFactor_interpretable massI item) laterI
    (by parts) (massAt_interpretable massI item) (assignment, outer))).trans ?_
  change ENNReal.finite (cond (interpret (sameKeyIn (.var .head) item _) laterI (assignment, outer)) _ _) = _
  rw [sameKeyIn_apply (assignment := .var (context := Assignment n :: context) .head) True.intro item _ laterI (assignment, outer) keys keyed, Bool.cond_decide]
  by_cases member : keys item ∈ ((List.finRange n).filter fun other => item < other).map keys
  · rw [ite_eq_left member, ite_eq_left member]
    exact finite_one _
  · rw [ite_eq_right member, ite_eq_right member, massAt_apply massI item assignment outer, keyed item]

end Values

/-! ### Laws on the carrier -/

section Carrier

open Problib.Real Problib.Measure Problib.Measure.Measure

/-- A weight read through a first-order carrier is measurable. -/
theorem finite_measurable {ty : Ty} (evidence : Semantics.FirstOrder ty)
    (weight : Hom (atomic evidence) (space .nnreal)) :
    ENNRealMeasurable evidence.space fun value => ENNReal.finite (weight value) := by
  have measurable := atomic_measurable evidence (Hom.comp scoreValue weight)
    (space .unit).toMeasurable.univ
  have equal : (fun value => ENNReal.finite (weight value)) =
      fun value => ((Hom.comp scoreValue weight) value).val Set.univ := funext fun value => by
    rw [← QuasiBorel.SFinite.mass_apply]
    change ENNReal.finite (weight value) = QuasiBorel.SFinite.mass _ (scoreValue (weight value))
    rw [scoreValue_apply, QuasiBorel.SFinite.mass_map, QuasiBorel.SFinite.mass_score]
  exact (congrArg (ENNRealMeasurable evidence.space) equal).mpr measurable

/-- Read on the carrier, a probability law scored pointwise and returned is the
law's measure with the score as its density. -/
theorem lawMeasure_scored {ty : Ty} (evidence : Semantics.FirstOrder ty)
    (law : (laws .prob (space ty)).Carrier) (kernel : Hom (space ty) (QuasiBorel.SFinite.object (space ty)))
    (weight : (space ty).Carrier → ENNReal)
    (pointwise : ∀ value, (kernel value).val =
      Measure.smul (weight value) (QuasiBorel.SFinite.pure (space ty) value).val) :
    lawMeasure .sfin evidence (QuasiBorel.SFinite.bind (Laws.embed .prob _ law) kernel) =
      (lawMeasure .prob evidence law).withDensity fun value => weight (ofAtomic evidence value) := by
  apply Measure.ext
  intro set measurable
  have preimage : (space ty).toMeasurable.Measurable (Set.preimage (toAtomic evidence) set) :=
    toAtomic_measurable evidence measurable
  rw [withDensity_apply _ _ measurable, ← lintegral_indicator _ _ measurable, lawMeasure_eq .sfin]
  refine (Measure.map_apply _ _ _ measurable).trans ?_
  change (QuasiBorel.SFinite.bind _ kernel).val _ = _
  rw [QuasiBorel.SFinite.bind_val, bind_apply _ _ (by exact preimage)]
  change lintegral _ (fun value => (kernel value).val _) = _
  rw [lintegral_embed evidence law kernel (by exact preimage)]
  apply lintegral_congr
  intro value
  have back : Set.preimage (toAtomic evidence) set (ofAtomic evidence value) ↔ set value := by
    show set (toAtomic evidence (ofAtomic evidence value)) ↔ set value
    rw [toAtomic_ofAtomic]
  rw [pointwise, smul_apply_measurable _ _ (by exact preimage), QuasiBorel.SFinite.pure_val, dirac_apply _ _ (by exact preimage)]
  by_cases member : set value
  · rw [ennrealIndicator_of_mem member, ite_eq_left (back.mpr member), ENNReal.mul_one]
  · rw [ennrealIndicator_of_not_mem member, ite_eq_right fun inside => member (back.mp inside),
      ENNReal.mul_zero]

/-- Read on the carrier, a scaled probability law is the scaled measure. -/
theorem lawMeasure_scale {ty : Ty} (evidence : Semantics.FirstOrder ty) (factor : ENNReal)
    (law : (laws .prob (space ty)).Carrier) :
    lawMeasure .sfin evidence (QuasiBorel.SFinite.scale (space ty) (factor, Laws.embed .prob _ law)) =
      Measure.smul factor (lawMeasure .prob evidence law) := by
  rw [lawMeasure_eq .sfin, lawMeasure_eq .prob]
  change (QuasiBorel.SFinite.scale _ _).val.map _ _ = _
  rw [QuasiBorel.SFinite.scale_val, map_smul]

/-- `ofAtomic` is measurable from the carrier into the induced measurable space. -/
theorem ofAtomic_measurable {ty : Ty} (evidence : Semantics.FirstOrder ty) :
    MeasurableMap evidence.space (QuasiBorel.Space.toMeasurable (space ty)) (ofAtomic evidence) := by
  have read : MeasurableMap evidence.space (QuasiBorel.Space.toMeasurable (atomic evidence))
      (fun value => value) := by
    show MeasurableMap evidence.space
      (QuasiBorel.Space.toMeasurable (QuasiBorel.Space.ofMeasurable Measure.Real.borel evidence.space))
      (fun value => value)
    rw [QuasiBorel.Space.toMeasurable_of_standardBorel_real evidence.standardBorel]
    exact MeasurableMap.identity evidence.space
  intro set measurable
  exact read ((ofAtomic evidence).toMeasurable measurable)

/-- An s-finite law is determined by its measure on the carrier. -/
theorem lawMeasure_sfin_injective {ty : Ty} (evidence : Semantics.FirstOrder ty)
    {first second : (laws .sfin (space ty)).Carrier}
    (equal : lawMeasure .sfin evidence first = lawMeasure .sfin evidence second) : first = second := by
  have back : ∀ law : (laws .sfin (space ty)).Carrier,
      (lawMeasure .sfin evidence law).map (ofAtomic evidence) (ofAtomic_measurable evidence) =
        (Laws.embed .sfin _ law).val := fun law => by
    rw [lawMeasure_eq .sfin]
    apply Measure.ext
    intro set measurable
    rw [Measure.map_apply _ _ _ (by exact measurable)]
    refine (Measure.map_apply _ _ _ (ofAtomic_measurable evidence (by exact measurable))).trans ?_
    refine congrArg (Laws.embed .sfin _ law).val (funext fun value => ?_)
    show set (ofAtomic evidence (toAtomic evidence value)) = set value
    rw [ofAtomic_toAtomic]
  exact QuasiBorel.SFinite.Law.ext ((back first).symm.trans
    ((congrArg (fun measure => measure.map (ofAtomic evidence) (ofAtomic_measurable evidence)) equal).trans
      (back second)))

/-- The block's identity at one measurable set: binding the memoizer's law
against a kernel that scores the items' entries is the used keys' masses times
binding the posteriors' memoizer against the entries alone. -/
theorem memo_collapse_apply {current : Ctx} (firstOrder : Semantics.FirstOrder result)
    (body posterior : Hom (environment (.nat :: current)) (laws .prob (space result)))
    (input : (environment current).Carrier) (keys : Fin n → Nat)
    {score : Fin n → result.denote Semantics.base → ENNReal}
    (scoreMeasurable : ∀ item, ENNRealMeasurable firstOrder.space (score item))
    {mass : Nat → NNReal}
    (factor : ∀ item, (lawMeasure .prob firstOrder (body (keys item, input))).withDensity
        (Pi.localScore keys score (keys item)) =
      Measure.smul (ENNReal.finite (mass (keys item)))
        (lawMeasure .prob firstOrder (posterior (keys item, input))))
    {codomain : Space QuasiBorel.SFinite.realSource}
    (scored entries : Hom (space (.arrow .nat result)) (QuasiBorel.SFinite.object codomain))
    {set : Set codomain.Carrier} (measurable : codomain.toMeasurable.Measurable set)
    {integrand : (Fin n → result.denote Semantics.base) → ENNReal}
    (integrandMeasurable : ENNRealMeasurable (Space.pi fun _ : Fin n => firstOrder.space) integrand)
    (scoredAt : ∀ table, (scored (ofAtomic (.memo .nat firstOrder) table)).val set =
      ENNReal.mul (Pi.massProduct (List.finRange n) fun item => score item (table (keys item)))
        (integrand fun item => table (keys item)))
    (entriesAt : ∀ table, (entries (ofAtomic (.memo .nat firstOrder) table)).val set =
      integrand fun item => table (keys item)) :
    (QuasiBorel.SFinite.bind (Laws.embed .prob _ (memValue .nat firstOrder body input)) scored).val set =
      ENNReal.mul (Pi.massProduct (Pi.distinct ((List.finRange n).map keys)) fun key =>
          ENNReal.finite (mass key))
        ((QuasiBorel.SFinite.bind (Laws.embed .prob _ (memValue .nat firstOrder posterior input)) entries).val set) := by
  have read : MeasurableMap (Space.pi fun _ : Nat => firstOrder.space)
      (Space.pi fun _ : Fin n => firstOrder.space) (fun table item => table (keys item)) :=
    Space.pi_reindex (fun _ : Nat => firstOrder.space) keys
  have density : ENNRealMeasurable (Space.pi fun _ : Nat => firstOrder.space) fun table =>
      Pi.massProduct (List.finRange n) fun item => score item (table (keys item)) :=
    Pi.massProduct_measurable (List.finRange n) fun item _ =>
      ENNRealMeasurable.comp (scoreMeasurable item)
        (Space.coordinate_measurable (fun _ : Nat => firstOrder.space) (keys item))
  rw [QuasiBorel.SFinite.bind_val, QuasiBorel.SFinite.bind_val, bind_apply _ _ (by exact measurable),
    bind_apply _ _ (by exact measurable)]
  change lintegral _ (fun table => (scored table).val set) =
    ENNReal.mul _ (lintegral _ fun table => (entries table).val set)
  rw [lintegral_embed (.memo .nat firstOrder) _ scored (by exact measurable),
    lintegral_embed (.memo .nat firstOrder) _ entries (by exact measurable)]
  simp only [scoredAt, entriesAt]
  refine (lintegral_withDensity _ density (ENNRealMeasurable.comp integrandMeasurable read)).symm.trans ?_
  refine (lintegral_map _ _ read integrandMeasurable).symm.trans ?_
  letI : DecidableEq (Ty.nat.denote Semantics.base) := instDecidableEqNat
  refine (congrArg (fun measure => lintegral measure integrand)
    (Pi.IsProduct.collapse (memValue_isProduct .nat firstOrder body input) keys scoreMeasurable
      (mass := mass) (posteriors := fun key => lawMeasure .prob firstOrder (posterior (key, input))) factor
      (memValue_isProduct .nat firstOrder posterior input))).trans ?_
  rw [lintegral_smul_measure]
  exact congrArg (ENNReal.mul _) (lintegral_map _ _ read integrandMeasurable)

end Carrier

/-! ### The block -/

section Block

open Problib.Real Problib.Measure Problib.Measure.Measure

variable (b)

/-- Every used key's scored law is the mass times the posterior's law there. -/
def Factorizes (ready : b.Ready) (mass : Val (.nat :: Assignment n :: context) .nnreal)
    (massI : Interpretable mass) (posterior : Code (.nat :: Assignment n :: context) .prob result)
    (posteriorI : Interpretable posterior) : Prop :=
  ∀ (assignment : (space (Assignment n)).Carrier) (x : (environment context).Carrier) (key : Nat),
    (∃ item : Fin n, assignment (item, ()) = key) →
      Laws.embed .sfin (space result)
          (interpret b.localScored (localScored_interpretable ready) (key, (assignment, x))) =
        QuasiBorel.SFinite.scale (space result)
          (ENNReal.finite (interpret mass massI (key, (assignment, x))),
            Laws.embed .prob (space result) (interpret posterior posteriorI (key, (assignment, x))))

variable {b}

/-- A key's scored law on the carrier is the body's law with the scores of the
items at the key as its density. -/
theorem localScored_lawMeasure (ready : b.Ready) (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) (key : Nat) :
    lawMeasure .sfin ready.firstOrder (Laws.embed .sfin (space result)
        (interpret b.localScored (localScored_interpretable ready) (key, (assignment, outer)))) =
      (lawMeasure .prob ready.firstOrder
          (interpret b.body' (body'_interpretable ready) (key, (assignment, outer)))).withDensity
        (Pi.localScore (ι := Nat) (fun item => assignment (item, ())) (fun item value => ENNReal.finite
          (interpret (b.score item) (ready.score item) (ofAtomic ready.firstOrder value, (assignment, outer)))) key) := by
  refine (congrArg (lawMeasure .sfin ready.firstOrder)
    (interpret_bind_embed (left := .prob) (right := .sfin) b.body' _ (localScored_interpretable ready)
      (key, (assignment, outer)))).trans ?_
  refine (lawMeasure_scored ready.firstOrder _ _ (fun value => ENNReal.finite
    (interpret b.localWeight (localWeight_interpretable ready) (value, (key, (assignment, outer)))))
    fun value => ?_).trans ?_
  · change (interpret (Phrase.bind (left := .sfin) (right := .sfin) (.score b.localWeight)
      ((Phrase.lift (Phrase.ret (.var .head))).weaken .unit)) (localScored_interpretable ready).2
        (value, (key, (assignment, outer)))).val = _
    rw [interpret_score_weaken_val b.localWeight (Phrase.lift (Phrase.ret (.var .head)))
      (localScored_interpretable ready).2 True.intro]
    exact congrArg (fun law : QuasiBorel.SFinite.Law (space result) => Measure.smul _ law.val)
      (QuasiBorel.SFinite.ofProbability_pure _)
  · exact congrArg (fun density => Measure.withDensity _ density)
      (funext fun value => finite_localWeight ready _ _ assignment outer _ fun _ => rfl)

/-- A key's scored law is the mass times the posterior's law when, on the
carrier, the body's law with the scores of the items at the key as its density
is the mass times the posterior's law. -/
@[trust_claim] theorem localScored_of_lawMeasure (ready : b.Ready)
    {mass : Val (.nat :: Assignment n :: context) .nnreal} (massI : Interpretable mass)
    {posterior : Code (.nat :: Assignment n :: context) .prob result} (posteriorI : Interpretable posterior)
    (assignment : (space (Assignment n)).Carrier) (outer : (environment context).Carrier) (key : Nat)
    (law : (lawMeasure .prob ready.firstOrder
          (interpret b.body' (body'_interpretable ready) (key, (assignment, outer)))).withDensity
        (Pi.localScore (ι := Nat) (fun item => assignment (item, ())) (fun item value => ENNReal.finite
          (interpret (b.score item) (ready.score item) (ofAtomic ready.firstOrder value, (assignment, outer)))) key) =
      Measure.smul (ENNReal.finite (interpret mass massI (key, (assignment, outer))))
        (lawMeasure .prob ready.firstOrder (interpret posterior posteriorI (key, (assignment, outer))))) :
    Laws.embed .sfin (space result)
        (interpret b.localScored (localScored_interpretable ready) (key, (assignment, outer))) =
      QuasiBorel.SFinite.scale (space result) (ENNReal.finite (interpret mass massI (key, (assignment, outer))),
        Laws.embed .prob (space result) (interpret posterior posteriorI (key, (assignment, outer)))) :=
  lawMeasure_sfin_injective ready.firstOrder (((localScored_lawMeasure ready assignment outer key).trans law).trans
    (lawMeasure_scale ready.firstOrder _ _).symm)

/-- The returned value at a table read on its carrier. -/
theorem returned_apply (firstOrder : Semantics.FirstOrder result)
    (table : Nat → result.denote Semantics.base) (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) :
    interpret (returned (context := context) (n := n) (result := result)) returned_interpretable
        (ofAtomic (.memo .nat firstOrder) table, (assignment, outer)) =
      (assignment, ofAtomic (.tensor [n] firstOrder) fun index => table (assignment index)) :=
  Prod.ext rfl (Hom.ext fun _ => rfl)

/-- The returned value's Dirac law at a measurable set, as a function of the
entries read at the items' keys. -/
noncomputable def returnedAt (firstOrder : Semantics.FirstOrder result)
    (assignment : (space (Assignment n)).Carrier)
    (set : Set (space (.product (Assignment n) (.tensor [n] result))).Carrier)
    (entries : Fin n → result.denote Semantics.base) : ENNReal :=
  ((Hom.comp (QuasiBorel.SFinite.unit _)
    (Space.pair (Hom.constant _ _ assignment) (ofAtomic (.tensor [n] firstOrder))))
      fun index : Shape.Index [n] => entries index.1).val set

theorem returnedAt_measurable (firstOrder : Semantics.FirstOrder result)
    (assignment : (space (Assignment n)).Carrier)
    {set : Set (space (.product (Assignment n) (.tensor [n] result))).Carrier}
    (measurable : (space (.product (Assignment n) (.tensor [n] result))).toMeasurable.Measurable set) :
    ENNRealMeasurable (Space.pi fun _ : Fin n => firstOrder.space)
      (returnedAt firstOrder assignment set) := by
  have composed := ENNRealMeasurable.comp
    (atomic_measurable (.tensor [n] firstOrder) (Hom.comp (QuasiBorel.SFinite.unit _)
      (Space.pair (Hom.constant _ _ assignment) (ofAtomic (.tensor [n] firstOrder)))) measurable)
    (Space.pi_reindex (fun _ : Fin n => firstOrder.space) fun index : Shape.Index [n] => index.1)
  exact composed

/-- The block is its collapsed weight followed by posterior draws at its keys. -/
@[trust_claim] theorem memo_block_reconstruct (ready : b.Ready)
    {mass : Val (.nat :: Assignment n :: context) .nnreal} (massI : Interpretable mass)
    {posterior : Code (.nat :: Assignment n :: context) .prob result} (posteriorI : Interpretable posterior)
    (factor : b.Factorizes ready mass massI posterior posteriorI) (input) :
    Laws.embed .sfin _ (interpret b.source (source_interpretable ready) input) =
      QuasiBorel.SFinite.scale _ (ENNReal.finite (interpret (collapsedWeight mass) (collapsedWeight_interpretable massI) input),
        Laws.embed .prob _ (interpret (reconstructBlock posterior)
          (reconstructBlock_interpretable ready posteriorI) input)) := by
  obtain ⟨assignment, outer⟩ := input
  have firstOrder := ready.firstOrder
  let keys : Fin n → Nat := fun item => assignment (item, ())
  let score : Fin n → result.denote Semantics.base → ENNReal := fun item value =>
    ENNReal.finite (interpret (b.score item) (ready.score item)
      (ofAtomic firstOrder value, (assignment, outer)))
  have scoreMeasurable : ∀ item, ENNRealMeasurable firstOrder.space (score item) := fun item =>
    finite_measurable firstOrder (Hom.comp (interpret (b.score item) (ready.score item))
      (Space.pair (ofAtomic firstOrder) (Hom.constant _ _ (assignment, outer))))
  have factor' : ∀ item, (lawMeasure .prob firstOrder
        (interpret b.body' (body'_interpretable ready) (keys item, (assignment, outer)))).withDensity
        (Pi.localScore keys score (keys item)) =
      Measure.smul (ENNReal.finite (interpret mass massI (keys item, (assignment, outer))))
        (lawMeasure .prob firstOrder (interpret posterior posteriorI (keys item, (assignment, outer)))) :=
    fun item => (localScored_lawMeasure ready assignment outer (keys item)).symm.trans
      ((congrArg (lawMeasure .sfin firstOrder) (factor assignment outer (keys item) ⟨item, rfl⟩)).trans
        (lawMeasure_scale firstOrder _ _))
  have sourceLaw := interpret_bind_embed (left := .prob) (right := .sfin) (Phrase.mem .nat b.body') _
    (source_interpretable ready) (assignment, outer)
  have reconstructLaw := interpret_bind_embed (left := .prob) (right := .prob) (Phrase.mem .nat posterior)
    (Phrase.ret returned) (reconstructBlock_interpretable ready posteriorI) (assignment, outer)
  apply QuasiBorel.SFinite.Law.ext
  apply Measure.ext
  intro set measurable
  rw [QuasiBorel.SFinite.scale_val, smul_apply_measurable _ _ (by exact measurable)]
  refine (congrArg (fun law : QuasiBorel.SFinite.Law _ => law.val set) sourceLaw).trans ?_
  refine Eq.trans ?_ (congrArg (fun law : QuasiBorel.SFinite.Law _ => ENNReal.mul _ (law.val set)) reconstructLaw).symm
  rw [finite_collapsedWeight massI assignment outer keys fun _ => rfl]
  refine memo_collapse_apply firstOrder (interpret b.body' (body'_interpretable ready))
    (interpret posterior posteriorI) (assignment, outer) keys (score := score) scoreMeasurable
    (mass := fun key => interpret mass massI (key, (assignment, outer))) factor' _ _ (by exact measurable)
    (returnedAt_measurable firstOrder assignment (by exact measurable)) (fun table => ?_) (fun table => ?_)
  · change (interpret (Phrase.bind (left := .sfin) (right := .sfin) (.score b.weight)
      ((Phrase.lift (Phrase.ret returned)).weaken .unit)) (source_interpretable ready).2
        (ofAtomic (.memo .nat firstOrder) table, (assignment, outer))).val set = _
    rw [interpret_score_weaken_val b.weight (Phrase.lift (Phrase.ret returned)) (source_interpretable ready).2
        (liftRet_interpretable returned_interpretable),
      smul_apply_measurable _ _ (by exact measurable), finite_weight ready]
    refine congrArg (ENNReal.mul _) ((congrArg (fun law : QuasiBorel.SFinite.Law _ => law.val set)
      (QuasiBorel.SFinite.ofProbability_pure _)).trans ?_)
    exact congrArg (fun value => (QuasiBorel.SFinite.pure _ value).val set)
      (returned_apply firstOrder table assignment outer)
  · change (Laws.embed .prob _ (Laws.unit .prob _ (interpret returned returned_interpretable
      (ofAtomic (.memo .nat firstOrder) table, (assignment, outer))))).val set = _
    rw [Laws.embed_unit, returned_apply firstOrder table assignment outer]
    rfl

/-- The collapsed block scores the collapsed weight at its assignment. -/
theorem collapsedBlock_law {mass : Val (.nat :: Assignment n :: context) .nnreal}
    (massI : Interpretable mass) (input : (environment (Assignment n :: context)).Carrier) :
    Laws.embed .sfin _ (interpret (collapsedBlock mass) (collapsedBlock_interpretable massI) input) =
      QuasiBorel.SFinite.scale _ (ENNReal.finite (interpret (collapsedWeight mass) (collapsedWeight_interpretable massI) input),
        QuasiBorel.SFinite.pure _ input.1) := by
  apply QuasiBorel.SFinite.Law.ext
  rw [QuasiBorel.SFinite.scale_val]
  refine (interpret_score_weaken_val (collapsedWeight mass) (Phrase.lift (Phrase.ret (.var .head)))
    (collapsedBlock_interpretable massI) True.intro input).trans ?_
  exact congrArg (fun law : QuasiBorel.SFinite.Law _ => Measure.smul _ law.val)
    (QuasiBorel.SFinite.ofProbability_pure _)

/-- The reconstruction's assignment is the one it was given. -/
theorem reconstructBlock_first (ready : b.Ready)
    {posterior : Code (.nat :: Assignment n :: context) .prob result} (posteriorI : Interpretable posterior)
    (input : (environment (Assignment n :: context)).Carrier) :
    QuasiBorel.SFinite.map (Space.first _ _) (Laws.embed .prob _ (interpret (reconstructBlock posterior)
        (reconstructBlock_interpretable ready posteriorI) input)) =
      QuasiBorel.SFinite.pure _ input.1 := by
  have law := interpret_bind_embed (left := .prob) (right := .prob) (Phrase.mem .nat posterior)
    (Phrase.ret returned) (reconstructBlock_interpretable ready posteriorI) input
  refine (congrArg (fun law => QuasiBorel.SFinite.map (Space.first _ _) law) law).trans ?_
  rw [QuasiBorel.SFinite.map_bind]
  refine Eq.trans (congrArg (QuasiBorel.SFinite.bind _) (Hom.ext fun table => ?_))
    (QuasiBorel.SFinite.bind_probability_const _ (QuasiBorel.SFinite.ofProbability_probability _) _)
  change QuasiBorel.SFinite.map _ (Laws.embed .prob _ (Laws.unit .prob _
    (interpret returned returned_interpretable (table, input)))) = _
  rw [Laws.embed_unit, QuasiBorel.SFinite.map_pure]
  rfl

/-- The block's assignment marginal is the collapsed block. -/
@[trust_claim] theorem memo_block_marginal (ready : b.Ready)
    {mass : Val (.nat :: Assignment n :: context) .nnreal} (massI : Interpretable mass)
    {posterior : Code (.nat :: Assignment n :: context) .prob result} (posteriorI : Interpretable posterior)
    (factor : b.Factorizes ready mass massI posterior posteriorI) :
    Hom.comp (QuasiBorel.SFinite.map (Space.first _ _))
        (Hom.comp (Laws.embed .sfin _) (interpret b.source (source_interpretable ready))) =
      Hom.comp (Laws.embed .sfin _) (interpret (collapsedBlock mass) (collapsedBlock_interpretable massI)) :=
  Hom.ext fun input => by
    change QuasiBorel.SFinite.map (Space.first _ _)
        (Laws.embed .sfin _ (interpret b.source (source_interpretable ready) input)) =
      Laws.embed .sfin _ (interpret (collapsedBlock mass) (collapsedBlock_interpretable massI) input)
    rw [memo_block_reconstruct ready massI posteriorI factor input, QuasiBorel.SFinite.scale_natural,
      reconstructBlock_first ready posteriorI input, collapsedBlock_law massI input]

/-- After an allocation drawn without the table, the block is the collapsed
allocation followed by posterior draws at its keys. -/
@[trust_claim] theorem memo_joint_reconstruct (ready : b.Ready)
    {allocation : Code context .sfin (Assignment n)} (allocationI : Interpretable allocation)
    {mass : Val (.nat :: Assignment n :: context) .nnreal} (massI : Interpretable mass)
    {posterior : Code (.nat :: Assignment n :: context) .prob result} (posteriorI : Interpretable posterior)
    (factor : b.Factorizes ready mass massI posterior posteriorI) :
    interpret (b.joint allocation) ⟨allocationI, source_interpretable ready⟩ =
      interpret (reconstructed allocation mass posterior)
        ⟨⟨allocationI, collapsedBlock_interpretable massI⟩, reconstructBlock_interpretable ready posteriorI⟩ := by
  refine Laws.ext_embed .sfin fun input => ?_
  have left := interpret_bind_embed (left := .sfin) (right := .sfin) allocation b.source
    ⟨allocationI, source_interpretable ready⟩ input
  have collapsedLaw := interpret_bind_embed (left := .sfin) (right := .sfin) allocation (collapsedBlock mass)
    ⟨allocationI, collapsedBlock_interpretable massI⟩ input
  have right := interpret_bind_embed (left := .sfin) (right := .sfin) (collapsed allocation mass)
    (.lift (reconstructBlock posterior))
    ⟨⟨allocationI, collapsedBlock_interpretable massI⟩, reconstructBlock_interpretable ready posteriorI⟩ input
  refine left.trans (Eq.trans ?_ right.symm)
  refine Eq.trans ?_ (congrArg (fun law => QuasiBorel.SFinite.bind law _) collapsedLaw).symm
  rw [QuasiBorel.SFinite.bind_assoc]
  refine QuasiBorel.SFinite.bind_congr rfl fun assignment => ?_
  refine (memo_block_reconstruct ready massI posteriorI factor (assignment, input)).trans ?_
  refine Eq.trans ?_ (congrArg (fun law => QuasiBorel.SFinite.bind law _)
    (collapsedBlock_law massI (assignment, input))).symm
  rw [← QuasiBorel.SFinite.scale_bind, QuasiBorel.SFinite.pure_bind]
  rfl

/-- After an allocation drawn without the table, the assignment marginal is
the allocation reweighted by the used keys' masses. -/
@[trust_claim] theorem memo_joint_marginal (ready : b.Ready)
    {allocation : Code context .sfin (Assignment n)} (allocationI : Interpretable allocation)
    {mass : Val (.nat :: Assignment n :: context) .nnreal} (massI : Interpretable mass)
    {posterior : Code (.nat :: Assignment n :: context) .prob result} (posteriorI : Interpretable posterior)
    (factor : b.Factorizes ready mass massI posterior posteriorI) :
    Hom.comp (QuasiBorel.SFinite.map (Space.first _ _))
        (Hom.comp (Laws.embed .sfin _) (interpret (b.joint allocation)
          ⟨allocationI, source_interpretable ready⟩)) =
      Hom.comp (Laws.embed .sfin _) (interpret (collapsed allocation mass)
        ⟨allocationI, collapsedBlock_interpretable massI⟩) :=
  Hom.ext fun input => by
    change QuasiBorel.SFinite.map (Space.first _ _) (Laws.embed .sfin _
        (interpret (b.joint allocation) ⟨allocationI, source_interpretable ready⟩ input)) =
      Laws.embed .sfin _ (interpret (collapsed allocation mass) ⟨allocationI, collapsedBlock_interpretable massI⟩ input)
    have left := interpret_bind_embed (left := .sfin) (right := .sfin) allocation b.source
      ⟨allocationI, source_interpretable ready⟩ input
    have right := interpret_bind_embed (left := .sfin) (right := .sfin) allocation (collapsedBlock mass)
      ⟨allocationI, collapsedBlock_interpretable massI⟩ input
    refine (congrArg (fun law => QuasiBorel.SFinite.map (Space.first _ _) law) left).trans (Eq.trans ?_ right.symm)
    rw [QuasiBorel.SFinite.map_bind]
    exact QuasiBorel.SFinite.bind_congr rfl fun assignment =>
      congrArg (fun morphism => morphism (assignment, input)) (memo_block_marginal ready massI posteriorI factor)

end Block

end MemoBlock

end RePPL.Ch.HigherOrder
