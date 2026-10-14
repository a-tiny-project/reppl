import RePPL.Ch.HigherOrder.MemoCollapse
import RePPL.Ch.HigherOrder.MemoCollapse.Grouped

set_option autoImplicit false

/-!
# A memo block as a per-key read view

A finite scored memo block (`MemoBlock`) reads its table at the keys an
assignment gives its items. On the carrier this is the per-key read view of
`PerKey`, whose atoms are the host list `List.finRange n`. The block's
per-key density is the view's key score, `Factorizes` is the view's per-key
premise, and the block's table weighted by its items' scores is an instance of
`read_view_per_key`, and of `grouped_law` when the body's law at every key is
a posterior with a sequential per-item contract.

None of these rules names a block. Each quantifies over the block, its
assignment, its outer context and its posteriors.
-/

namespace RePPL.Ch.HigherOrder.MemoBlock

open Problib Problib.QuasiBorel Problib.Real Problib.Measure Problib.Measure.Measure Problib.Measure.Pi

variable {context : Ctx} {n : Nat} {result : Ty} {b : MemoBlock context n result}

/-- The key the assignment gives each item. -/
def keysAt (assignment : (space (Assignment n)).Carrier) : Fin n → Nat :=
  fun item => assignment (item, ())

/-- Each item's likelihood of an entry, on the carrier. -/
noncomputable def scoreAt (ready : b.Ready) (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) : Fin n → result.denote Semantics.base → ENNReal :=
  fun item value => ENNReal.finite (interpret (b.score item) (ready.score item)
    (ofAtomic ready.firstOrder value, (assignment, outer)))

theorem scoreAt_measurable (ready : b.Ready) (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) (item : Fin n) :
    ENNRealMeasurable ready.firstOrder.space (scoreAt ready assignment outer item) :=
  finite_measurable ready.firstOrder (Hom.comp (interpret (b.score item) (ready.score item))
    (Space.pair (ofAtomic ready.firstOrder) (Hom.constant _ _ (assignment, outer))))

/-- The memo table of the block's body at an assignment, on the carrier. -/
noncomputable def tableMeasure (ready : b.Ready) (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) :
    Measure (Space.pi fun _ : Nat => ready.firstOrder.space) :=
  lawMeasure .prob (.memo .nat ready.firstOrder)
    (memValue .nat ready.firstOrder (interpret b.body' (body'_interpretable ready)) (assignment, outer))

/-- The block's memo table is the product of the body's laws at its keys. -/
theorem tableMeasure_isProduct (ready : b.Ready) (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) :
    IsProduct (tableMeasure ready assignment outer) fun key =>
      lawMeasure .prob ready.firstOrder (interpret b.body' (body'_interpretable ready) (key, (assignment, outer))) :=
  memValue_isProduct .nat ready.firstOrder _ _

/-- The block's per-key density is the per-key view's key score over the
items. -/
theorem localScore_eq_keyScore {α : Type} (keys : Fin n → Nat) (score : Fin n → α → ENNReal) (key : Nat) :
    Pi.localScore keys score key = PerKey.keyScore (List.finRange n) keys score key :=
  rfl

/-- `Factorizes` is the per-key view's premise at the atoms `List.finRange n`:
at every used key, the body's law with the key score as its density is the
mass times the posterior's law. -/
@[trust_claim] theorem Factorizes.per_key (ready : b.Ready)
    {mass : Val (.nat :: Assignment n :: context) .nnreal} {massI : Interpretable mass}
    {posterior : Code (.nat :: Assignment n :: context) .prob result} {posteriorI : Interpretable posterior}
    (factor : b.Factorizes ready mass massI posterior posteriorI)
    (assignment : (space (Assignment n)).Carrier) (outer : (environment context).Carrier) :
    ∀ key ∈ (List.finRange n).map (keysAt assignment),
      (lawMeasure .prob ready.firstOrder
          (interpret b.body' (body'_interpretable ready) (key, (assignment, outer)))).withDensity
          (PerKey.keyScore (List.finRange n) (keysAt assignment) (scoreAt ready assignment outer) key) =
        Measure.smul (ENNReal.finite (interpret mass massI (key, (assignment, outer))))
          (lawMeasure .prob ready.firstOrder (interpret posterior posteriorI (key, (assignment, outer)))) := by
  intro key member
  obtain ⟨item, -, rfl⟩ := List.mem_map.mp member
  exact (localScored_lawMeasure ready assignment outer (keysAt assignment item)).symm.trans
    ((congrArg (lawMeasure .sfin ready.firstOrder) (factor assignment outer _ ⟨item, rfl⟩)).trans
      (lawMeasure_scale ready.firstOrder _ _))

/-- The block's table weighted by its items' scores is the used keys' masses
times the table whose used keys have the posterior: `read_view_per_key` at the
atoms `List.finRange n`. -/
@[trust_claim] theorem memo_block_per_key (ready : b.Ready)
    {mass : Val (.nat :: Assignment n :: context) .nnreal} {massI : Interpretable mass}
    {posterior : Code (.nat :: Assignment n :: context) .prob result} {posteriorI : Interpretable posterior}
    (factor : b.Factorizes ready mass massI posterior posteriorI)
    (assignment : (space (Assignment n)).Carrier) (outer : (environment context).Carrier)
    {table : Measure (Space.pi fun _ : Nat => ready.firstOrder.space)}
    (tableProduct : IsProduct table (PerKey.posteriorLaws (List.finRange n) (keysAt assignment)
      (fun key => lawMeasure .prob ready.firstOrder
        (interpret b.body' (body'_interpretable ready) (key, (assignment, outer))))
      (fun key => lawMeasure .prob ready.firstOrder
        (interpret posterior posteriorI (key, (assignment, outer)))))) :
    (tableMeasure ready assignment outer).withDensity (fun entries =>
        massProduct (List.finRange n) fun item =>
          scoreAt ready assignment outer item (entries (keysAt assignment item))) =
      Measure.smul (massProduct (PerKey.used (List.finRange n) (keysAt assignment)) fun key =>
          ENNReal.finite (interpret mass massI (key, (assignment, outer)))) table :=
  PerKey.read_view_per_key (tableMeasure_isProduct ready assignment outer) (List.finRange n)
    (keysAt assignment) (fun item _ => scoreAt_measurable ready assignment outer item)
    (mass := fun key => ENNReal.finite (interpret mass massI (key, (assignment, outer))))
    (fun _ _ => True.intro) (factor.per_key ready assignment outer) tableProduct

/-- A sequential per-item contract on the body's law: when the body's law at
every key is a posterior at a starting statistic, and each item's likelihood
updates the posterior, the block's weighted table is the grouped fold's
evidence times the table at the fold's statistics. `grouped_law` at the atoms
`List.finRange n`. -/
@[trust_claim] theorem memo_block_grouped (ready : b.Ready)
    (assignment : (space (Assignment n)).Carrier) (outer : (environment context).Carrier)
    {S : Type} {posterior : S → Measure ready.firstOrder.space} {start : Nat → S}
    (update : S → Fin n → S) (evidence : S → Fin n → NNReal)
    (prior : ∀ key, lawMeasure .prob ready.firstOrder
      (interpret b.body' (body'_interpretable ready) (key, (assignment, outer))) = posterior (start key))
    (contract : ∀ statistic item,
      (posterior statistic).withDensity (scoreAt ready assignment outer item) =
        Measure.smul (ENNReal.finite (evidence statistic item)) (posterior (update statistic item)))
    {table : Measure (Space.pi fun _ : Nat => ready.firstOrder.space)}
    (tableProduct : IsProduct table fun key => posterior
      ((PerKey.groupedFold (keysAt assignment) update evidence (List.finRange n) start).1 key)) :
    (tableMeasure ready assignment outer).withDensity (fun entries =>
        massProduct (List.finRange n) fun item =>
          scoreAt ready assignment outer item (entries (keysAt assignment item))) =
      Measure.smul (PerKey.groupedFold (keysAt assignment) update evidence (List.finRange n) start).2 table := by
  have product : IsProduct (tableMeasure ready assignment outer) fun key => posterior (start key) :=
    fun keys nodup sets measurable =>
      (tableMeasure_isProduct ready assignment outer keys nodup sets measurable).trans
        (congrArg (massProduct keys) (funext fun key =>
          congrArg (fun law : Measure ready.firstOrder.space => law (sets key)) (prior key)))
  exact PerKey.grouped_law product (scoreAt_measurable ready assignment outer) contract
    (List.finRange n) tableProduct

end RePPL.Ch.HigherOrder.MemoBlock
